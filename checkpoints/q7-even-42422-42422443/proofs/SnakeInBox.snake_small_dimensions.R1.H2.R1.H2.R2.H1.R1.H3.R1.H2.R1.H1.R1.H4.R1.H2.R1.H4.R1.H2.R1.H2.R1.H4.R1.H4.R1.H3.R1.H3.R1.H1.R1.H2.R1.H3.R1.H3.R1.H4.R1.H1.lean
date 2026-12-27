import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s35979 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3457381) (lf 6936804518712649908250) (lf 548869)) (node (lf 1384489) (lf 1026916379263352860) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 8456503350) (lf 14027399367) (lf 14027399367)) (node (lf 15638241449) (lf 8190993956846249820172) (lf 15638241449) (lf 15638241449))) (node (node (lf 1384601) (lf 8321728517) (lf 1044943975939375174) (lf 1384601)) (node (lf 8707655931444491223180) (lf 126450683084828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845455) (lf 116556689178708) (lf 16040845455) (lf 16040845455)) (node (lf 2023669) (lf 6124985643284297842702) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 112159112134710) (lf 999920075367235632) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 95661135921198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 1022413882368851988) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529086) (lf 7010438369321756573716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 119859250946186) (lf 1026940570734198874) (lf 119859250946186) (lf 119859250946186)) (node (lf 1564849) (lf 102262903357492) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 846767996055027750) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 855771900197453846) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3482023) (lf 792723705108496420) (lf 1204359)) (node (lf 12416524453) (lf 102258474139676) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 918836586887086138) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 990874390789013516) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 981879285692973100) (lf 8560081973902582349860) (lf 13624270987)) (node (lf 131403519221903) (lf 6862972516317008347180) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912656949392) (lf 1026940569324912730) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007157) (lf 6125012664882062114830) (lf 2007157) (lf 2007157))) (node (node (lf 83418980732527781374738436) (lf 918836587491065914) (lf 8560145037491505184828) (lf 83418980732527781374738436)) (node (lf 94905178115550791936065562) (lf 95665028251694) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804653068487) (lf 1130507970141470742) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 120957017686036) (lf 3293449) (lf 3293449))) (node (node (lf 4228046863) (lf 9060728928) (lf 4228046863) (lf 4228046863)) (node (lf 13624713411) (lf 117656066375732) (lf 13624713411) (lf 13624713411)) (node (lf 193520556818512) (lf 1022439173015715888) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309885) (lf 7305658333195195957270) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1351813) (lf 3359103) (lf 855780696961564720) (lf 1351813)) (node (lf 12550791339) (lf 1026922976333217820) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 981886981804605498) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389501029) (lf 120957017620492) (lf 8389501029) (lf 8389501029))) (node (node (lf 774698310208405636) (lf 837765197128482862) (lf 7010555472807673069606) (lf 774698310208405636)) (node (lf 91882494582086001678942224) (lf 963864884029079596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 126452293828710) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 891800696679612430) (lf 7986667575) (lf 7986667575))) (node (node (lf 117657878806662) (lf 1035940073541779532) (lf 8191327250706466537534) (lf 117657878806662)) (node (lf 1548349) (lf 954858786031042606) (lf 1548349) (lf 1548349)) (node (lf 12691760790363645214744) (lf 1022424877887946778) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162391) (lf 7010609506107596963860) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 126452897923174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 8456732724) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644037) (lf 936852083230507068) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440973) (lf 7969840199041750106134) (lf 3440973) (lf 3440973)))) (node (node (node (lf 335889) (lf 102263507337244) (lf 120958896832572) (lf 335889)) (node (lf 97318390292621) (lf 116556554731548) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 963882478765523020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 7010591487311040937996) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 9060139060) (lf 8191291208715307974694) (lf 5435957261)) (node (lf 102266595197074) (lf 8412679162496524402732) (lf 102266595197074) (lf 102266595197074)) (node (lf 134705007239381) (lf 1022424876948422668) (lf 134705007239381) (lf 134705007239381)) (node (lf 1908921) (lf 6936804512115580141582) (lf 1908921) (lf 1908921))) (node (node (lf 14563942553) (lf 116556688949255) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 95665968250926) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 16846127264) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260709) (lf 999920073488187412) (lf 3260709) (lf 3260709))) (node (node (lf 1026915284114751620) (lf 954857684640038940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 116555749425206) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 1022435875957178438) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 792721505682587674) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548871) (lf 3457383) (lf 990895282449776666) (lf 548871)) (node (lf 7046766631) (lf 3624304668) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 125352782102582) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 6789068428839538032652) (lf 893003) (lf 893003))) (node (node (lf 1138699) (lf 8926511132) (lf 1044949473497514064) (lf 1138699)) (node (lf 1433647) (lf 1035953265466703900) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159822) (lf 117655261151318) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007219) (lf 720658413281001486) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 9060483126) (lf 8560136028093227171896) (lf 14161191059)) (node (lf 31339772813337) (lf 963865983540690990) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151126) (lf 1022424877485293588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 6789095454835348815892) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 119855693922394) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685025441) (lf 112157702848564) (lf 12685025441) (lf 12685025441)) (node (lf 69825498701911) (lf 1022425978204897318) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522871) (lf 972865490509299734) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3506547) (lf 936838893184614436) (lf 1335435)) (node (lf 15637881001) (lf 119852807667740) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 954865383100809274) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 7010456379322219577356) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 1035922479140667397) (lf 990893084097576996) (lf 1155085)) (node (lf 105015105872015) (lf 837764092583641132) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 125351842578528) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 7674539167076483022862) (lf 7852564565) (lf 7852564565))) (node (node (lf 83572884127876) (lf 102263507779642) (lf 8191246184813662093372) (lf 83572884127876)) (node (lf 103916399648939) (lf 7822257252446690033710) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061571270) (lf 1022435872735952918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 6936714443421567451156) (lf 3244301) (lf 3244301))) (node (node (lf 1288081172219478030) (lf 125351842578439) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1613893) (lf 119855089664052) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 1022424879901212728) (lf 811043) (lf 811043)) (node (lf 3178821) (lf 8560036930209727168534) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3473791) (lf 999895885037682736) (lf 188423)) (node (lf 1417261) (lf 102263037575196) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 102263037886522) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 7010501415318493364236) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891648401540) (lf 981880385204600878) (lf 6936804525309719674918) (lf 918828891648401540)) (node (lf 11879702701) (lf 1035922479140749356) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 124807724097604) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023657) (lf 999887087736700942) (lf 2023657) (lf 2023657))) (node (node (lf 5972893719) (lf 112159112527948) (lf 7969930296323065118788) (lf 5972893719)) (node (lf 33539064438813) (lf 963865985285799982) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564384969) (lf 124806382223408) (lf 14564384969) (lf 14564384969)) (node (lf 3326231) (lf 8191201126827155750932) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 9060712560) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 981886979388424246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 999902478013808700) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260753) (lf 7674701301061115166742) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605869320014184452) (lf 116557292929052) (lf 891817190561988670) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 1026938369496236060) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415695) (lf 112157703012428) (lf 14027415695) (lf 14027415695)) (node (lf 62129856716849) (lf 990895281510252556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456911) (lf 8926265396) (lf 7010609521500759752752) (lf 11879456911)) (node (lf 33538930286613) (lf 1035922479141093420) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330671253) (lf 1022439170599796748) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024123) (lf 7674692289463813898254) (lf 1024123) (lf 1024123))) (node (node (lf 1946378259) (lf 117656804655190) (lf 1946378259) (lf 1946378259)) (node (lf 69823216705583) (lf 119852807667764) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066907) (lf 1022408385884373028) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 6936669408524805292054) (lf 3211559) (lf 3211559))) (node (node (lf 30239724199971) (lf 1035922479140667420) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 1026938369496236086) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 124809335406672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 882793498230161434) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3260777) (lf 7305766421785276301338) (lf 286739)) (node (lf 3825606697) (lf 117653515960348) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 8456634422) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 7674512144379207122956) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 94561490010119) (lf 122060555944030) (lf 5033271307)) (node (lf 61026184060967) (lf 126451354222620) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192781) (lf 1026938371241181270) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 7010438366023221690382) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 8926396470) (lf 8191237175415384080440) (lf 12013756563)) (node (lf 1405154423310975000) (lf 1035923578652360750) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610110881991) (lf 1044959918052671508) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326211) (lf 738678309751390228) (lf 3326211) (lf 3326211))) (node (node (lf 10478020865789331144716) (lf 126452897726560) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1515697) (lf 116554675683380) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 1022420481317765168) (lf 6376087639) (lf 6376087639)) (node (lf 3309881) (lf 6789140491931134230550) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597603) (lf 3219847) (lf 792724804620124198) (lf 1597603)) (node (lf 3959791659) (lf 7516635164) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 8412679170193105797178) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 792721504743063564) (lf 2056363) (lf 2056363))) (node (node (lf 42333143965709) (lf 94565516541959) (lf 990895283120865316) (lf 42333143965709)) (node (lf 8781505959783715651726) (lf 94564442865708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 8322416736) (lf 14430150867) (lf 14430150867)) (node (lf 2007253) (lf 8559982882616152113166) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 102263037575175) (lf 8191327249606954909756) (lf 1237015)) (node (lf 105015911276699) (lf 8412553062806469427246) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061472918) (lf 1130525562327777302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 7010510426915794632724) (lf 3162383) (lf 3162383))) (node (node (lf 10805772432) (lf 125353252077668) (lf 10805772432) (lf 10805772432)) (node (lf 97926681115941660810297348) (lf 8322285620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 1022439173552586808) (lf 1859747) (lf 1859747)) (node (lf 3293509) (lf 8191147084731138834454) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 95666437472284) (lf 936849888300892216) (lf 1237127)) (node (lf 33538393350157) (lf 112158508154908) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629957) (lf 1026922978078392378) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 8191093036038052151308) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745239183) (lf 1035923578652311557) (lf 8191183122324250886182) (lf 11745239183)) (node (lf 11879686289) (lf 7896044227642150830124) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486623764) (lf 1022401787203895308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577798329) (lf 7010510423617259749390) (lf 16577798329) (lf 16577798329))) (node (node (lf 10268893333) (lf 116557158809684) (lf 7969930297422576746566) (lf 10268893333)) (node (lf 68723570810925) (lf 1035923578652721198) (lf 68723570810925) (lf 68723570810925)) (node (lf 977398781112287384) (lf 138001327063100) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3490077) (lf 990896381558767636) (lf 3490077) (lf 3490077))) (node (node (lf 88255274378863047984037892) (lf 9060728944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 102263037575222) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1022424880303865918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 8560145016600784257046) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646727) (lf 6442680327) (lf 999903581619077182) (lf 1646727)) (node (lf 130304812916909) (lf 117656200593436) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040845521) (lf 981901274516242516) (lf 16040845521) (lf 16040845521)) (node (lf 13577312605488510795824) (lf 7969849200743446724620) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 126452763508788) (lf 7969840213335401267248) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 1026915280557473836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406036) (lf 846754801915494414) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056411) (lf 990896381156114446) (lf 2056411) (lf 2056411))) (node (node (lf 50031738724379) (lf 1035945571099918422) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 8321941556) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029609626) (lf 1022420480512458788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522861) (lf 990876590483390486) (lf 3522861) (lf 3522861))) (node (node (lf 88859811120682653817520134) (lf 95661001654300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 117656200593462) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 127558584336488) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 120957017735194) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 8191210137324945391642) (lf 1204357)) (node (lf 11879653543) (lf 126450682724380) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 918836585008037946) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 6051207673089068548108) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 918828890909671468) (lf 6936768495413189017636) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 8456634396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632368042000) (lf 117656200904790) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859795) (lf 990874390923231246) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 8926494774) (lf 7231979464182001549372) (lf 29139004497941)) (node (lf 34638710399003) (lf 837765192095285294) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804250415255) (lf 1022408384944848918) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 846764700808478740) (lf 3178761) (lf 3178761))) (node (node (lf 6375563287) (lf 8926494816) (lf 6375563287) (lf 6375563287)) (node (lf 1597507) (lf 116556688949300) (lf 1597507) (lf 1597507)) (node (lf 14967062742) (lf 1022425978875985968) (lf 14967062742) (lf 14967062742)) (node (lf 3473723) (lf 6494001593950499291158) (lf 3473723) (lf 3473723)))) (node (node (node (lf 303109) (lf 3441021) (lf 891803996422455334) (lf 303109)) (node (lf 11611234467) (lf 954865381221548060) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531337228) (lf 981886979791339578) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194661) (lf 882793497290637324) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 95666437521454) (lf 8191210142822503530532) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 94566456131628) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 125352647983204) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 828750301896310798) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 981896877879017548) (lf 7674728344649111994430) (lf 118207768879251)) (node (lf 9224227824150620029082) (lf 837765196658720814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287348761) (lf 846761398985261082) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227925) (lf 8191147083631627206676) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 126452763689062) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 126451354222644) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280612) (lf 1130507972691607612) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227975) (lf 8191183113528157863958) (lf 3227975) (lf 3227975)))) (node (node (node (lf 139271) (lf 9060122652) (lf 1044936279357980728) (lf 139271)) (node (lf 90673421238059478307651596) (lf 116554675683356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 102262903799866) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 7231916387398939181068) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 95666438127662) (lf 8560136018197622521894) (lf 1140973581)) (node (lf 3959857203) (lf 837764097147093036) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 1022413881831981068) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007225) (lf 7010555459613533536270) (lf 2007225) (lf 2007225))) (node (node (lf 10805780629) (lf 116557293158484) (lf 8560262142076933308496) (lf 10805780629)) (node (lf 11658900734477227884572) (lf 1026916381008625710) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 12765696389844702937114) (lf 124807858618438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522847) (lf 8191237155624174780436) (lf 3522847) (lf 3522847))) (node (node (lf 125905692598437) (lf 94561490010140) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504451858438) (lf 112158642372662) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131407277777063) (lf 1022431477776384068) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490135) (lf 8191291199919214952470) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646725) (lf 126452897726492) (lf 972885282389688388) (lf 1646725)) (node (lf 130303739076749) (lf 119854284357660) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966939791) (lf 116556554829908) (lf 14966939791) (lf 14966939791)) (node (lf 974931) (lf 8191237151226128269324) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252850316) (lf 8926494772) (lf 990896383437815856) (lf 7674638256168252850316)) (node (lf 65425170178103) (lf 1035922480751755308) (lf 65425170178103) (lf 65425170178103)) (node (lf 1761367) (lf 138003474399246) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756220) (lf 720658413683654676) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 120409073868939) (lf 117656804884566) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819341473) (lf 981886979388424244) (lf 12819341473) (lf 12819341473)) (node (lf 121510666338508) (lf 124809335046180) (lf 121510666338508) (lf 121510666338508)) (node (lf 3309873) (lf 747685509140365334) (lf 3309873) (lf 3309873))) (node (node (lf 8486285992611741450374) (lf 954858784151683100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 119855223881782) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960214593576) (lf 6493893502061884063756) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3514795) (lf 7010501423015074758682) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3539301) (lf 7010609509406131847194) (lf 90119)) (node (lf 2751782949) (lf 95665028186140) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1035953265466703926) (lf 14564270279) (lf 14564270279)) (node (lf 1049465172316979368) (lf 720657313635139596) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1646745) (lf 8926494748) (lf 972891879459455056) (lf 1646745)) (node (lf 8707709976289488486540) (lf 7516979228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065159878) (lf 116556689277012) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2056437) (lf 7010429358823966933006) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 116557158711350) (lf 7010609525898806263864) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 837765192095268910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1022418280415428628) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 990874391325884436) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15944730714125) (lf 1035947767908483077) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 102263037575220) (lf 1564833) (lf 1564833)) (node (lf 53332690034775) (lf 1022420480646676518) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 882793497961725974) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3359091) (lf 828752502127525924) (lf 1335431)) (node (lf 15637749925) (lf 112155286749212) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 918836587021303866) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 8191029985643268849676) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 94566926254124) (lf 6936804524210208047140) (lf 11476885643)) (node (lf 105015105904807) (lf 783720901484331052) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728595) (lf 119855089844314) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 6493947546356924235790) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840614172431630340) (lf 954865384510095418) (lf 8191237177614407335996) (lf 83418980840614172431630340)) (node (lf 94905178124557991190806554) (lf 95665833558062) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976533143) (lf 1022424877619511318) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 999887088139354132) (lf 3326217) (lf 3326217))) (node (node (lf 6375530511) (lf 1035953265466703877) (lf 6375530511) (lf 6375530511)) (node (lf 14161584323) (lf 117656200593460) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1044959919931719728) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 7674593214670058078230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3383707) (lf 936845490254381104) (lf 1613957)) (node (lf 11745452171) (lf 1035930175722176540) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 1035930175722487866) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 999887087602483212) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 918829990421299246) (lf 990888686185218086) (lf 918813498284261508)) (node (lf 11216124826914795094032) (lf 981879282806997036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1744981) (lf 126452293927014) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 936836692953399310) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 112159112429644) (lf 999920076306759742) (lf 1253401)) (node (lf 33539064504365) (lf 954858786970566702) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691792317210438467608) (lf 138003474497562) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211543) (lf 7674692292762348781588) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 8322416645) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 918836583665713206) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474179749) (lf 972880880249536572) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457357) (lf 990895282181341206) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598033) (lf 102263641554972) (lf 999902482107449404) (lf 598033)) (node (lf 103915460059301) (lf 116556688949276) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 963882478899740748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958119) (lf 7010609501709550452748) (lf 1958119) (lf 1958119))) (node (node (lf 5436219409) (lf 102263507337268) (lf 6936804530807277813808) (lf 5436219409)) (node (lf 33538930286643) (lf 963864885774172204) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510599237781) (lf 1022425976460066828) (lf 121510599237781) (lf 121510599237781)) (node (lf 1777849) (lf 7010591488410552565774) (lf 1777849) (lf 1777849))) (node (node (lf 14564139161) (lf 981902375437156438) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 95665968349230) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 124809469231198) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309861) (lf 8560289130689348747284) (lf 3309861) (lf 3309861))) (node (node (lf 1026915284316102788) (lf 963864884028997660) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023044291) (lf 116556554731574) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 124809335324742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293529) (lf 828750302701617178) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 155659) (lf 3539303) (lf 8191201130125690634266) (lf 155659)) (node (lf 3288670245) (lf 102258474123292) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 126451354222646) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 6936642381429482881036) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 9060728860) (lf 120960775880792) (lf 1006739467)) (node (lf 26941189349415) (lf 125351842578460) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978771065127054) (lf 117656066457686) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056439) (lf 6124994650483552600078) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 125353251864630) (lf 7674701319752812838968) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 981880382318608430) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215052822) (lf 1022425976996937748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139))) (node (node (lf 1279038238836817932) (lf 125353251864672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548465) (lf 112158508154932) (lf 1548465) (lf 1548465)) (node (lf 6510338135) (lf 1044959919260631078) (lf 6510338135) (lf 6510338135)) (node (lf 3178809) (lf 120957017702422) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3252619) (lf 120957286219812) (lf 1597579)) (node (lf 8560118009301034123428) (lf 6442893340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504331) (lf 954865383906115642) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 990876589812301836) (lf 1859787) (lf 1859787))) (node (node (lf 15944059559947) (lf 1035922481221517356) (lf 8560118002699601379364) (lf 15944059559947)) (node (lf 7010555477762724118670) (lf 918828887084269612) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839151171) (lf 126451354222688) (lf 5839151171) (lf 5839151171)) (node (lf 7852564533) (lf 7969687072256372719630) (lf 7852564533) (lf 7852564533))) (node (node (lf 954846693886673028) (lf 102263507877946) (lf 990906279847919676) (lf 954846693886673028)) (node (lf 103916399648923) (lf 7896044228741662457902) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191327264458147414166) (lf 124809334931478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260685) (lf 7010501419716539875348) (lf 3260685) (lf 3260685))) (node (node (lf 1288081174635429910) (lf 125353386180708) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 55531042086981) (lf 125351037239348) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 1022425979412856888) (lf 1876195) (lf 1876195)) (node (lf 3195205) (lf 6936768487716607623190) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3506559) (lf 1044931881311469616) (lf 319495)) (node (lf 24741897609229) (lf 963882476215304220) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960662733) (lf 8486529196882861523002) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 7231862344203410636812) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 95666437881902) (lf 7010591501604692099110) (lf 1171471)) (node (lf 11879702697) (lf 94565516623916) (lf 11879702697) (lf 11879702697)) (node (lf 64327403610133) (lf 1022395190134030348) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023641) (lf 1044923084010487822) (lf 2023641) (lf 2023641))) (node (node (lf 3825410069) (lf 112159246745676) (lf 8560226106682844512324) (lf 3825410069)) (node (lf 68723570860077) (lf 963865986225324078) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564384921) (lf 124806919094328) (lf 14564384921) (lf 14564384921)) (node (lf 3162395) (lf 8560136008302017871892) (lf 3162395) (lf 3162395))) (node (node (lf 55528894308389) (lf 8456634373) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 102261024309302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003056068993060733092) (lf 1130525564877914172) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342673) (lf 7969849206241004863510) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187975) (lf 117653515763717) (lf 936853186835775550) (lf 1187975)) (node (lf 97318390243469) (lf 1035945568885194780) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966988999) (lf 112158508449868) (lf 14966988999) (lf 14966988999)) (node (lf 62129454063665) (lf 8191201122429109239820) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 125353251864628) (lf 7231970450385677025328) (lf 14026940559)) (node (lf 31339638464533) (lf 94565516967980) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 124805308334094) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040507) (lf 8191201123528620867598) (lf 1040507) (lf 1040507))) (node (node (lf 1946378251) (lf 1026938371710943318) (lf 1946378251) (lf 1946378251)) (node (lf 8523341883) (lf 6442893364) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 1022413883442593828) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 7010456384819777716246) (lf 3260711) (lf 3260711))) (node (node (lf 56628540203047) (lf 94565516541980) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 1035945568885194806) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1044959922079203408) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 891800697484918810) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3309929) (lf 7674701303260138422298) (lf 548899)) (node (lf 7046832169) (lf 119852807651356) (lf 7046832169) (lf 7046832169)) (node (lf 5167996995) (lf 8456732726) (lf 5167996995) (lf 5167996995)) (node (lf 811083) (lf 990873291277369356) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 94561624227845) (lf 127558114082920) (lf 1812062219)) (node (lf 34637904994319) (lf 126452159528988) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750395921) (lf 1035945570495938646) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056419) (lf 7305586271203111387150) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 7516635143) (lf 8191291218610912624696) (lf 14161240211)) (node (lf 1515689) (lf 95665028235310) (lf 1515689) (lf 1515689)) (node (lf 135804653084887) (lf 124805308399638) (lf 135804653084887) (lf 135804653084887)) (node (lf 3416479) (lf 747685509006147604) (lf 3416479) (lf 3416479))) (node (node (lf 1279055281468375052) (lf 7516979205) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1515681) (lf 1026937269984591924) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 846773495223779376) (lf 8523604059) (lf 8523604059)) (node (lf 3359035) (lf 6936714444521079078934) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 828753601639153702) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 8321941532) (lf 3020251147) (lf 3020251147)) (node (lf 12249124497688531386436) (lf 8486466146488078221370) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 828750301762093068) (lf 1663147) (lf 1663147))) (node (node (lf 42334217805837) (lf 94566926483500) (lf 8191201135623248773156) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 1026915279751774252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698586323) (lf 8456634464) (lf 14698586323) (lf 14698586323)) (node (lf 16443547861) (lf 738678309348737038) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691192343) (lf 954875280114745420) (lf 999920076172542012) (lf 3691192343)) (node (lf 105015911211163) (lf 8486340039101441851438) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 1044959918186889238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 6936768486617095995412) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 125353386295396) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 8456503348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 1044959920468590648) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 6936804516513626652694) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 95666571690012) (lf 972878685319921720) (lf 1368199)) (node (lf 33538124849165) (lf 112158642372636) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 1035930176393625658) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307430383788) (lf 7010510422517748121612) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11745222795) (lf 95666438012974) (lf 8560118003799113007142) (lf 11745222795)) (node (lf 797232803100295312) (lf 837764095133827116) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308434414017740820) (lf 124805308317708) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577667257) (lf 990883187016384526) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805780631) (lf 1026937272199315540) (lf 8560226107782356140102) (lf 10805780631)) (node (lf 68723570810909) (lf 95665028595758) (lf 68723570810909) (lf 68723570810909)) (node (lf 1794139) (lf 124807321747518) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 8191210134026410508308) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414891845003001860) (lf 8456732677) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 963882476215304246) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563847118798918) (lf 138003474792510) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359063) (lf 8191237156723686408214) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1187973) (lf 9060483100) (lf 1044939577892864062) (lf 1187973)) (node (lf 130304007577741) (lf 119853210615836) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988943) (lf 981901275321548884) (lf 14966988943) (lf 14966988943)) (node (lf 974965) (lf 990896381021896716) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 126450682724359) (lf 990895283926171696) (lf 11879587985)) (node (lf 31339772796951) (lf 1026915281362780204) (lf 31339772796951) (lf 31339772796951)) (node (lf 9002984002601856041108) (lf 1022424877082640398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056379) (lf 8191210130727875624974) (lf 2056379) (lf 2056379))) (node (node (lf 6107389979) (lf 117656670568534) (lf 6107389979) (lf 6107389979)) (node (lf 8523341871) (lf 8456159284) (lf 8523341871) (lf 8523341871)) (node (lf 9224362949183415074970) (lf 1022421580024102948) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457327) (lf 8191048005539336503318) (lf 3457327) (lf 3457327))) (node (node (lf 127005338443943) (lf 95661135872028) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 119853210615862) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 720654015100207116) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375457) (lf 999887088542007322) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 8560145018799807512602) (lf 1335429)) (node (lf 12416524455) (lf 7516618780) (lf 12416524455) (lf 12416524455)) (node (lf 1679563) (lf 8412634134196832010298) (lf 1679563) (lf 1679563)) (node (lf 1941731) (lf 6124994649384040972300) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 918828887084204039) (lf 7010555471708161441828) (lf 13624254603)) (node (lf 97318524510351) (lf 8456732700) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 119854284406874) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859763) (lf 8191029986742780477454) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 8321941511) (lf 7674701321951836094524) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 918829986595913774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631495) (lf 1022413882503069718) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 855771900063236116) (lf 3211529) (lf 3211529))) (node (node (lf 4228079631) (lf 8322285575) (lf 4228079631) (lf 4228079631)) (node (lf 4765294659) (lf 117654187327540) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1022431476434206768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506491) (lf 6789149499130388987926) (lf 3506491) (lf 3506491)))) (node (node (node (lf 565253) (lf 3473789) (lf 120957420437542) (lf 565253)) (node (lf 12550774955) (lf 963872580610506780) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 8486484160886587736122) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389533805) (lf 891800696545394700) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017453136398098436) (lf 95666571739182) (lf 999920074561929252) (lf 81000834017453136398098436)) (node (lf 62125695672361) (lf 837764092583657516) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 125352782200932) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 846764700405825550) (lf 8523800631) (lf 8523800631))) (node (node (lf 83573018345606) (lf 112159112298572) (lf 8191237178713918963774) (lf 83573018345606)) (node (lf 9224227824150619963546) (lf 918829989951537198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691792317210438565960) (lf 1130506870898262042) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277077) (lf 6936804515414115024916) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 126452897906790) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 126452293746740) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 882808887701962812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 7010609507207108591638) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204807) (lf 3624108037) (lf 855787294031331388) (lf 204807)) (node (lf 90673421238057828838834188) (lf 1026937269984591900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 102263038017594) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 990888684440387596) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 95665967710215) (lf 7674701309857208188966) (lf 3288473615)) (node (lf 3959873587) (lf 918828889500385324) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 1022418279878557708) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443580633) (lf 7674638246268285353998) (lf 16443580633) (lf 16443580633))) (node (node (lf 12416393365) (lf 116557159039060) (lf 999920077514719312) (lf 12416393365)) (node (lf 12685107373) (lf 1035923579323858990) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825607806998102042) (lf 124808529707088) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178789) (lf 990906277163565076) (lf 3178789) (lf 3178789))) (node (node (lf 774711505958748292) (lf 94561624227868) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512067) (lf 963886874261880886) (lf 13490512067) (lf 13490512067)) (node (lf 135805324288199) (lf 1022435875822960708) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178841) (lf 999920073622405142) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253521) (lf 8926396444) (lf 999906880153960516) (lf 1253521)) (node (lf 130304812884109) (lf 119855089664028) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040845511) (lf 116556689047636) (lf 16040845511) (lf 16040845511)) (node (lf 974899) (lf 8560172032700990390284) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 8926511156) (lf 8191210149419573297200) (lf 1204243)) (node (lf 31339772698647) (lf 94566322405420) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 1044959917650018318) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711436586065690684) (lf 6124994653782087483412) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 102264984453258) (lf 117656670683222) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564861) (lf 102261024309300) (lf 1564861) (lf 1564861)) (node (lf 14832845012) (lf 1022439172210409508) (lf 14832845012) (lf 14832845012)) (node (lf 3326257) (lf 792721505414152214) (lf 3326257) (lf 3326257))) (node (node (lf 1035920284480454790) (lf 963865983540641820) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 125351037239350) (lf 7047094345) (lf 7047094345)) (node (lf 15638257893) (lf 6936615359831718608908) (lf 15638257893) (lf 15638257893)) (node (lf 3375461) (lf 7010510430214329516058) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 7674692296060883664922) (lf 155655)) (node (lf 3288670247) (lf 95665833492508) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 125351842578486) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 6051198665889813790732) (lf 909421) (lf 909421))) (node (node (lf 1646761) (lf 8321728519) (lf 120960239009872) (lf 1646761)) (node (lf 8707709974640019669132) (lf 8322285596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 999913480043151502) (lf 981902372954128470) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007267) (lf 990873291411587086) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 117656670355510) (lf 990895284463042616) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 918829986595897390) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641372183) (lf 846758100450377748) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 8191029990041315360788) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 33537051025429) (lf 1035947769988956250) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685090977) (lf 954875276826345524) (lf 12685090977) (lf 12685090977)) (node (lf 69825498701915) (lf 1022421580158320678) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 891800697216483350) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3391859) (lf 846766900637040676) (lf 1597575)) (node (lf 12416589993) (lf 116553870131228) (lf 12416589993) (lf 12416589993)) (node (lf 1794251) (lf 8412670162993851039802) (lf 1794251) (lf 1794251)) (node (lf 2056431) (lf 720660612170072076) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 1026915281966759980) (lf 7010591500505180471332) (lf 13624369291)) (node (lf 96218744414351) (lf 783720901618548780) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 119855224062042) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 6936669404126758780942) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840616371656237060) (lf 102263507648570) (lf 8560172059089269456956) (lf 83418980840616371656237060)) (node (lf 105016045559979) (lf 95665967775790) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653068439) (lf 1022425977131155478) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 1044923084413141012) (lf 3178765) (lf 3178765))) (node (node (lf 6375858199) (lf 1035953267681312868) (lf 6375858199) (lf 6375858199)) (node (lf 14161600707) (lf 119853210615860) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 846777891659677752) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 990883187553255446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3408255) (lf 972874287273410608) (lf 1105927)) (node (lf 12550758563) (lf 102262098051100) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 102262098362426) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 1044923083876270092) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 954858787440328750) (lf 8191147093527231856678) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 94564442882092) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 8456732784) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023639) (lf 972865489972428814) (lf 2023639) (lf 2023639))) (node (node (lf 1677910037) (lf 112157702848519) (lf 8560289153779092930622) (lf 1677910037)) (node (lf 33539064504349) (lf 8043744282121173909550) (lf 33539064504349) (lf 33539064504349)) (node (lf 12691792317210304249880) (lf 124805576917028) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277079) (lf 7969840197942238478356) (lf 3277079) (lf 3277079))) (node (node (lf 29139809902627) (lf 8926494832) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377247941) (lf 954865381221548086) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229124) (lf 120958896332860) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211601) (lf 8191201127926667378710) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598041) (lf 112159246352412) (lf 1044938478381236284) (lf 598041)) (node (lf 95119232770189) (lf 981902372551442460) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415751) (lf 981896876469731404) (lf 14027415751) (lf 14027415751)) (node (lf 16040911023) (lf 7674692288364302270476) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 112159112134708) (lf 8191183127821809025072) (lf 9731956877)) (node (lf 29140480991253) (lf 963864886579478572) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 1022431474018287628) (lf 119311307415701) (lf 119311307415701)) (node (lf 15638143161) (lf 8191183109130111352846) (lf 15638143161) (lf 15638143161))) (node (node (lf 7969822190145161576596) (lf 117654187327493) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705591) (lf 102258474139700) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733373595) (lf 138003608764510) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326245) (lf 720660612841160726) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 981879282806915100) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 116556688949302) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394278) (lf 1022439174492110918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342681) (lf 846764701211131930) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286731) (lf 3178857) (lf 8560136011600552755226) (lf 286731)) (node (lf 3825541157) (lf 112155286732828) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 126452293746742) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 7010429357724455305228) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 783720902088310828) (lf 999917875270238296) (lf 1812045835)) (node (lf 34637904994343) (lf 125352647884828) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071978770662473870) (lf 117656200675414) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023651) (lf 6493929531958414721038) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 126450682740741) (lf 990896383974686776) (lf 12013723795)) (node (lf 11511025036863824265240) (lf 95663954493486) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038389123694614) (lf 124809334915092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227907) (lf 7231817312605183361044) (lf 3227907) (lf 3227907))) (node (node (lf 1279055281468424212) (lf 126450683084805) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1548449) (lf 963886874261880884) (lf 1548449) (lf 1548449)) (node (lf 8523620447) (lf 1022418282294476848) (lf 8523620447) (lf 8523620447)) (node (lf 3227961) (lf 999887088273571862) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335443) (lf 3449251) (lf 999889287967916068) (lf 1335443)) (node (lf 1400875) (lf 125351036895260) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 954865384040333370) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 738678309214519308) (lf 1859755) (lf 1859755))) (node (node (lf 42333143932939) (lf 1035922479140667399) (lf 7010609514903689986084) (lf 42333143932939)) (node (lf 8781505959783715651750) (lf 954857684640104492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 126452159529056) (lf 6107586627) (lf 6107586627)) (node (lf 7852433461) (lf 990876589946519566) (lf 7852433461) (lf 7852433461))) (node (node (lf 116558232961156) (lf 102263037575173) (lf 8191291220809935880252) (lf 116558232961156)) (node (lf 103916399583387) (lf 8043618181331607306286) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571222) (lf 138003474464790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 990882087907393556) (lf 3293453) (lf 3293453))) (node (node (lf 1288081174635429902) (lf 125353252061284) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 97926090784102505085681668) (lf 126450683084852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 1022431476971077688) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 7010555464011580047382) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3539327) (lf 846777895753318456) (lf 581639)) (node (lf 33538393350181) (lf 112156629106716) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 1026922977138868282) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 7305649320498383061004) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448974183116652550) (lf 95666572099630) (lf 7674674288259443916838) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 94566321930284) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623812) (lf 1022398488668962828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023609) (lf 6493992582353198022670) (lf 2023609) (lf 2023609))) (node (node (lf 5972893717) (lf 112159112544332) (lf 8560262135479863541828) (lf 5972893717)) (node (lf 68723570860061) (lf 981880384734838830) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564368585) (lf 103364831240252) (lf 14564368585) (lf 14564368585)) (node (lf 3375389) (lf 7674701299961603538964) (lf 3375389) (lf 3375389))) (node (node (lf 55528894341157) (lf 8926511216) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 102262098051126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 1044938474623098940) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375445) (lf 990896381692985366) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253511) (lf 117656804573212) (lf 972881983854805054) (lf 1253511)) (node (lf 130304007577765) (lf 117655261069340) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730823) (lf 112158642667596) (lf 16040730823) (lf 16040730823)) (node (lf 13577312605488510992464) (lf 8560136003903971360780) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 125353386082356) (lf 7305757426680649449520) (lf 10805715085)) (node (lf 33538661720085) (lf 94566322274348) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406084) (lf 137999447867406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007707) (lf 7674701296663068655630) (lf 1007707) (lf 1007707))) (node (node (lf 3959660571) (lf 1026938371845161046) (lf 3959660571) (lf 3959660571)) (node (lf 4228309039) (lf 125351036895284) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 1022418281489170468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309863) (lf 7674539171474529533974) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 94566321848348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 117655261069366) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 1022439175700070488) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490139) (lf 936836693758705690) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 7969849208440028119066) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 6442876956) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 7822338323837052616762) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 8559955859918876213260) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 94566925910060) (lf 1044957170078908510) (lf 9597722763)) (node (lf 25841409253391) (lf 126452293746716) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 117656066588758) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056403) (lf 7674521152677973508110) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 9060614198) (lf 8191327247407931654200) (lf 7748434236364146507923)) (node (lf 1515673) (lf 95665833541678) (lf 1515673) (lf 1515673)) (node (lf 122610110881943) (lf 137999447932950) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 792721505279934484) (lf 3514795) (lf 3514795))) (node (node (lf 1812127759) (lf 8926396512) (lf 1812127759) (lf 1812127759)) (node (lf 1450145) (lf 116555749425204) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 1130506872374657072) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 990882088041611286) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3391869) (lf 846768000148668454) (lf 106501)) (node (lf 3959808043) (lf 8456159260) (lf 3959808043) (lf 3959808043)) (node (lf 12248998395249496195084) (lf 963872583160873018) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023323630321834) (lf 846764700271607820) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 80999653353768227677749252) (lf 94566926499884) (lf 7674701308757696561188) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 94565516607532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916739) (lf 8456732768) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 747685508603494414) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 963882479369502796) (lf 1044956072446328892) (lf 5838921751)) (node (lf 102816351084699) (lf 837765195719196718) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 124805308432410) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 7010555462912068419604) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 126451354222597) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 125351842578484) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 855787289937690684) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 7674674279463350894614) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 8925904924) (lf 120958628397112) (lf 1630343)) (node (lf 59926403915789) (lf 963886874261880860) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 1035930177198932026) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 6936768482219049484300) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 95666572230702) (lf 7010609516003201613862) (lf 783705509597364358)) (node (lf 1466419) (lf 837764096207568940) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 1022407284762116108) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007273) (lf 8191102044336818536462) (lf 2007273) (lf 2007273))) (node (node (lf 12416393367) (lf 1035944471588290644) (lf 8560262136579375169606) (lf 12416393367)) (node (lf 68723570745373) (lf 95665833902126) (lf 68723570745373) (lf 68723570745373)) (node (lf 12765696389844703002698) (lf 138001461280830) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3359007) (lf 7674728321559367811092) (lf 3359007) (lf 3359007))) (node (node (lf 95119098552483) (lf 8926511228) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736542807803314182) (lf 112157702848566) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798886) (lf 1044959920871243838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408215) (lf 8191246163922941165590) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253509) (lf 125353386082332) (lf 891820489096872004) (lf 1253509)) (node (lf 103915460010125) (lf 1026940568519524380) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730767) (lf 981901275455766612) (lf 16040730767) (lf 16040730767)) (node (lf 958547) (lf 8191210129628363997196) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 126452897726516) (lf 8191201142220318539824) (lf 14027071633)) (node (lf 34638441930791) (lf 1026915281496997932) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1022431474152505358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436586065756268) (lf 8560145012202737745934) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 85232590957988797898440714) (lf 117656804786262) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325103) (lf 918836583665713204) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 1022424878559035428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211569) (lf 8559982887014198624278) (lf 3211569) (lf 3211569))) (node (node (lf 127005338427555) (lf 837765192095219740) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 1026940568519524406) (lf 5973286981) (lf 5973286981)) (node (lf 108807456308923179341512744) (lf 6051171644292049518604) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408225) (lf 1044923084815794202) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 999920073890840602) (lf 1597573)) (node (lf 15637749927) (lf 8321925148) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 8486421110491804434490) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 6936651388628737638412) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 954857687928700972) (lf 990888686051000356) (lf 10403045515)) (node (lf 97318524477583) (lf 783720896652492844) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 119855089713242) (lf 14027432137) (lf 14027432137)) (node (lf 1728691) (lf 8559964868217642598414) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 8926511158) (lf 990896384243122236) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 954858784151748654) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631447) (lf 846759199962005526) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 936836693356052500) (lf 3227913) (lf 3227913))) (node (node (lf 6375563279) (lf 9060712544) (lf 6375563279) (lf 6375563279)) (node (lf 97322144410151951708749891) (lf 1026938369496236084) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457315920) (lf 1022435874480783408) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 6936723451720333836310) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155205) (lf 3506557) (lf 828759099197292592) (lf 1155205)) (node (lf 11611234443) (lf 981886979388424220) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 981886980865081402) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 936836692819181580) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835723) (lf 95666437537838) (lf 6789194543922755797030) (lf 112711552835723)) (node (lf 62125695672337) (lf 918828887084285996) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 125352782299236) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 855771899660582926) (lf 7986798679) (lf 7986798679))) (node (node (lf 963853893275631750) (lf 1035940071326973957) (lf 8191291221909447508030) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 7896161322331974303790) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103971162662587912732344344) (lf 1022421579353014298) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293461) (lf 7010591491709087449108) (lf 3293461) (lf 3293461))) (node (node (lf 11476983971) (lf 126452293746693) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 8322416692) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132933) (lf 1022424880169648188) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293511) (lf 7305757412386998288406) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598023) (lf 8925921308) (lf 936852087324147772) (lf 598023)) (node (lf 90673421238059478307602444) (lf 1035944469373550620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 102263038115898) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 8191147079233580695564) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 95666572345390) (lf 990896382766727206) (lf 5435957263)) (node (lf 12550824099) (lf 954857686519414828) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785941) (lf 846753702403866636) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443580601) (lf 990888684574605326) (lf 16443580601) (lf 16443580601))) (node (node (lf 14563877013) (lf 116557293256788) (lf 1044957174105440350) (lf 14563877013)) (node (lf 12685099180) (lf 1035923580263383086) (lf 12685099180) (lf 12685099180)) (node (lf 122610379350227) (lf 124809066578008) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195173) (lf 8191291198819703324692) (lf 3195173) (lf 3195173))) (node (node (lf 8412490009117514285188) (lf 837764092583575580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 981901273039798326) (lf 14430052551) (lf 14430052551)) (node (lf 135805324288167) (lf 124809335308356) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211609) (lf 8560289131788860375062) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384593) (lf 7516422151) (lf 1044942876427747396) (lf 1384593)) (node (lf 6936768500368374268044) (lf 119855223881756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966907023) (lf 1026937271729553492) (lf 14966907023) (lf 14966907023)) (node (lf 679987) (lf 999920072951316492) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 8456142855) (lf 7969876242132420296752) (lf 1543675923)) (node (lf 65424767508503) (lf 94566456623148) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587159) (lf 124805308383252) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020088513050675347516) (lf 6789077440436839301140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119857170497674) (lf 117656804900950) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819308705) (lf 1035930175722176564) (lf 12819308705) (lf 12819308705)) (node (lf 14832845004) (lf 1044959919126413348) (lf 14832845004) (lf 14832845004)) (node (lf 3375413) (lf 828750302433181718) (lf 3375413) (lf 3375413))) (node (node (lf 1035923583082487942) (lf 981880382318559260) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 7516979254) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 7010402336126691033100) (lf 15638257833) (lf 15638257833)) (node (lf 3391845) (lf 6936768489915630878746) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286727) (lf 3424615) (lf 7969840201240773361690) (lf 286727)) (node (lf 3825541159) (lf 95665967710236) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 125352647884854) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 6493920523659648335884) (lf 893027) (lf 893027))) (node (node (lf 7379454317793767374980) (lf 9060712476) (lf 999913477223727184) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 8456503324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074081079438) (lf 981902374967394390) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007251) (lf 5682272792713718054926) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 8926265398) (lf 8191201146618365050936) (lf 12013707411)) (node (lf 1515577) (lf 954858784151732270) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 1022420479438716948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 115457101795695841518534718) (lf 720660612706942996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 33537051025421) (lf 119855693824090) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548473) (lf 963882476215304244) (lf 1548473) (lf 1548473)) (node (lf 6510338139) (lf 1022424878693253158) (lf 6510338139) (lf 6510338139)) (node (lf 3424567) (lf 936836693490270230) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3424627) (lf 855774099891798052) (lf 1204363)) (node (lf 15637815465) (lf 117653515976732) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 8486457139288823463994) (lf 1663115) (lf 1663115)) (node (lf 1958091) (lf 6789095450437302304780) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 1026915279751708679) (lf 7969822192339821985828) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 94561624293420) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 119855224160346) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 7010456380421731205134) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108257235091) (lf 1026922978548154426) (lf 7969885255928744820796) (lf 117108257235091)) (node (lf 105016045559963) (lf 7527109347266800336942) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804116066455) (lf 1022431474689376278) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 6493992585651732906004) (lf 3195149) (lf 3195149))) (node (node (lf 6375858191) (lf 125353251962980) (lf 6375858191) (lf 6375858191)) (node (lf 8338874188302428700867) (lf 119854284357684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 1022420481854636088) (lf 811075) (lf 811075)) (node (lf 3424579) (lf 8191102048734865047574) (lf 3424579) (lf 3424579)))) (node (node (node (lf 122887) (lf 3441023) (lf 120958091526192) (lf 122887)) (node (lf 12550758539) (lf 102262903357468) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 102262903668794) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 6936714439023520940044) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891447050372) (lf 963865986695086126) (lf 8560081975002093977638) (lf 918828891447050372)) (node (lf 97318524526761) (lf 1026915279751790636) (lf 97318524526761) (lf 97318524526761)) (node (lf 46734814781461) (lf 138001326563388) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 120957017636878) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 112159246647372) (lf 7674737355146901635140) (lf 3825410071)) (node (lf 68723570860085) (lf 963865984212058158) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384981) (lf 124805711134758) (lf 14564384981) (lf 14564384981)) (node (lf 3293463) (lf 990895282047123476) (lf 3293463) (lf 3293463))) (node (node (lf 29140078338083) (lf 8322416647) (lf 29140078338083) (lf 29140078338083)) (node (lf 7822338331541218279556) (lf 963872580610506806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041039229092) (lf 124809335242812) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 8560136009401529499670) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598057) (lf 116557158711324) (lf 882809991307231294) (lf 598057)) (node (lf 103915460059277) (lf 117654187327516) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989003) (lf 981896877409255500) (lf 14966989003) (lf 14966989003)) (node (lf 1958063) (lf 7969840193544191967244) (lf 1958063) (lf 1958063))) (node (node (lf 10805715087) (lf 116557158711348) (lf 8560118009296671146032) (lf 10805715087)) (node (lf 33538930286629) (lf 963864886713696300) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704738771093) (lf 1022435872064864268) (lf 134704738771093) (lf 134704738771093)) (node (lf 1108019664322756792) (lf 7010609502809062080526) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1269787) (lf 117656670437462) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 116553870131252) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 127558583844968) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 6493947550754970746902) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 94564442800156) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 117654187327542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 1022435876628267088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 855771900465889306) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3228009) (lf 7231979445490303877146) (lf 548875)) (node (lf 7046766629) (lf 116553870114844) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 8322416694) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 7231790286609372577804) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 94566925893676) (lf 1044953871544025176) (lf 2885787659)) (node (lf 26941189316623) (lf 125352782102556) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 8486529212276024311894) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 6936651389728249266190) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 126452763508790) (lf 8191210153817619808312) (lf 14161207443)) (node (lf 1405154423445192728) (lf 1026916379263402030) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610110882003) (lf 1022439171136667668) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260675) (lf 990876590349172756) (lf 3260675) (lf 3260675))) (node (node (lf 1279055281468424204) (lf 126452763508832) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12416589985) (lf 981901273039798324) (lf 12416589985) (lf 12416589985)) (node (lf 69825364451415) (lf 846773493613166640) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277113) (lf 1044923084547358742) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1044925284241702948) (lf 1597587)) (node (lf 3154485291) (lf 126450682740764) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 963872581281824826) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 747685508469276684) (lf 2056395) (lf 2056395))) (node (node (lf 24740957921293) (lf 94566926385196) (lf 7674692301558441803812) (lf 24740957921293)) (node (lf 8781442908838841073806) (lf 981879282806980652) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586579) (lf 126452293746784) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 8191048001141289992206) (lf 2007269) (lf 2007269))) (node (node (lf 116558434312324) (lf 102263507894330) (lf 8560226102284798001212) (lf 116558434312324)) (node (lf 105015911276715) (lf 837765194645454894) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076770979996205891734) (lf 1022439171270885398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326221) (lf 6789149498030877360148) (lf 3326221) (lf 3326221))) (node (node (lf 1288081174635397134) (lf 125353386279012) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 97926681079912863791333380) (lf 7516979252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 124809335210040) (lf 1859779) (lf 1859779)) (node (lf 3260741) (lf 990888685111476246) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 94566925828124) (lf 855785095008075832) (lf 1171591)) (node (lf 26941055082509) (lf 112157702848540) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1026922977944174650) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 7674584201973245181964) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387275) (lf 1026916381478387758) (lf 990893084231794726) (lf 96216999387275)) (node (lf 11879686313) (lf 94566456148012) (lf 11879686313) (lf 11879686313)) (node (lf 12544182333624451366932) (lf 1022399588180606988) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577798361) (lf 6936714440123032567822) (lf 16577798361) (lf 16577798361))) (node (node (lf 5973155865) (lf 963886877550231636) (lf 999920076709412932) (lf 5973155865)) (node (lf 33538661785629) (lf 1026916379263762478) (lf 33538661785629) (lf 33538661785629)) (node (lf 14564368537) (lf 124807187529788) (lf 14564368537) (lf 14564368537)) (node (lf 3391773) (lf 7969849205141493235732) (lf 3391773) (lf 3391773))) (node (node (lf 88253503491431971867082756) (lf 8456634375) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167501956) (lf 102262903357494) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 1044959920737026108) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 8191210135125922136086) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384583) (lf 8926265372) (lf 120959031050302) (lf 1384583)) (node (lf 103915728511117) (lf 117656066375708) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027382927) (lf 963886876946251860) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992432) (lf 7674701295563557027852) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 126450682724357) (lf 7674692308155511570480) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 94566456492076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 1022413881966198798) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007675) (lf 7969849201842958352398) (lf 1007675) (lf 1007675))) (node (node (lf 6107144219) (lf 1035945570965700694) (lf 6107144219) (lf 6107144219)) (node (lf 69823216672815) (lf 7516635188) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029675162) (lf 846766896543399972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457325) (lf 7969687076654419230742) (lf 3457325) (lf 3457325))) (node (node (lf 88859811084653856798556166) (lf 94566456066076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 117656066375734) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 124809469722718) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 972865490777735194) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 990896381961420826) (lf 1138821)) (node (lf 11342766245) (lf 125351036878876) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 8043699252721969889338) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 720658413146783756) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 837764097616855084) (lf 6789194542823244169252) (lf 10403029131)) (node (lf 34637770711055) (lf 8322416668) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 117656200806486) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056371) (lf 7969669057857863204878) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 8321941509) (lf 999920075904106552) (lf 1220629)) (node (lf 1531963) (lf 95665967759406) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 1022407285433204758) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 828750302298963988) (lf 3383707) (lf 3383707))) (node (node (lf 4228079639) (lf 9060614240) (lf 4228079639) (lf 4228079639)) (node (lf 855787295642878112) (lf 116556554731572) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14967070935) (lf 1022424879364341808) (lf 14967070935) (lf 14967070935)) (node (lf 3440955) (lf 8191093041535610290198) (lf 3440955) (lf 3440955)))) (node (node (node (lf 172037) (lf 3416479) (lf 855775199403425830) (lf 172037)) (node (lf 11745468587) (lf 918836583665713180) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 963872583295090746) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 855771899526365196) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 94566456066055) (lf 990896382632509476) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 94566321913900) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1035953267077333092) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 792721504877281294) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 963882479503720524) (lf 8560289152679581302844) (lf 84023517546404981246148614)) (node (lf 9224227824150620029098) (lf 837765196524503086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348821) (lf 137999447965722) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 7231916391796985692180) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 126452159528965) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 125352782102580) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304280644) (lf 1022421581634715708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211591) (lf 990893083158052886) (lf 3211591) (lf 3211591)))) (node (node (node (lf 57349) (lf 3489890311) (lf 999900283084193848) (lf 57349)) (node (lf 90673421238059478307651620) (lf 981901273039798300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 1035930177333149754) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211047) (lf 7010555458514021908492) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 95666438111278) (lf 8191201136722760400934) (lf 1187857)) (node (lf 3691421747) (lf 837764097012875308) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237843) (lf 1022408384273760268) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007257) (lf 6936768483318561112078) (lf 2007257) (lf 2007257))) (node (node (lf 14563877015) (lf 116557158940756) (lf 990910679236673616) (lf 14563877015)) (node (lf 11658617006051033448476) (lf 95665968119854) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12765696389844703002650) (lf 124807724400708) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490079) (lf 990899680093700116) (lf 3490079) (lf 3490079))) (node (node (lf 125905692565667) (lf 8456732679) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 112158508154934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563297027211302) (lf 1022425980218163268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424599) (lf 990906277297782806) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384581) (lf 126450682527749) (lf 936856485370658884) (lf 1384581)) (node (lf 130304812884133) (lf 1035947767908483100) (lf 130304812884133) (lf 130304812884133)) (node (lf 13624729743) (lf 116555749523540) (lf 13624729743) (lf 13624729743)) (node (lf 958515) (lf 7674728317161321299980) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 8926396468) (lf 8560136023695180660784) (lf 14027202705)) (node (lf 34638441930775) (lf 1035922480617537580) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834291348) (lf 124809334865934) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14020088513050675347516) (lf 999920073085534222) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 120409073868947) (lf 117656670666838) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819316910) (lf 963872580610506804) (lf 12819316910) (lf 12819316910)) (node (lf 121510733455565) (lf 1022425978070679588) (lf 121510733455565) (lf 121510733455565)) (node (lf 3244337) (lf 738678309885607958) (lf 3244337) (lf 3244337))) (node (node (lf 783718705347707014) (lf 918829986595848220) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 119854284357686) (lf 7047028805) (lf 7047028805)) (node (lf 13282128667113555558440) (lf 6124958620587021942796) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490145) (lf 6936714446720102334490) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 747687708834709540) (lf 1138823)) (node (lf 11879653541) (lf 8456142876) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 918836586081779770) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 7010438364923710062604) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 963864887183458348) (lf 8191147092427720228900) (lf 11476787339)) (node (lf 105015240155279) (lf 783720896786710572) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432081) (lf 119855223930970) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056518695862450) (lf 720660612304289806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83417800140907063963435012) (lf 9060728886) (lf 8191210156016643063868) (lf 83417800140907063963435012)) (node (lf 94905178124558541550600218) (lf 95663954509870) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118211661586583) (lf 1022420479572934678) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 972865490375082004) (lf 3260681) (lf 3260681))) (node (node (lf 6375858203) (lf 8926511200) (lf 6375858203) (lf 6375858203)) (node (lf 13356277955) (lf 117655261069364) (lf 13356277955) (lf 13356277955)) (node (lf 193520556818520) (lf 124809335144496) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244349) (lf 7010510428015306260502) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1220741) (lf 3539325) (lf 846773497706807344) (lf 1220741)) (node (lf 11745452195) (lf 102261024309276) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 981886981670387770) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 972865489838211084) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552868493) (lf 95661135872007) (lf 6936768496512700645414) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 954857684640120876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 126452159610982) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 882793497424855054) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657945956486) (lf 1035940073407561804) (lf 8560226103384309628990) (lf 117657945956486)) (node (lf 9224227823600260169882) (lf 8412670156396781273134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691792317210438565912) (lf 1130507970409906202) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326229) (lf 990893083023835156) (lf 3326229) (lf 3326229))) (node (node (lf 12013854883) (lf 126452763705446) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 8456634420) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307766132901) (lf 891816086956720188) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 7674692293861860409366) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204817) (lf 9060139036) (lf 972880884343177276) (lf 204817)) (node (lf 97318390292645) (lf 116555749425180) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 963882476886474828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 6936804511016068513804) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 8925921332) (lf 8191210143922015158310) (lf 3288473613)) (node (lf 12550824083) (lf 954857687458938924) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237829) (lf 1022421578413490188) (lf 121510599237829) (lf 121510599237829)) (node (lf 1908953) (lf 8191147080333092323342) (lf 1908953) (lf 1908953))) (node (node (lf 12416458905) (lf 116557159055444) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 95665834033198) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 15235514528) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227941) (lf 8191327227616722354196) (lf 3227941) (lf 3227941))) (node (node (lf 1026913085091496068) (lf 918828887084204060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14430036163) (lf 116554675683382) (lf 14430036163) (lf 14430036163)) (node (lf 128108608413863) (lf 1044959921273897028) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227993) (lf 747685509408800794) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646737) (lf 9060614172) (lf 120959567921222) (lf 1646737)) (node (lf 8707709976289488486564) (lf 125351037239324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040648847) (lf 116556554960980) (lf 16040648847) (lf 16040648847)) (node (lf 111830139851395718072385586) (lf 720657313769357326) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 102263507337270) (lf 8191237171017337569328) (lf 1812111379)) (node (lf 34638307581975) (lf 94566456721452) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1022407285298987028) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902529118) (lf 6936651393026784149524) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119859250946194) (lf 119855693693018) (lf 119859250946194) (lf 119859250946194)) (node (lf 1564857) (lf 102262098051124) (lf 1564857) (lf 1564857)) (node (lf 14832795852) (lf 1022413883576811558) (lf 14832795852) (lf 14832795852)) (node (lf 3424565) (lf 846764700942696470) (lf 3424565) (lf 3424565))) (node (node (lf 1035923583015338118) (lf 95663954444316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 8322285622) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 990869992742436876) (lf 15638241481) (lf 15638241481)) (node (lf 3424613) (lf 7010555466210603302938) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p35979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20bc3a04825906e209433f51c58fba1cde41887368e4f1c9c8e282c4a5572ae41a38ad8a5534a8c38d52a787ce12323c3c82d0f0d4a963558827905a209c33f4731905e1cc2951c8310e4d4a8617d91f2a53f05840798086a53b0d2c1a3888ea53703d404347cd8f9a134294cc75d0e354a5e2a2871f80d21c7c3f0475f8ebe1c723efc7df0ebf20ac3e3418190561d7a0b1c163010d05fe0c0802702fd4806118834b063d1bd68b686a50c121bd227bc425240113be277868709ed4a5693c85730c6a130425f823d047200ca949c3a5073e13b2948c2df05ba48c2947c79d0f4a1fba8ccc6ef06ca49523f3c5a123321f9a93ac6c124e91f5e41687d6a51b1e943ce480990422022904c6ef06ca4822945c6ef05b60d8c18d484190821e4c380c6eb0e0219ec18d52898d72165437f5287a33e20ca942c66f056e0ab2941c4a90b061552940c6ef02e6161c2ac527fa44e18d293ec8370fe949ee35b865d0dfd49e631586990ae549de2128634a4eb04d418252298fee48a2939c68905ba13b41dc8032a4e3199c31a526f89221682936c41b08b149ae2058086a46f107c25985770ae545963799161067a459416e82df246d1d2e417874aa4d31c7c03451618de618cc122824722c11e36415878c8f231fc43c852678cb21c5a932c6590dfd48ce379869d05ba0b7c9198574a4c71bcc2b7869d067d1c4e3898834a4371bb420a864724354986379824106ea0cea92fc2410c6949761e284588e2f1bb43fb8717245147fe344869d09e11c5e3f386ff0e2e19cc8ff525b90861f9a914c6ed0ab2155c3079228a4b319848d351958de605e4215919524b11c163758704a4b31bcc12381790679495e03f80830361495635d87028fef1ba442088450e2e1c4c41987e924a91c5638a87f6a3e301a48f88310a4ab15642ab86090cea1bd2929c10b02f949460858140a49f19648d3524d8a6e142291fc649247e1bfa7cfc4b5096e00ca298c13506da07ac7cf452b8a621a3c295524b8cc21bac35d836f0e01492621384230065491e37586f5241a491637586b70cba1c022ebc5a50bad490e2d6866307ca1b1c2f452418836487a91fd20d0df548f610e82170b8d205e2d685b103f1185e38b88170c2d48ee30b88331086205a3f6c7150fd948e641b87e8a46f10ac9195235814a05dc919c429006548c6210841d0065465e8cb87e8a45f00bc0be522d8bda1752915c807108d48a633c86fea44f16bc2d880328f8720843e152258cde488e41a8837103948868b3881aa43f19448eb521d882a1bac90dc8450e261fa4420871710661bd433a8554a433196490bc6eb0e0148563268634a427090415852118196121a907c5ab0c9e475a906d1fb1081201e4168806a41708bc15c8298a4130b6c18d520782ae04ea902c63b24071ba437a5201897215b237fc6eb0dfd47fe41986f4a3fb1f9c8fdc84310651dce4108772a3f307dc33281faa3ef040c09551f580a607dc33291b0a3e70c3c03491f18f1e1c7e40c871ea3df010410b81b703bd030601e826f018147b625c856ea3d70424083869ea3d300fc358812ea3cf1a4434e85288a27143c289869ea097479c81e82152095479e108821320b1423e844908f07f6420a844c3fd07f242228f2c03f02b6021a8f1c5df080a14828f0c1b703b9477e1a5917aa3bb41a41f89072a3b3086410b827ea0fb476483e83f32111476e3268602a10335641f68d5aa0eb41d484083eb20f941d61f883f720e947661fd83f720ed475e379823b0c69475633191d3883618d28dfc237237d407e102820b203d4746104820f203d14860298520a39f084c1079020a39b084418551cb82f605f4199856b0c694726082815b0251471e11b8651083e18d28e2c8310ee9470e03f807d00d614860fd803107cd146e290851b0d3d47061ba8ad8a37f199415751bd80aa101404351bb896605f28dcc275236546de0828128a36b46cc061865104fd46ce01e80c08ebb20c43ae51af80a646ba8d8c21723610e3e1be838f070a43a28d8c053036e07ea8d7c1fb0036021a8d6c053043207f23dac82f0f691bf638b88330df946ae37487930f361c5c38a88330fda155c2ac86750c121bf28d4c313062a021a8d3c6eb0d760dc438351a5881e021a8d1c07b0aa14686333848ca33f210c3c9519d8dd60b6c35d832322fa1c028cdd18b0b39466642187f2a32f1c4c42251958d3a15d28afd15f0ae9464e379823b06b60cea8bcc64b22f145d62d186ab0c8a45d28c8c5370b3917162d585c4a31f1bc420f8572a31b1bac1b5816d069208c418f518ba2ce1fca5dcccc1177232fa8c4c1350355460e37884b90b2e10942b651738de212e42cb84250ae92ee62c686eb22e62ee441987171082460a5dcc6eb1771461e2d583c50b992ee65dc86a70df20d4c54851858d4e19241a886f6a3071c0c35d8c0aa3031bac8c0517b8dd645ea8c0c7030e0a19cc30286f6a2ff1634375816d22f745ec38b88330df219cc33b8703063a45f64228795906e1e528bdc6eb0f26210418e867b0e0545e6059825aa2ef0b6418d5175839a16ea8b9c371181545c637587e70fd21c5c3898833108a1bd430286fea2df0b740fd516d8dda129c2aa516b873e0ffc35786b1079545a63768173063d459e4218840a2cb15cc34e833ca2c702cc0c751618ae6457e25f84c10065) (ReplayFast.packedGroup 6 0x4c763bc871aa637056c094531984820cda98bc2e1005205ea97cc64d25f14c568f5812885871c6c3bc82c2a507190c9415313a3fa1bda988c6490ded4c3e2598577078a13b237ad2390e261bd2986c3ab0a6e129435484cca4bb193492e530b821605ea984c2cd0596021a983c41510214c162bb9303896615b2980d2550ab14bfe92a8556a5fb191c90152fb8c9a1acc97cc3c50b894bd611a92f4a5ef47f490152f5869a1bdc943831ea5e703d40d852f1882a155296cc21123e54b5e10f81e2a5a7089c30152d185a20b3c04352b9897215d434f85330222481a95bc10b02754abe20a8558a55b1c6c3bc82c4a54f191c92352958a5614a425e813aa5070eac2db5273846a0c8a92ac16f146112163138484a47f0e7c1f3521d8e121c428b6c41522d9482e16f9272a40300d495b51b58de24a528cec6e9247d45a611891688143013c050517f8b564b5a8bbc01f254d457e37492ae8deb1ba437a51218de2457a421c03d236920de31d921c90630d348bf482f86ca4672416c6eb25e117562d285d490571bac96c48298de24b42411c6f3257120863779176903f169495648198dd6448240ac6c525a5204e377920090231bb4941480f8cb6482a3ffc6eb24a90c7e377831e8b6f168c2db411f806e047a2e9c5a50ba5074601c81d083a700e40e941cf8072073a1d7c03b075d0eb601d83ac876300ec1d840b9806a02e205ac035016902de01a80b6817700d405d4137809204da091c0370245033602380cc83df012c0f741f1809607c20f6c04b03d9049601b8124876700ec1d94121806e04821eac04d07a90f5e02683d687a701341e943d9809a0f62381c6eb0e051d3e41b874e8ffb20dc3fe472190861c823e9c8430fa51d5642187548e1f206438747af90321eba3b5c8190ed51d8640c87608e57206439547f9903220423e4c8190f911eee40c87ba8e1b20ac38647b99056203a3d6c82b0f591ce641587388f4b20ac3dc47898f4a1e223c1c7a50f051dc63d287708eb31e943ac47538f4a1d4a3ecc7f90fb11f463fc87d08eaf1fe43ab47518ff21d423f8c821103d0e76416839c8eff20b43bf47cf905a1f3a3d9c82d0ffd1e8e3d187b28fcb1e8c40a47cb8f461f923dfc7a30f951eae3d187be8f4f1fc440947a18fe21e823bcc7f10ef11db63f8876c8ec71fc43b1470b90621c2a3b3c8310f551c2641787088e4720bc3b3467f905219fa390c8230cfd0e763d3839c80d31c8c034471b8e4201a238cc71b00d11c4638c8068802b1c4400a470f8e1e0052386c70d00291c2e38580148f3b1e743d2884d0e0d48b632b85a524591fa62c9836b02e60c7433e86eb063e185433d86110e0e211441b87e90ab50c6e377831a86471bbc191431d8dde0c72190c6ef06411bee37486fa8e0f1bac38345598dda15622adc6ed0ab5155637685548aaf1bb42ab45b98b4616e22ddc5a30b75481e028920689ef1bc427b51f5842e47d28fcc05323f1030607780c0a47b16ac91e51f7807e47da928c05124a147b637891eca3c3085c8f051c9807e47228f1c21d23c546de01f91b683ef014c0fb41f980a607e20fdc05303f507fe02981fe87cf01541f341fd80a607f20eec04103b945be029916e8ae31bc42b8456f8de215ba19fc6f3067d15d637885748adb1bc42b645738de215ca063c03d018d030e01e80c2838316c40e043a78b5e0e9a096c03f025904a601f81288bd316b42f4413d80a204f20a0c051028104fe028813e81ab013c06a40c5807a0312064c03d019104ae01f812a8277014409d412f807e04ba2e3c5ab0b8d172e2d585ca8bcf16b42f345e58b5a17922f1c5ad0bc5076e02081da83c701040f141df8082077a0f0c04103c10f2602183c8878f010c1e343cd80860f321e5c04307950f3e02183ce866f1bcc19b43398de60ce219dc6f306750cf6379833ca30b1ba48c245c98b5617222e6c5ab0b9948de37892368047010401152798de249e240bc053102d45ae021916aa2d30d2c0b991ab22d14bc61b9859525b11c263848014a5df038c8f940a181aa027c0508634a5db15840bf52eb87ce16bc1d2869ea5d3385c77c81831ec94b9e34f811525c14b963168247048a1a7c971c4bb097a00ca970c62d0c56029c91352dfa17e438c17d8faa8bab19742ea52dd809e014c15752db8c8a073412b4c9d8b1a164c64e52d98cbe1adc38352d78b6218b40ef8280a54f00ac21392a6a5ab12c427952d38a9614ba968c6b109661a7a967d02d1e460bac82b402380de008c0ef52cd9d7e3e0c0ca8fe8a5973fc47c581951d8d4b2600f802102f91bf637486fca58f459c3fd52c58b4a197c35f92c6a4fb08d41b492c4906b49f441a52c783d61752962c66110831ba442052c3829647ca960c6a30c821bde37486f68edf20843b752bf830634d28fdcfe11e2a060c71850cb83d6432a37cc6e90df145de11a91769e273f7c71781831e254486254858f0aad210637b91fb1081446689085b522314af62c786fe8f2738d40c18fe48dfb1bf43c9480185c21a7a3c0c80110421e0295dc1cd1ae14aa69548068a5730a6c14f833ea56f01a495480baa56b00fc02184f30a6a1672959c5470a514ac64108800a55f161491f52ad8cba174a38ec82b0e3a01a23afc75f00d14a660349299039d34563ff882d107133b66b28d3719da148c0ca8d148e83)) (q (ReplayFast.packedGroup 6 0x2e525adc66116b54cce3539332a7430d348d587e8a70b0b5c353933e9a7b0b6c9c241339962328c2bd857d152e05bc21684c309fa0dc427c87ff10961d5c38a81ad035616842cf80dd026634f29cacca506e21ffc422871314f24e345d34adb8c922b6a9c7d22b25894cfe2d286bf104d274627e857b0afa4e8c9d5842d098613e44e88371153205bc5df8353271a20f43a88715031a063c2d0859f0232038469ec3f909361f7c2a049d18d8a1ac425889d102fe4e8469e8d3f0fee1a7c3ff82d515324cfc62d49d193a205bc9c78a990ffe21143899371a30a286a4e8c6f30d8a151c35884b10fee1ffc4e689d115324e9437385eb26e209043338bbf271a20cc41e87550ea206b49ca80cb26320e2c15853a587260e1c5df835320b54e8e36285470d6213f41af837f07060dec37393a3274a32ca9d1c35f09fa4e8c0bf93a10fee1ffc54c8c5b069a3f929d1c5eb06be1b1435884b10de60dd49b8816f1532280c3ff884910124b145dc85ad0cc60f942fe869f0bd20b740fb537188361fdc3ff8a9916c24e8c41d8833107a20243aa8715258a06b42d08cc10196123c3319370a75732cc1b893a58d764e929d4c353177d4e9e1b18c5aa74b32cc9cf8a82a7474e345df53a182e605bc522539f82de4e763fb8702a737091c19d53998bd617929cac69b25224e5490f8117179a06329cbc38d20054e56344869b252213cc2288634a67f0d3499f539386c60b6c9c8c17306461854940538f82ce05bc8c989eaa71b0d4c35386f8a7171c84419538985b649d233fc67f0a114e1e09a86c1249b1294926538585ae2dfa9bac63305054d0e16d831ca67f46ac18e532982ae04fa93fc7590fdd4956076845c97ef2fdc5de834518b12fde1a9834d16fd2f5603e808103612f365e68353069e2bea5e6cbbd06aa2ad2590c17902ee0ccc93f4915896213c22f3c3b909d913f62f384fd122a2c845b7c4b326512c8648a8bfd0bce303c27e8bf70b0e304499f925522860dac1b98bcd16422dbc353934326ea48a45ea87ed107a4bf29a1c16724c20e3484852558706424248acbfd0bce303c27e891512224954259857714622f54608858d10622f349a192fd106620f48b387150b42123c93d8bb90b5a1b0c2128663105215d424182df05ba05e41f08032a70701ec250536182da0c7292acbf7267e2ff45fb85e7181e15f42c39254a6a30c9c0bf534b87160ab2994c4250ad9179e5fe85e70b1a30422f3cbfd0bce1a045f08c0f09fa30449a586d50c0a195432e8bb90bc64d94994533f97fa161c9b052b984ee18d2605c15302752fb61a9933e8bcf2ff42f38c0f17c228c4608858d0de21a9427e92ff17da4d4441992b922ce49ec60553818e6e1c629b7c64f0b99179e5f08bf7181e129c35285e6a2db1a9497e91fd22d9179e5fe8587146205bc2ab87ed107a4dbc304920289fb13f42f38bfd18221a042c086af0d621b546078c0517c219049a586550cba2ee42f1859726530f445f686b926514dfe118831e89fb13f4607537b8d7214dc3819377a316167a27ec4fd26871a9c5b7483186d620c227eca310bce4ddc5f084b318221ba45fe86f10b022454488859717da1ae4212935d0b3e14d49bd88391066459c93d86ff0e062ee430686550cc20d7c1b585ad0d862c845e6869f04820b5416f882702822dbc27e835324164d0c2b9832b1f854d0e36185ad0ac24d0c19d85fb26fb0e1c373520b896648dc2bb817924154dee97e920317aa19049878c04a6f308ec19b53778bce30445fe85810b2e4bfc5f653018d4a14dc37c88350b3d179e2f38bf70b024d823afc75f0935179e2c0859917ee179c5fe8bd5181e1054608921b24f62ee41f29355180a1a8c98092fc8bcf2fdc2f38be1181e2ff492ad25526eb304491487f70fda49ec41e8bb926c630149b9c6410d46480a2f3c5e7181d4dc61f284868bcf30445fe86f50d6e179c5dc536f82de15643f6883d26a34d4437c536d848e3e7a9b5c09923651bd625386f4a6ab1b0c9aa5369907a1d440c7536787ca120a9b2c6630d0e1a041f285e30db614a295cc6c725714bfe35286b90a6e4d742cf45e78d86129c37a92ff0d7230145f685fb07ca179a9b1c5fb25f14ae621285ad09720f9495c8528a6c31ac43578be1181e4bfc602534f86ea4c628b8d1710aaa1824307934ea6af1ab441346f58d4a1bd48b88555108a4d5a9afc7a50f8d4d763fa87f30e26459c9add2030c0a1bfa9acd1670aaa4d5e30786fea5ff1aa42538641240620cc92d92fea6ab17ec2f353538fda155a9a8c35316dd4d3e37f934d908a1c4c901534b8d421a243578b6f180a19049018833107a459c3a8870506be0dac1b98bcd1642090419b833f0682059c518933f823a06322f3c5e30bce1864332923d267e07da9a4c4b309d94d1e90686f6a68b06ec0ed47d1823a0d4c26986f70fa220f29a1c6f10ac2157c8c993418ca618d299fc1b70b8d4bd637b928706391f660b692f48cff1f6433f533d896213b2067c243019e0ac2947d28f0fd14cee3b383aea67308740fb5337907a480a99ad2390aa94cce1a986f6a6631a9497e532f875a1e8c034532d8142121a995c4b3077e15dc27653298a6e1a94252850724061c4c3ea43c18c9a0f042e2532784820ad2992c09d01a94c8e085932182aa04ea98fc23b06794c06419925b2601) (q (ReplayFast.packedGroup 6 0x46f402a84c328823c6c6a98d5507e641ac0758ebd09ae077c0ed85bf049251340c4905b04c611b49db544d811650e4836941500ca018c05a87290e72048407e944d1f01135ea259027287241b46a98d5503761a7c26b906ea88350e48369441282a04baa29c21703ed514622284a0a89f50ec7c0400b823e002c05a537ba6f6419aa15d439285641b2a26c5170279512e0e183e9287a41cc8ee83f720ce0e7c9bd83cb078e512632694478d5e171aa22c07d0c05510e2ef8602a883138c837543f820a04aaa1ed4390dbe41b29bdd43926f641b2a1cd43907de41a41fc906b1f0211ac23790712877068c75e543987de41a41fc906b287211bc75e543987de41a41fc906b08d641c4a0a819d256e3f9aa18c0ff03060482a0ad43120da0fd483383f920d60fa403d9415094150de04b80c2a867028c0be5431a86241ac1fd907307e6419c1f690690a960fa42a79432a863153c36f9430a86b0bec0da81f0a8670e7c30385fb079550c61f4907323ba0fdca17d067073e50541e3542da0e650ae1fb9429a6f6419aa13c64f0c6a09942e35415888a41baa09c08b01994f4e0d18f80a72b138c095537b89be41ba380d167233e1c029b8d21726ab45f418d5301843e077a935d225240548fe2c2939ca43b010c9355179897214b28b4cf331e52093c705467b8cf60c6a5dac0db20852d2606e8eb695c70fe41f990fc95c3161c8b449c7a5c614b23e8c6a70fa1270e35b92452456207a303c3ff247d14e60da81ce892709ac0ee44378b8a0f0491f43098d46491a12ec6410c922b820f4c3710d764eca0f3c7050393462c2d041338c0e079c1a0835b026632c4a0a8cb28267079c1ad83410c0e15fc35881330aba07240f4859727d221143898b4918d62ef464a8afb0d7213f41b8825c83d3504c9b841c9998a272c4e78a9918da2efc57e93d315b602cc41d883d0f861dbc3a8871522c6064c2d0859f02d605a408b814d07f2124c29a84f3075210dc30a841322f207240e3921c83cf181c27e81e7196232cc63483710d76191c9d986a7175d079e099856109fa4984303857f0d62509c18483710d764f84423884510961e1c3eb87130eae1c5457185a10b3e0fe45da89c7138631ac5de8c9516be124c16b81350a7249d40d781ab03ca07ac0f381e9012605a45dc87190cc61b0c38585e909560f442864bb589fa4e345cf8b89162604d497e86750cee1a8c286927526aa2ed2571ca97149e4e5450d430989fa33144e589cf1532325c5b086e90d8204d41b68bbf271a0b5c3538839106620f43c387550e2a49d418181af035616842cf81e703d20c2404980dd02d20fe438c870b0b4e12ac3904607826615dca13860706820d6c5718cb1196631dc6448aeb0d4a1ae432493b316830dc427e4ae396824c0427e837127c221143898b4915c631fa980d37b09f92d069808a988c0f509c09985770ac213f45a08cb1196631dc64486e90d4a0dc435d93e1094a4ecc42386070c92209c57582d5263d2d06099856109fa4984a1385770aba157c9bd930106e24f8442488451096202438987150b3e14d4a148bcd15c62d0463f5429a4c208ec8c98651067a0dfc1c086890d221a6c16f82dd05061b9c8eb803d08a602f42f5847b0cc60e9c5dc8033258a2352980ccc51902325c5df835326014dee54b8a9914da297c50d86e90d4a0dc435d93e1094a0b5c9d988470c0e209a571d37b192a4ff457154278b2e04caa12d20d2719508e1278f14a8430574097541f84760ceaa0ec1610aa2506e03f81b0a833483437d54178d4a4ecaa07c2df06794e8e0fd82ae84bb02cc32582d7026a2124423884510961dbc3c3874f0eae49d41818193035e0794a0782eb01962d7c12e82410cce0adc1574b498df24f4c2bb93a296832d049d193d7241a1be25a0cb4125fe2d22a0ad3d3282720cc8b393e8a8231294268540f85ae0db4117830305d645e2a06c153027d502e3318634a8130e9c0195407812e05f2a02c09d02f9500e0ca8ebca67f0b5c99f5401867e0b7c0a053ff826a3e023e9c5370fa649329fec35527f54dc654b937113d54fee3529310a4ff14dc2cf46438c8649fa9fbd26927ed4fe65d78ca9039a2baa9fbc7e10a814fd632386faa7e7042c09e47d38b3e1f4c3f953f18cf2183c2aa53ef83860ea42e653ed8d7613f29edc7ef0fda4a3442593daa7d701ec09553e9a7c213f29f3c6630d8e0f942f153e5823a2a629f1c1cd0d5616e29f0c3710ffd4f7e30a8322a7bb0dcc38153db86d61c1438186110cf60c8a9ebc37327ad4f661a38820a7af198438253d58daa178a9e9cadb0df54f461ad9378a79f1a9437c53cd8c160c829e5c34d068e286a9e4c60b0ded4f1e11b82b0a78b08dc31a53c382e60c8256dc64715b54f06320864915e14efe0b793bd894e155a93fc3ab0b752746195869e8267274466289d109fa328c54b816f026632541b88135103249fc0d553bb83d649d29dbd2490c694e5635392fc93a327449ca84fca767480c906870293a313f49d983710d764e740b78a1b0d4e27449db53b9a5ca0cf29dbc3710d764e748b8816f095229b29dad39d02de297a9aac1eb07a24d545dc53678cc64d9a9d9cbbf153205bc9c6883324b6155c25489d1192d4ec63579354a75f184c2aa53ad812a00ca9d5c6c30bd14e9632e933f108e469a9d1c6a70d4a) (ReplayFast.packedGroup 6 0x135e20384d6a9c721143ca831ca9c316ac2d6807100de180aa6fd4d10dcd5136078944ca9bb4c7415f54dba3de0ab2a6cc0550919535e11081dea9ab1aac2da82ee9bdb352c6a282eb19f937966f28ded0a0634baa69c105012e489aa68c5ab0b5a533e04180810c05533603e80f301da45fa38fc71f0a794d7e1fc859b07a64d7c24c54cb8c32188415854c9837e0b82a63d1ef2976531632785c4a987040c09454c1873e0f2a293c4250911147e28f85270d3d52fe10d81faa97b040c0a8813ca97706dc0ed54b981de46ca587c6a70d462c3aa5bc1df23de088c2f254b585ba091419b54b382b204a2a58c5e92672178aa54c5cd044617127fbd4a9246d3ca67fb8e4703063ca2a54c577295152be32683bb0b9952b63288284a95705e49cd54a9803a1a74344920b077213d4a53c15d236d4f5636193d50d3d42ce73590b3049e43d2a52c6cd0db21a7a92ac0f524a9528e076845ea9433b247c681a120e1280e07393248a0f141c50152338d3a48caa4fc633048a091c890549d826a3f6aa4dc6bb242d5266279845309e1525e35c84a922e152569a386fea927068475d548782a604f2a42c69d0aba15a48b0833e8e430b5c3608720a81304d47c653ef82aa04fa9bbc83b0fe219b29b6c07b0275141e2838a06a46715d42159232a5f312e429452bd87ca1b1c29451d58d724af28c5c56922c927fe327828293e7123c2f5866c8a0f27fc4f9858d0cb21bfc42287130a0e28128c4c5ad23a9461e946884d242d2d163599186967b037c15f80b525461dd2598d2170c220c6a596c6c70bc52cae11181e2965317ec37349fd93fe27f45034b118f861dbc21993ef04ad27f64fe8a04960f196431e84910cd92c16118831a93fb2c14422871313f92c16339858d24ca280a4fec507140527e613f828505a2030a4fbc69d28d24db419e49f58446180a4f8c371231122ee31d86fa906f1d5c0d547178a0e4e3458645078a0e4bf43538491160216340e493e08a1319642c288370dfd141e284863b1016141c594871713f1174e326845908c2171407886010bfe021a283c5090a0e18ec35885d3117627c438b9203165a1a8c9878b3093e31ac44fa89fd25820d1c4f848bb964e27dc38bc34d0df5174e284863b0cb2161438b92030d4e2c0c0b889f08a13141c31d86590a121ac437d8341240619cc35186a7161e2c1445d88b926c60f1498792f90c9a180458885cd161617ac2c287170dfe059c424841b28d220243f881db0ba619b411d920f07a2123c19e93ab0d3a0b7c05e9408940317b42db49fd94024c3c4fe49f38d7627ca4fdc68f0dcd142631d8b068a0f18ec40586590a6a52142838b3d0d7216249bb4507a90e521429a863b0cb2141c4fd8b45240a1bec33a86730d4614241a6918a8a131ac429a8b2b166216249b192f90dfe2ccc2f58849108e20243eb85d50a120bfc58c518b86d627d25a2cb2706ca2c6a584c6a7068e1bda4fdc63b25fa1bec33989fb0cb22d12283d4850a6a523c283865916122c1435c8589168b522c8c586fe8a0f521c1af948f290a14d431d8659168a161438b86fb2406059c1a086750ce61a8ca34833b06721bfc31982470d3a0b7c42388bb161222e458780330fae141c1e283d1074d2d16a4794850a6a18ec32c92030ce6524c5a29377a6ee1bfaa49c5771615524691086fea91f18ec3539202a91b1c542cf548b89221672a43d4850c76196490186730d4e485c42587150a6a521c58449fb8b122cac1a689faa9130d345814b458b0216242c28b6f1689521e2c4859e960f202c58354858c76202c2a38b07a4061a9c583480b8d4a480a3c4cbb919550c1640587890609520e25080eb09195206086810f0db71b6c367869e827300b40138139138d51fe17581cea8fb47541f3547b827a51e6087810d0d3d51de04a80e52366030c06a94758836199c9e254738cca0ab2a38c4e328c951bea2f8710a8db1324a35c0fd02454eae30c862708b9118e9d5860288b7118c30f845aa8d30b74122833ca8cf1e4439e543d87d60e6c090943d075951960ac812a8ec71d8c3d854638ba207baa30c64f0b8d474e1e583c70c9a474aa2fc72303da0a2406a545d806a0384388545b82be039c90e5459881e1282245c4c907360eb2242c48509153f5602680491fa90b0638d877905811cbe1d687a30e5d515e07b84a0a89b11342505305883e4c12a25c6190c4e117a9e2c651278950f63d1873ea873042c903542f89c65082935c63b24d550ae1f8871ca84f187c319827ea82b10fc2278634a7a7083401c8049028e49a29bdc14d01fa140c09b430d80be018418651dd8aa21ac4361869e89af03c422484a088cb135c71b943d07d2354c6aa907323ba0fec1fb906b20ce03c4224839f07920f1c359846d08ca509c06444d787d2135ca1e907323ba0fec1fb942f20d513662e183ca89af512c8138041282a0fa426b80212856088c04384d91d7a03ac83583f326f51366a1c906d09b20fa49e9944ca8ab044434f544d844600b401783e7285b17ec0ef542ba85641ca26bd43920da135ca16542981fa04829e9d43920da144428b93d320e1135ea1c906d09ae138483744d7a87241b426b84d9a0d20faca1444d7a87241b4367944b204e088ca1c906d1aa6355426b906709b2170ca20c69f276f06ec0ef44d7a896409c11194150082)))) (q (q (ReplayFast.packedGroup 6 0x556c07691b301861134ad6816102be092421690ef21d643c48718ae305d651b439d87610f5e073c00983acab0700840858ffd030640fc72a81532ab5542603f83e9080a103c208840b21da43bc87890eb029a122ca848faa89171044878840b21d61014876839b081e43bc1f4850309161ed4ac45509806e50b40138d911b2a042c7fe81831caa51dc0618ed7085a5772a1ecf33006e50b401380211b223654a848fab02163ff4ac1903f02a6576cae5943d03063954879955b01da51dc061844d2b5a101476b842d21de43ac87695dd81ba4cbaae5c02f1b22365426184d921d61324aec543d9e6654247d595db2ba640fc0a99583285a03ec01380210032572ca9890eb01ae021c8de840f21da43bca1e80e1085a5662aedcd911b2a0534aecd48121e1574e01695d2ab03560472a55d3809a012c87695bd217d560ea848fab021a043c0178d911b2a0fa4ae990ed2b9643ac1fa90f102ae477628b91dd07cd5426a8490ed2b9643acac183f521e20fcc87784052ba340fcae4c16101ea55d2ac1d50921da572c87584051e6605140248037285a008401695832b9201ec06b871d0e5240fcaad80f501ce39548778ed72ac209240ed55c9803257448de5583aa1243b4ae590eb080a3ccc01690f12b9216cc0ed95d90b7e16cc2648405028a012401b942d004e00bc6c88d952bb60ecc3b387dd0e32560c13280c328fa13e42a055839caa038406c9582abb7009c21680c31caa10c4a2c90eeabb313240a28049006e50b401080d700d21e8c1d9903f00f6556c07a8e55086243baae4c02d03bd1b46368869eaa133ccc01695d32a1243c4ae495d58a0600b41cd84c903be16cc1d895d50f51575e28187352bab1ed41e95509aba6542401681df026200b42fd81fb0dca4b7aae9c3eb2b9643aaa84cf33028a012401b942d2a1243c420886e521c647cc010801901ae021cae8c161207d573e22690f2ab9b1d0409b55cb805a571aa84c02d2a12572687595c78b86077aa84d5090b66077a245c145009250b4013840f081643bc875945d09163952a16d59d21c6081c85f8201005a50b40fd550989920e6c9bd9509076150b6ace90e3041a426410a90f7005a0804a1655c582c2556a2eed0bf0bba07eaae1c37d28ee4f1aae0c45321e556fe01391b2ab7b177c0fd55bb83ee42faadcc5610af556de1cd83d2ab6b060cac655b388160f2aad8c40507cd56be0ed94c503bd56b60c18e552b5703b4ad4c45301855696ad28e54ab4f008400c84072535569621695a381da030aad0c7b507ae13e409f559f81da46caacec393207d566e21684312b33030c72a559783f642faacac4c309920f1c8755593873e0ffc1e3559188121542ac7c0e1086202daac6c08d016d562e1c990e2ab130fb41e955878452021aac2c4b30ae5560e877846f1dad5606a3b8ed6aaff025407280c2aafb088c8de557b896615baabcc097108555de0829394a8570134a15557580320084043557383760b82ab8c017003e021aab6d56d0255519e8f5812a80174a8c0054125a8ce04921d0c3a10791201641288050bad55be094956da3d247aaab5c6c50d860f9a997c04d07364cbaab4c6072acf198c2f240998132026c31a555f8a2a557aab2c5c30791136620584d8a977085ca5d5531806e54c2ab1c037029a0fe4a985561811610c405c555f82ae4fcaaaec0e52365556e01e80ed010d556623484750c69555e20684a0aaab0fac1cd83d3075a554e3b387b688ef11dc23f8634aaa30a6c150863489170fa403f87a9091610b4061554f81fe0bac08f554d849e02e2aa5c03107c207e2a9ac2072a6955260ab851502790c2e3c8830aaa8f01fc03e83cb0062077aaa2c121238a14f2aa1c51d021e04f29cac15d2729468e03f91a2aa8300a406a553f840606d40e9553d8962151c3ddc6b109e500063dd926900020f4a8d2c0f7234954ee01d83f524d154e62758a5caa5318b42d585b11a0e030c03e80ef2a511ff62dc87fd1009369e04e92269a0f18b4a9c4d039a0e35b46d382ed1a0554e61429301050554de3358d5a94b71a6434283a9099213cc52d40bb8862038405d553585ea0c2aa8fd51f1bbe0fcc6f5553385da14e2a98d2690e760482a97c0e52a5b025406a552b808200f4142552983be09faa93c08d01694c062d585b1260133d607180db19e9549607691f782b206c20a8c15123ed35c617d8b669a0f35c468382e719fd35c617482eb1ae1548e22680c2aa4300ec01c8d74aa3f0fec1fb8dd8a53306d494c400b8e6e002aa8ec4e908a60f32a8dc01f00d6030aa8cc6230c56120aa77c66b29dd53c620194f0aa2f35746b1859b1ab533ee1478cfaaa2b37a43358d9ea99b01cca66551382b204ba9afc4ff26bd5446082812ca9870544a61550f8b5616c4a6b4dad9b5a36a42188cdaaa1b009c061550b8b6a355aa84c7af0e89541e02680491a4954160619503804e04a2a80c68d0d3214bc235852ca9ff16b42d881faa9fb16ac2d894fb8446077aa7ccd5709923572a7bc4a90aad53d62d585af09be0f2aa79c7a70e3553c62d685af0a220f9aa77c28f0581215642a8859010d21464288853010d53b622294eb880e0f22a74c2fb1a25534e01f94d29a2335f468882eb1b6529760ad812e94b716ac2d68a5f14ba17b452d54e78b5616b450d8a190bda285aa72cded141d) (ReplayFast.packedGroup 6 0x1502220c1751f56012400790f7021e43c41fe811b1e6650b407d8027005e110429c937b0e861d0439b812121e656a472a945d21de101c22295948a733ccc00790f70236043c8788fab009205d422083fd006e50b401685390bb639542e78ed70dca43bc06e85dc8e1f1eac03446e5804e0c322e7cfab0b9e3ccc00790f70236043c8788fab009205d42208027005a36446ca91f903ee0aa487482f721c6570c8d945db805a003c87b85391f56043c878811b1e66176c0fb86e501c203648778ed72b4e0aa40af90e905ee438a372c04907fa00dca1685dd8e221ed41ec45db9f56173e85f92df05fe0e3a29cc5cf0ba2565a220c3fd006e50b407d802f00fe035c07680e7285654c472a8ed70e520956aca808b085a02da0bacfab0092003c87b810f21e20ff408d8f33006e50b4016825521da140c81f844121d605d406b80ed01ce50ac3888e551dae1ccc3da941307b20a242e895ba8883043c8788503001e43dc1fe811b1e6613241cd95d5213216d41d887670fba15020bac17521de101ca2890f2861b11240614175804e06c40ba8e55054756a48794175801e43dc08790f102be438c041804907fa046c7998037285a03ec016802f1b223654070945d24d243cc3a087e1026e15040ba82f72b2a47e40fb90e908821144151863484ab3eac013830d00fe10041ff90ef21d6566c12a810f21e23ccc2648049001e43dc1fe811b006e50b4016851b8e321d9c1d985b30b6a077c84c42559b2236540708254861b3eac024800f21ee043c87883fd02363ccc01b942d004e008400c802d0a3613e481f85db21ea271c36381fb0a721d1c3a287490f2249a43e580d7010e057c0ba90e3061a04742a045db9f563ccc6c88d9521e6176c7fe8183032a56022edcfab02224bb49a7838321d206845018ed68a373eac28d853921ea11f476b81951ffa43cc2e0c5610b3114e608790f1023603ec01080190a0206640d181a5026e40fc7fe8ed721d2039c99282a902ea021a28dc049001e43dc08790f107fa046c7998037285a009c3a2874924d21f2c06b84ab21ea140428d90ef08de3b5c06c8e552b9e030a28dc3fd0b36150a255c46b08fa43bc06e8ed6821f043c81f448b81e2548a219c6d70d9651e2087c021003205840878fab0866021c0738ed703420e0c874443382c2506a12ac0dd2b01043e0b0802f1b223654087810d04aa43b420191dc84ab042c7fe800f21ee095487783fb02c2046c7998037285a03ec0108019005e013421990eb0812560caad80871caa035c046942b2a621ca426180b7085a0f1a219c04d02163ff41fd8037285a0e7472a84138306023407092a92b1d0e760b0828781da06c212ac40d2b91046e799814b2b3a438a007cf330042003c08d814d207e14e4878417582a6057c96f411b801e046ca1e90991e6600bc0ba84c304aa43c426490eb21e6102c22983c684ab50b407d828682eb046ca1e90991e6650b407d81210e7a1e440ba90f10dca438c125c2eb062105d612590eb001e574c08d8f33285a03ec0ba956309ae43ba0bad43d02361b5429a8175001d092e799943d023603ec09086d50a6a1cec00795d3285a54ec0bac6e101ae3ccc84c80270042006401690e305d6283c0618f9f2931003e36a8f331b2236540078145029a57647d5400f9caa122c08d8f3301f6008400c8121001e035c03180e101b240fc8778ed7081e572404390f102a617047d5873f0f96140c2a0400f9caa122c08d80fb1e66048439d872b0e6a1d2c3a095d3287a426401b942d004e008400c802d005e363c6c88d952a620fa4007842d0bba558c1fa83ef21de43ac87683c707923e7c2de851b28f21a7c7d581111ffa56f404690bf016a06d412a824b0e1e104c2198b110f821e641ce84ab095a04dc94581748a3736446ca86910bb60f9c28f851b08de3eac87a81a31dad1776799811b1caa122c007842d2ba603eca16953107d200bc87885dd21d60f1c26f90f28bbb0fa41f995d121dd003eae980fb02421cec3958d911b2a02dc007808d01163ff476b810b022604447d5946d01f650b409095632b9643bc2e0c46f21d9122eae9811b287a42647998037285a03ec010802f0986122c878814d099243ac879840b078e10b422290ef01c20fe493487190e764a8c08f80b705d6022c8718ed728b640fa245c11b287a42647998d911b2a122ca408faa891750b407d8145050f1b9487182eb023e1cf43c88310823750f484c8f331b223654143811b023a40fc5718e5503063ff4879810b022604447d5946d091601242618037285a00b40178d911b2a1324aca90eb088a0f2c87785b30b8203841fc869f0e321d74a9f85dc95c7009c01080ed018614e487884c92b8243aa29cc4112b890a1e81f8f332a12560c7d5943d213236446ca8ae31ffa044c08882872aea14e4a36c6db21e114e607a90ef01ae05140248037285a03ec1fc92690e76048c175958a850f3ccca1e95092b063eaca368e5521e605140249099006e50b407d802d00f605840af90f121c60bac091873b0ec20a1c0e78539002642fcae595bd21d9572e1f795d6850f50b405792692a760fe4875945121dd09f613e8621050d51b60a29099285a03ec0138021005a556c07691b302be210c12490e3046e0bac091873b0ec214e4add4ae3ab063eac0a2942d004e00840c18e5521e6)) (q (ReplayFast.packedGroup 6 0x48cc19e44438886115431a55dd8fe219c2aedc6c50a5957664fc80970509575e07780c8abab196c33755d38bf6574636185e4a45f00ac91755cf9fc2061c71845c78d5e17ec9d885c70b960ffc1cf864d078d0e3e1fd838eab971f942fb55c982ba04aa1f1c05507c600caae3c0f10b9d570e2f68cc2ab83199c156532d8c5218b4319932cab7b029404b845ea4c7498c3198570a7cb4f945df55bb8d3a0cac2b955ada3ce569e9038532ab4b0b74a9f833e83f348f40fc559da93e48cc19f559b8b9a52a40ed5335a3aa12a42c793351089566604b80c68b734ac43f885b9049a19baacbc5eb0cdd565604f833cab1b190435185b8ab1710ac0195583897e10a42b65581883e487aab2c6f7250e4a2aab1c59302de48a2ab0c23b04fd5576a9f9468aa9f08bc96d554d8dee48349f05545a30a48349eb553f805200b40be553b805208e44fc47fd8c7217b43fe9528aa670d4411782b9230a4b6c3b8883ea68f4d1c90b53d996124a1c9ec55298bda4b12a91c2d9068a4d82582c2d906862c1252dc53514b5174e35785d2a7731bcc9dc4b218de62c829a6c63b269950b631d942c8617083418553d58b5a4f52000c04d00014e9637593a4a5cb1bcc97252eb80aa4baa8c3c6bb230d46961fe91a48eb316543ac55098c3654a24f8c59513e104e603a8138a31715748c544378c9a10da8bfc61b22fd50f616d943ca9371964a4d4a0180a22802a7ac14b2a9d1e662268798a9e7037caa654cd81ba55822eec4290bb953061019532a8ff0834a3f41338b0204caa40c58d27c1146e11195c68843108428d546d88165592a31c21d2b79517630d94cc9a0f186c683541381b2504a249c21f09252ed606e8bb49693038c5a44adb8c762b6a9b1c6af26c54f0631d93c0a61f1acc98745d58d6e175240fc6b7103d516e04a955ca8ab0564a1f545387fe5302a28c40929e947d60db91f4a3c301048f0518786ca461c904543d84620d9418d534da69a526aa16d347293550a60a69544a8374a349bdc83f0df14d0e0b88558a65f465c383453f8c0a182c9b84163844a058a29dd469067a09040fb40658a76019429f529b81e203223b1c6b30b950ece1fb85b5018646cc216824907661d8c94d52df8cce4c92954c04902921c7294dc2090b6a06d40e851dd8c3e12228e2c667090d469610a814f0e3943de07785cea1e303a499250ef81e21134a1b50ed8c3218a413f50eb8d8a14ca871c227234942fe05280a30c69365607b822705a5364e07a84a0861b03c41864b45836e514a588d12115c705dc0194a0182a64a6a402c0e901411f2e9118670856746dc27742ab856618a415546178b4a195c30b47c1909a1c123d7c8450f2a4d0a3acc9f10eb221348d347998de2113c04b9279013112ae25584588dcb1654372474b898215b23a3c34b147d1d16913916b073e1a7c16e80328e8720ec95885ba8e6716bc2d583ca8e5718e450046e5a7c227c43ab884a8bbb00ac01784bf02f615ca2edc0ed0b9f025c8d94541871a52d229cc63b1611146e05e84cb847a029a262c235105d12ae32891b308b511061c986e6875b0514a14438fa9e617da179c11328a9071e04581c684ab19345a241c781b202da0bac2650c69048600981d0800740fc5ea800282375054061410f80760fcc9344003800640fa007c403010d000e0018159001e55d40828ffd02063eac07381951dad003e03f91f7000500260ac92f2800750b407d8027004200647998037001e43dc08d810f21e20ff40ba810b1ffa095481f8153000643bc07a95a7010e43ac20084c921da01349979531085a060cacc400382ea40fc0a9810f21e23ccc00184c921d60024026804721da3b5c1ff80e72ae900260138f3302ea042c7fe903f021e43c400184c921d643ccad68255001e43dc1fe811b006e50b401787192546002403f80ed2b2a3954216958c80133ccc07d802702ea042c7fe903f021e43c400184c921d643ccad6811b001e43dc1fe942d04aa00dc934873b023e1c6495187110e46130c0a98021003200b401780872b520ffc72a90ed011a02dc05a842d04920f340ed909905d6071c871838f03363b5c06a828928c642fc9d881fa800740fc12a817502163ff400790f7021e43c41fe811b1e6600dca168027005a36446ca80032b06060c03f8e5521e6568ca3b95a9085a3b5c87580470a35000e0ba903f02a6095400790f7021e43c41fe811b1e6650b407d802700420064a988121009a011c00180090e7643b476b872b0f5e039c04383ff21d6563cad283ac84ab035c0ba80210032095404180d7036240fa12ac08702a640fa0bac00f21ee043c87883fd02363ccca1680fb1f5601240ba825521d61324a9882f30a02140c87a84ab21d90bce1fe853884ab05d47d5800f21ee043c87883fd02363ccc1798255207d0bf693487e10a850bce0248037285a03ec01785010a0643d487683ff095611ac38e953121de1f1c29b9595054710b424c4255804e095472a80ed0545095622090ed07fe05d47d58049001e43dc08790f107fa046c7998037285a03ec01782f321c6057caba80d701ce1c64a988ed725460952179d0ed07fe0ff401b942d01f600bc6c98d8f0a72130c26584c52b2a0f2c2d982f321de111487942f380920384a2e871b0e821e9c09b85f70bf20bcc17d82fd0cae201229cc121238a) (q (ReplayFast.packedGroup 6 0x5c161b48704ae0703bca1b467b8e0a1c0c308867aae031aec38344cd894a133288cd1192159133629b84ccadff1d843c755a78d0e1a04ad38528adfb0dc4b3c56fb8bda207ab7cc36b23bd5bde32c8704adeb20d460e467f894a14dc37782db026a1b0433f56ed87c252c29e4c7950e264f2418f53bf8d76482299bc4250ae9315e31d880a98ab107c2ba4c4388ba15fa61dc04d009659a2000c0010f1d30ce1b99678984f0f7c2994b7d81ce0352599d221242d290e62a8b7d184e310c62b858d2dda20f438a85a116fa309c6218c570b1a5bb441e87150b3e14d4419916727ae2ccc3aa925b25fe30cc362848f0cce290c9448c3b0972165c8b985270a5a059c065813103514a262c393bea4ff027498552298cb24a22629c4831897100c1f34c1d8b1649fa5becc4318a6312c60e849116fa20f438a85a10b1a315a5becc5518a618ec521933316f9312e6218c5518a648a461d8577260a4cdc2c0884510961c4c38a93730b3e312c29a930eade702740bd56eb8d8a1b9a99bd2291876310c8c18c332de2315a97bc4710c6948fe32386790ce64bdc9785229948605bc621858718aa1fdc62b92290fda20f4b75867324ca314a302c7f7245248fc38287ed0ce6181499b5587881e561ab78c5892ddf1ae493251718d7245c2b75d6eb24055bb640596eb8c76314a37ac5850de95ba616b86ad10495b9e25885470a594a661019298adcb09bc87b56e384d252eab70c13f02761b14a3c41638812010c02780e902c55b7e0ac91b6adbb0b7c19f5381829a03fc9c056db804e01ec094569ba30a0d440e6969b107149c61209270adb35634b6bcd1526e5599e07e9530ac5b1a94b33560587ee58b28e3c6f1238d569632696049fef0914ad24025804a3fdaa4bc585292d04e603681388c871aa432156698d6e59a2941c6a925054f8e32293e2adab06eca6b546f809651ba3a2c0550e895b4e313856caacb1924ab256d1869a5b3a3fac7f50b395b3e16d836326c15b3632b866cad970d8458b56c9846a0c6ab63cc710b0a31dab62ccb10b0a328ab61c39f07914f7e3ca923927bd531635994c4ad831ce41d656bf892218f433856bd8cb219b2b5dc6f10b5a19948e352778de249dab5cc58527655ade1b29678a7bf4f7c2ad56b58b1a167ab59c40909e94cbe330932e95cb04d457256b1875213d255ad6b1156a0d144f556b186860d2450d56af8cce4f1ab54d28d109a1e6c3f684a90b1e1c1c307855aa7034e0409151878462461a904c2db06ca14fc37b92092d51461e32c9186ad5b0d1458a426d8d8e19942f2425f84be09b431a44c58cc21312b55c63105610eee3269231077600ca4ffc23b13fd0eee1dd8458ad5314fc9a35209906618448cf9208ad4f15ac5904b2d8cca2cb2b52c71326e55a8e29f93470c221bf2b50c2db06455a7e08681408dfb1bf418d556586965592a16c65928595a7611c851aad371dfc1775661a7fa05bcb30569986da5862b4bc22523c95a5603d82d2ad272f541cb56918b26155a9c5c5a327164dcab47c3df074d5a3616f817706715a2e0af81b0ad130d24a1e56878462461ab42c02d02f55a0e25c85972cee45ca9d7c8391066209c92d93aead0351e40a0567f897215d48f6841f0afd59f61a696671066467c9b0567b86a24d1ab3cc6592699598e118834b2cc64a1c18d56778d8e0f9495e9197a87214ca40cc819232e4752b3ac0972b451e060e693e30f020bc2b39c24f1e6559c61b58b04a6e30da4330823526e159be85f817aa9c705b41b594e3242d595e1a5965727f559b63148282968f16545a3566b87760e9aac5d5832b1615b2b34c65d0bad599e1a686f8accb09f432781deacc70d2c9fd541b868e506ab30d1fd2779597e1b393d8acbb0864169565ba3de0abab2cc0c72b32026c2b9556584625592b2bd287102559562bf9182aca7059c8b9565187ca1b1c33194b0ac9f19849a353db82e6164c9ed8556990b1654642560b83d6175a93cd2792c1615cab26ca8526e629fa3cbc797108e2cc2a0dd41b1041592e2c986f4ac9305e40bb9226ac1342fcb045647865a18d2b05c4bf0982582c31a5645883611721e7c407079d38960c48e24ac87010c02085ccac83039c050563f80d600ca3c1c783107d58f612790b0ac7718ac34f563987fa0bf2b1bc4a5273158d62128570ac6705cc0b68a7ca28b19ac8a256318d8a45e2b17c5eb060e1b9ab16c5b5075d58ae357959a93f71a1c4fd562983063902b13c6670911589657a85ed15f1588e1f096218d86178ab0fc6890d221b9ab0ec1951ded586e0e181c0ac3307ac407561783ca175ab0ac64d0b89584ea3a8506ac2319342e453998b4a4e62b07c07b2a1958368f5812c900300bc0188800ac17090c11f8032ac130bcc0bd560789721a7ab02c0310776566a93bc66724ed580e3a9818c9eb710c47ad56018cce120a9ccc6bd104d0a663b987f1053219bc0f29398abff05fc7f255fda12a3b2c0d18f8eabf7187c3198284abf3010401e827cabef05b40b98a7aabeb00ac017817aabe70e8c20583c6abe3106c22f464b8166192c12c55ef9e6a3ffc0c18e569f073afc0d18f82abdb3e240d18ec4abd73aec7bf81a320c557a60c49060abcf3b1c7c581a32121579682b8f7d03463ae2af1cef91e46068c73f55e19c8637cc0d18e16abbf5604a1b4455a93e) (ReplayFast.packedGroup 6 0x34cc2e88d24937f53a46a347438b5a16c414481ff0e8607ac6c283831a8d1d0eb6485ad0b620a240ff862d0d3616ac30d85af138232dc4df8a431986375467d8d7306f60cf454a937310721dfc57c827f0506070c04b874300662eec08582d706a6535468f82fb1b052be62d68af906aa3644bd08cc09ae716b42d58cb70d3616c49e88bbb15f207846b94dd58c5a1a6c1c0838b066d33ee2d68cc32d92290c2d58cb70b620a240ff8b5d0d3633ec6ea93d129fa2eec6b98af89bab16b42d58cb70c5a186c1bd96d926e6070c41d827f25622be49f18bba99f70a24316869b1b66362c6ea8da305f60dec67d8d33067a4c94085809d2c7d5b26b6483170b5a16c414481ff03d65e4ab64c2db0b5a16ac65b8cc32f4a5c94b6457a58b5a0d3454a579386ee36125aed79906fe5eacbd28b5d06c25e4c6c257a5af4a1a6c1c3862d06fe0cdc2d585ad18a2290cbd3c5ed18b55e4ebd5869b070e18b41bf83370c460e44bcc82ad0b5a2d74bd48db716ba5eac0f585ad0c460e44316979906fe0ab434d8387066e5e9cbd28cc12f260d1cbb957abaf4a16ac2d68c09181a17b460857a986c25e9a5aed7a50c460e44316979906fe0ab45ae57a7948607ac59c57a587261b846b357a3af1627babd0c2b92c492d762d585ad16ba2d842f68b58af3f530c699579daf3a3562a76c5ab0b5e53b2bcecd470ba2359a3a1c6410d461d0c9b9579b87ee0ff46ed57998b5a16c4a5f57978b5a16bc2cb83e6af2b375c2da8d76923f338467384c91999237648f89c103d62372bc9c5ab0b5a570aa7cd4f919f95e46a858d66af1f1cc4066576faede3672bb2ccbb2eca2efab65d6cb17055e366098b73068e2f42955d78b25562bfabc5d78b18ba0d54524578b86960d2454d5571aae246caa8ac5ab0b625452bc4cd49049a353abc3d49907915e166698d49049e3512b1fc5b10b5e01ccb1f5783851e06babc0cd451a960b9c6a752bfa57e33f2bbfc20d042235aabbec3a909e5112622483c8aef716b42d7851707cd5de66b485b51b0d5d9e2729766aeef0d4495d5775a30a2c2456c550baa163512ae1d5c319795dce2d585ad176e17b45dd577185b20d1c177576f9a0213246cb576d843a205abb5c5ab0b5a511603f9444aed31a8c93556258b5616b4b12576788121ccaa8ac21f03b937c6a8a8df0aa6f359ca9b8d48aecb073457e57638c561a642d5861b0b5e1a14203840908be13c41e652ef84224bba6d3c10b1b4d33ee67d8d8aa1630ba417590b0a7cb4f94640576197822a6c08e8c82aebf14b4297858107a248ae93d922b2cd140ae8159047049e39028eec61923b95d76441834f11f15d6e1a8835510a95d662c38558aea705fc0bd84b30052562ab98c4a1090943ae25c90eaa5e301ac03884a08feb1fd491c871325e219d497e56778bda290ab0dc3532e8155f61a9938d0f071e0c178553b808255f24cac99526f733142c68cb0a677193c0eb953a932b5d4c4ca97589957014402a853298d34cec38c4995a6f616042c68995132e45cc0bb81791506489c5d7835318d24c1463b812d023a1b14655878909fa0dc4b0d960706620cac7a0561b89fa0b5c1a986a7132e265434495a70d5e0f441ef8ca9006619041229333107620e4404877f2cd20bc40f2961a995745cc25c967698d345cc5418baf06a612e463486472e6259dc6555731975e1a9c27e865d0d6e5cc2bacd75326f616542c68c88a6f74decbac8c96a6f72a649d4917302ee2a640bc858102ce5d6c64086a526f55d6e5df930518da2a644e69733107a1d440c6811709721bc436285472a7a1d1497c55ad8d2256b2bacc58b19654dee5df811d031a1d4c9bd575787561f42ba9d75318b55d561648280aea716346225751aba6193c2fd8b45288d55462cd906a8ab755440504417882e156a0f8c2fb03e1003e02a800eae9f106c1dc968ea6ff447473981891ea1175e1a4937e860b0c142eb574d8cc221029e6d3cd26655d2e1b5816d2d514f26422867727915aa61a6917aa7130d8c9c4539b81aa4c949cd53df8b1e12a4b5493df064621143088706ae9310041f3562d8d7216543835287a50e58b2b1dc6f12c7615d2ba3c6b70e0d4d5e2539356a477168c320923b25815d1641986fa887303c4a2c44358872182421a5355ae3220ca321d3311a2a190a90bd28d107e1bea420c841242e19dc9aa5217a42e19cc420574386ca526aba0c63b0ded2cc635d8b30ae7f1dbc41d86faae7b088c0ee573b85ba091419f5369a6d24612b9cc75110795cde1de84f49ae707346b951718952163c8b8559b877a566ab9ac6ad023a0bc2a07c12d2a22503ab99c6472665432e1b690caae630dc49a3572f812e00ca184c6410611581e3789606ae5b1bdc94383208fa704d43e9572b9d8a06847c45729a3b207f2b93c20b057e1ddc0c0871d000e073a9e1c173278619f42ab56a5ad4a2072409c34b10265c9694392c0ae470ccca4f571b83865b62b6bc6412dae16da941d71b25051f661b387d8ae43168441a937297b32cec1b68bd8ae3f0dc458d571d86e60dac59b571b9a2a4cc2b8cd16724955c5e12d80df04ad5636106958ca6b3496c9ac5715882a4cd2b89c3df09055c46082817aae1f0d541a58a38ae1b19945af467b86d619ea9ebc58d27ad5c2e9068704ae13190440554118a6e5042b83c34b2411))))) (q (q (q (ReplayFast.packedGroup 6 0x34241608ddc8ed7138c52e41ed828e0bec0f6830f0ed61e3a3c5d4d12ed61b7c3708ddb1b52053c42b8dd907f22edc6ec81cf0422038c5ac8cf316ba1e2c026847d1bad2d76a7e952096b3376407182110c4618ac06580470f165484a9d84868f17001468491f319821e2c6c34857829e5344a7081cf000a342401f85ab0b5a103c23590e31b0a180c6eb8d9708e60874111804d07de33cc6c3952101b647cc3c5c2fb2986348a3a0c1590bdf49540d8442f889a4a6a0e7c0051a12073c0048d5687d311342be42c189c615ea148c04f1ae50a2e2d685af2e91073e0028d090c4618ac6ab81590362039c244401181ce06c2005c103007e014491386230c56025424440059aae001467080ed051630446cb8d111b52052c08b86230d3218b434283831ba22f540d894ff02a605846c382ad1a46376c279828d05ea54d407e8b1d163e1e2c29b95cc800b002c0028d57031217ba005cd111b5208441068d97260235d2002c00b1bb234446d4814b000a348c07e81cf19c20a2c08f873b00221d845ac428b9a2236a42d585b105d60ba46ba8dbd04ea07820e7c0051a4603f4024800b1bb234446d4814b006e33242d585b101c2004408f82eb05d235d498091ef29fa07846cb8d871bbe547c12482fb0cd6480460282c1181e10bc148828b2475004607e80491bb234446d4814b006e16b42d787350e761d0493483e92a3e0fb46eb83e709f204dc17d8cc11b0d00160058dd91a2236a40a5803700a22d7442b873b1afa001467980470e321d746618d7505d653d408f8d4101f600440e78d3319c2093c5db4d338b6216bc01e972e9987002c6ec8d7d16ba00146798d112602365c0238da9029600dc2d585b123de53f40f08d871bbe0924a774005801637646be88570e762d740288d111b52052c01b85ab0b6234cc6cb80051aea01046d38d4101fe047c17491ef29fa07846de8d871bbe092413a8cc319c24a8c6b4400590ae1cec6998d97001637646be8b5d00a234446d4814b006e0baca7a811f1a8200140088da70e3200f43ae8ce1049e073a699c0511a2236a40a593011aea0baca7a811f1a8203ec6998da69afb038c5dbcc111b2d215e0058dd90ec2215c5acc0e301ba2d646cb8cf31b0e205e10c829d102d215e01b800b1bb22d746888da9029649a40258d871a2236a42d591ef1aea0bac42b4b5d87d20fe41f68b5d1bb5002e0058d4101fe34446d4814b176e047c39e87911b0a34446be8da89ad3023406f80b4976f002c6a08d111b5236140a58117006e1a3434c869b0d2616ac2d8868505d60ba46ba8dbd00824c04a7e802303c247bc13a8d971bbe09246c38ce101be012ca9387290e3a50ac5db8dd708de4b9a005cd111b52355c00582e90bdf0e346de400b801635a46088d7519c218b430d8d970502093c4ec400b9aae35a46708dd51a2236a46c2814b006e16ac2d685b129fa07848f78ddf0492361c005804b0e3228642f78a16a577054c0d84dd581be0e546cb4d858b5616b410082151bbe103c3014d7d82960c42125c14b041a092a6b4d0ef1bb934ce03a813a9a3f0a7c9924b599bb216ac2d880e301ba03846cb8cf319c203042498b591b7a35d412494c09a230e4c6ab4cc38096082438c4c11872a355a5dbc3e92f360fc45aed77b1bad2d6604a94b88183025406041ed840e0bec0f649b38d561a9c579474398221d0c1af862d0c3626cc5ac94fd06c60db45db8b390592345c13f4b598b561d0c60889b316b20d7c5ae85ad06c60db459c8b83148635f4bd38d10976f1d0c1af89b318220db41b18b391afa16b45218b830b562d645ae8ad9039a5e9c68f4b5986c631424d9cc110e860d7c5ae86230c5a1a6c2d585b1066e0d6c19f81e106da330c4d98b59176e0e2c1c682b11ae637b2661c69b0e860d7c316833718222d7466182f7071a352a661c74318220db4316869b06be0cfc19b8b5d19862c5c68b8d332ee62efa68bc6230c5a35a2661c74318220db42d885ab0d360d7c316833706b6078419f8b5d0c46345c68f8cc31a6635a6660934a9a671a3434286e7287234ca68bc5b10b561a6c3a1835f0c5a0cdc1ad81e1067e2d7434686850bd61b9ca1c8d69039a345a6bec6230c5a16b48d89301055935a6b128afc9a2336cc68882f72f3d347e6b68d7d05ea33046b44c119822347c6ea85ad181a3614592865f0b5630246098641056e17b4337881d0e265e349604d859a3e0b24567951507163754bc685ab2576302268fcc111826347c2d68c0d0b5630242f694d5236236141c68d66a9ab347c6d1874306be188c31682ad1b160a345924d1f982617aca6a85ab18121904311874306be18b466082ad164a0d041c692c110761fc42d68c0d0cbe33042f58743182219bc1468d468e8716b43a18c0d182216ac60485ed1826347ca6a8381072a354aa6ad4d51b0b16ac604862d0c36361295dd2bb16e553562d5971b181136de24a91f29b0b09fc567977716e535fe2d685b1043207ea4dfc9bf1a9533ee67d8d7e9b07344c0ca8cea9ae700fc2d885af013a041401947438e86347e1bd838d1aa51bf611886fc99f70bec68d4cc396b207345524cc18b5a16c4503c21d03f51d0e3a18db70706353a3a1c7430d36281c9a78bbb95f22f045c1834d143d2be657c8353068a317257cca9b068e2922503cb63162e0d4c50349c19a32) (ReplayFast.packedGroup 6 0x35c2674cce91a8211cc6654d4199a6344606e80db19ca3364679878b0d1a1a140af81610dcd33ce66980d70361330667280e3072a3362004c00919ca038c66c839519a500260048cd2853f025414f4c1180c601843d385f6967b00141d497950ba25de214fc29f01a91e2e2078cc28e7b16ac2d882010416077c6bc444181fe54c21ecc0510f150c2e1fc84990fbe14f20b1c5ab02c50b06026804b1b1105463358dce816f1a341ec4005800a054405b82c119820042160c15106160b0400243d98d0a1b9a1e6c5ab0b620c365ea81de816f0c2c0a880b7000a33dc160d45105810c2e0a88bd50b56001420581638b5a180a0a8c0b7000a33ac0a8840b19861b846888005016e33ac0b185ab02a2102c2d686031a9635241088d5b01c633f40a580370b5e16acad984c308160f2402780430c56186c2d8821d0446351c6a28ded00960c346ae945108be025401980fb02461cec39e92690616420417d977b1a250c360258d4901c633f401b853507f23044186929882c716bc2d58151088256ca0a8cd111ace0f646a2820f0072356c1fd81632ece35740a88d4901c6355c1488d350e52357c2d585af09d254741e68cd3085a0234a79415182c6356c2d585af02a20384669951d1abd05461ec8d45102e351c0da80e902c65d9c6ae8d671ab60fec1078039009e010c2d885af02a2334c04a80330206344c0a4946f05fe0bec6a9837f1a9505466a3804b1ace356c1fd8d45041e00e42d585af19e61c6c3b683911a962cf40548d471ace083c31585ab0c36117c274945302a25e74a1a8d1299e75d9c6ae814f0292352c689822523ca33cc1df815099e716ac2d78b3d879a11062748d5e82c7359c6ad83fb19fa110466980e1167a33cc0a5814d1a96058c6ae4cf387b2351440b8d47036a012c6b3820f0072010c2d585af0e324a8c39b8d411a6a56d467994309a83205c6a380e9009e02746d38d1328de0bfc68f8d52967b356c2208cd301c233f46b383fb07b235141078039009e010c316861b1a9254dcbc2828111622cf46d38d13028a4ab2679c4c3085a0f3259eccd3257e27aa3adcd531a8a205c6a381b501f602540728cfd0d3218b434d8d13022a0bfcb72945f1a9e0cdc39a875b05da530408f834916c91106679957e87b3357ca87868d0d0a5144373422984524792186c5ab0b620924b9e978485831a343428440819b0814128828f167902de1608005016e03346ac830d0b5616bc1ff83c928a616b430380cb0c4618ac24485231a260f64679c4531abd0f6621684c30c56186c669845f038e13a439496c119f90c362d58d5907fe514c34c868529da11ac6b181a31a265deca6184f0819b001418680050196188c31583d9019a121a1ecc0cb0c4618ac24380430d1a188c31586990d361a4c2d585ad0b5e1a1402a83ff0c0e514c24483c929e2148ca4c84f119e64b9a066c62b0b5616bc1ff83c928a6186c27494a3019902de16080051a820f6405b4d73828a599a1ecc3d101963324186d4ed01ea033666081b0816f16ac2d685af1ab6101ca76830d0e660f24669842d006a022c06c80b70e521c9439880cd05120f64bb68d47051e4b4c6a443d98e721e9426180471ace0fc46b98d5d2ece33f41d68d1307b2352c0a582150e390f66bcc8d6707e20f44bce83d909f24fba6b9c3f1008e1a643428535234a13c46a5950f1a8a083c6abd2a92986344a6a0c3d10196188c315848f090d33ce67992ec9a6713a4a2a44d386961bda224c4a509a50b0600282c1089234d46998d5f061a356c06e80470b5616bca28951d08a635746088cfd079242240a68d67006e061403f8d4f0192092413a826f1a92473ca9b92ac9a67032c311862b1a82357a224c2c101960014311862b089234cc6a0d4ed090e53b402186230c561a6434d85ab0b5a0154303945325c212242748523022933062d585af0106020403d81610e6633041e44d338196188c31585ab0b5e3504243840701ea0f246ab81611a65355e065862b0c46350497984869a8318ac021868d0b56186c2d685af00aa0ffc30392e10792117c24f846b0362058409c444981960014311862b0b5616bc076830d08920ffc24483c929e2114c0d88d33810602043998cc18d321a141df84f102b255d409444498c560014186862324210c362d585af080e1122160c0cb000a188c31582c1198234cc6a08097061a12226a0c0050c561a642d5861b0b5e1a146a097630e660f242788d0908bd350606580050c4618aca7684889a531a8cb6b4d259bca34a427f85011a4934a66f085051a5134ce66080cb000a188c3158d110911348e028810b1a653446a768d5e99830b0400286990d0a330420394ed0e6613c46af8d0981ea33860b081b0998300146608ce107fe5e5c0bf8cf38c5a1a6c1c1838d066d33860658cc98c4618ac2434cc38b5616b49694cc1800a3304a288d5e99830b0467e80cb000a188c31586990b5616b42d78685090e0ffc30394530792148c27894991a264bb466981891a9e0c9c0d08d5298231a642d585af0d0a102cbc395b28583001408282c109d25b7c6af4bb7a98614ba42bc62309110b0639980830255073e02793ac800b00146848d5702b2073c16086230c56215a5aec4e30afd2d66226857e90af06c492b80f501ce5e5c243478b8206489a160c78b1a221a3434286e7000a)) (q (ReplayFast.packedGroup 6 0x6403a8043007e54f409e897b0d6201cc01e84b309ea22240d888170ac24ba409a891c937f094484f48178d06010c01f953d12f6267c00c8075027a205c48e49a98c6e190431d9643134d257e78f8e3f03063fba4a2c35b00b51fd624887f492274a0430a93c2916f06740ca8f8c91633b240cc8e88915b408c176904c914f00fc02186810d1e13d244dc69d09e521f67f394031f01205e2c594088eb73c84b148ff08d071a0c44446fd8d5e4dba341c8fb12be047401e80410d0622d411b9755133e2734039803f008601e4327865113622534250849107563d52341c9d512be23ec1a993cf107a1d4408e807500e600fc02081b103263c64788838b28450f362f585cb12a50e1632486fc8243048444f42a59276161449c4121916a1624451405dae72063202dc2c92bf101662da81212c09015e02580471faa3e9c74d82a500ae016c711838500b219348f0805d1f2e3f7423f8fb1049e22c445383cd0b6a3f642238fd288ff03a4b2e4059808e3a6c7ea868300b23f741e6847e80b301641c2805b1c46015c15280471d36012c7d3821d0b7a16fc7e98f970862226c1278fb101d20b4a23fc38500b6388c4588945016621f202cc38500b6388c0258fa71faa478402e8f971fba0f344d489450b6a0164b618fd2870b016c71182a500963e9c7ea86510c9e01747ee8385080201647ec83cd12890e16152864f0ca2011c74d8fd52d863f4c3418fd500963e9c152864f00ba3f74328805b1c460f34218894480b70a940238e9b00963e9c7ea846f1fb2016c32882790c9e3e5c02e8fdd079a1d6c4d4405d843a1014a21405b808e516c74d405988020ffc7ec84311fa5015e0238e9b00963e9c14e82a50c4211fc8d8881700ae09f407280951085015e7c68817054a1944124804b1f4e11fc8d88f97008e3a6c14e8fb10512187c02b805900b601741c297271f720bac7828159236e04bc09484b70aea15f47ed481780963e9c23f91b11f2e011c74d829d1f62205c127945b1c45205e23f88ad116e012c026922a8eb716d47e985df87fe5b0a23fcfd500963e9c2ef8fdd008e3a6c1548fcf053a3ec423f866b0d0711bc7ec447f92260dc44e742a5808e3a6c15280d1008e3a6c15280eb1fb2039471180e91f6201f40258fa71faa07dc0fe8b45037a177c7cb82811fba093c45883cd879a19ac7d842a59faa34c40238e9b054a34bc23f80a0854b011c74d804b1f4e3f546988d2f054a11da1e6c3951f190ece14782be853f01f404095032365073e8fc93c703ed04de26d84e70d3d018609b8a3b148a018452193650b02073a030c6a1141629243588a390d5e29045238a4500c21964b84883b10124ac432086850d061adc92385ed245a4f8c93589dd051a584a0e7ca4714921abc52086b114725c244199167249e288209bca49147e2914b7888450e261ac43578a4714725c2452040638d762882030c6eb146e0eac321928325fa17ac2f6883914861f3c9f38a3b0d72129422482e52715017e2bf8c550af5002602f8d130012349c07183951a35002602f8d130012035c00283a90d321a14030844d0afe33848fb84f280c334ac02fc00900c2017c94d844d28b6018c09b405f80be035c67081cf00c21a34342829f0f161b9a14fc05f053e186c31683cd04fd0a7e1c6805e839f0e4c02f41379b3e036c67b40618012018400283a90c56186c22c957f1bd2037467b4061826e017c06b800507521a64342806119c213ca030c06100c70e5402f4061826e017c00480d70d1a188c31586990d361a4c2d6868500c2018c08a857b0362495c2b0816102724bac241413780be035c8fb406199ea33bc06e8d9a80bf002406b800507521a3431586990c5a1a6c2d5861b0b6204dc02f8d3500c2356c06e80e319d635240278095102e018cabf84930182351c08a84591a8a353c19e942f1aba073c1128a5d23ca130c1d98d67053e10146a98d590a5e0c6417f8503178d073e6a79781137e2d941a68a0880c3017c00481cf1a6a00240318d8280bf002402f87491ab5017e004805f00c2035c2d585b10eb504de004805f00c2035c2d585b1026e323c6ad875b81ba038c6758d4900c60a442498d1f0eb5323e00481370e9343bc6af4137801204dc031828b9b0634d209bc1370012073e013848b1abd04de69a800901ae18b434d8d5b01ba038c6758d49102e03046a38d4f067a0a7c6a982ff06322f3a031c03d0b6216bc0e740098012037c03181372a020a2c3a48d991a36037c6ce85031a92035c8fb80df000a0ea434c868509e65dbc52a80b12aa91d263a48136923f362c17d8db2826f04dc00440638012018c09bc0e11ab6037c1ca8d9a80c700143a4800901be0364677846f1b320e6c68d813702c21034031868d0d3211cc2998da10aa2141426183d32aaa1edc05887371b3e0eb42718d008e930e5409bc00901be03646758d4908e611bc3c588172f3a359c6ac8d13000a0ea434686990b5616b46b185330a0a323c980950a801300246718cd3026e3444665413799a611bc6604009999e002466680fd123e334409b81a3199504de28280050736334c02f806314060f4c0d287ab19be1d24154813719ae0bec1be8cda99a30664668491f8012334c6a08ccb19d233940718cd9102e335c6798ccd199e00141d486990d0a057c0b0930119b6247c2798cd505d6) (q (ReplayFast.packedGroup 6 0x2154006801d130e1bd435d89108033188422e40138d06215400e8c571066459c41d87f10c7619640068013003217ac3368491054a493c00b401980261a0c42a801d18ae20cc8b396f1001a163493d801927ce26148b6893e80332154006801d12c645b449a4013803a0034261803d0086004c2bd845a8027123c3418855003a315c41e87150b1a1682006c855003a1a9434180130cb2003400c83712699006642e811d11bd005e48384911201004e00689a90039003600e88550d4a1a0c0068013002e332c4884017801a2154009834b04621924341865906d62102009c00d10aa007401e8041002608dcbaa86370ca2005c00c897319be21ec4a188f7094a5d5a00cc85500b60d0437e801d0d4a1a0c3759741107220cc8b3974311be242c48282d9094a4e64172890e802f01040068317007a08dcbaa861f0032005c25c859702f615d2009c00d003a21543528683115e481441991672e862252006ccd5002622bc66a89450026225c120801d10aa1a94341803d0086196431d8cd7240a003444c883b083e1fc402c845d091e19b493b85b50009016642a801d0d4a335490288390f9e25140098cd7001a01642f585b50bda112445593e7113d016630c8855003a1a943418cd5240a20e43e7883b0fe220240098cd71132107c006863b0cb2225c1ba8241124e49ac22582b711460ab4a0881e5113e17542cb936711e1004e01e8041046e016c1ad97550ca2335c490400d90aa337c31d8683128a1bc400e86a509860a2401f803d0086481441d8839106620243f887cf001a3334709857f083e004c02c8e152d7a1b54247882727564f144524059807a00fc66f8ccd008217ac3358e110896511ca3a88a48027215466f863b0d06196401f803d0082010c703866f059217ac45286af0b9500368b386590dd61dd4337867107f6083c070800d01721ca40c087ad0f72074402c85f7002606d426a927b26be59a2006c20f001a023c04881d10c2e572c3b247758416037c15f87770eea060495181d1001a02e266fccdf0d5e269a66dc9a712861abc4134cd5928a335442a807500e600fc01e807700f20e341ca975b2ce6382a66bc01d098601cc03c842d0afe12846474cd590aa01d4039803f00ee01e466a975b1e3133564a2803f007a380c1c5803f284519ee8cf91670b1a19ea4a2c07500e600fc02081b11e21215600e8683007e010442a8375128a23e44598cd5135a0734441811d1e560dc448c4cd58d5e209c4a48855128a22cc47c801d098600fc01e8883023a02cc2bf8e1290ab24ac42a8918999f21243f896bc90ab271466788b30d065d0c341836500ea01cc03b8079108a1e54b448b0510a9333e00e803f007a006400b8041008608dc16486fd135a220c14088f9023a19444a483ab02f605b47864ccb8d765c1a413c041008619342e642e58d06196411b937310761fc4320803d0082010c17289010ca20a0415b8671091e5912172d37310721f3c00e86a90b461a0c37583ab0c864a0c2f593e7120a1ae4252844905ca209a4d4c8f7023a21ea493c03d00862264457845b091e5af2492c6590cdd1bf602080430df922868c28d1522e904864d396ef12d500766678cd5003a1ac4021803f2a7a1a0c020890b123224143b182550bd6240448889a90cb2332c42487f10cda1244483401d80ea0064021803f19aa54f409e86b1199e1a0c039801d008201dc03c8121135a1d8c2e685eb0bf6271430c86210c6e193c8d783e70cb222cc450892b06ea0ab415b8cda91431964ba1968710920d243f88ce90cdd048634186bb19aa1ac4667892519be0484452894500b6249c1a088eb0d4e4822090c6830cb21ac4021803f2a7a010412a85cd0c9e227c44c9715114212cc66b81211146212c24887152569337e0208043134e173432788ae924b33544928cdf108a010c01f953d19ad337e3898ce4924b192403a8019008600fc66a953d027a333c341801d008201e432c8cdf124a0d5447587630bf617ac1f38ce919b719bc66d881a99d300fc01e804100860aec15e824d04a2392c70c8e051c9a0fac0248d72924b1a0c32c86490d6201d40398041008601dc03c968711d61d8c12a85fb0b9a17ac8d786190c4233a4336866f056e0ab41ba892109222492674c81d0e261bea66fc68306a21a9c1b8942c99ab333c341807500e60104021807700f2240c4a986af0b8e256c4ab85cb0b9a46bc31d86590bd61864310864f113a239c8c283510d4e20eca1687f106be4a12667cccf19be33549b9891899ab33549b9899899ab1a0c021803f2a7a33a466a884510961c549b986b1007e010c6758989096613cc677c5350b3d33ae021803f2a7a25dc91c84a90aae05bc4414cd58d06010c01f953d19aa33a62c4937312ed33964e2918511ed338e35192fc99bf333c9b9895a999f1a0c4199167199e254648193e10b1a2542667cccf008600fca9e883319b7459c66bc68319aa16542c6896699a333444b3858512c533569f0868299a316242c7897e999f010c01f953d1066459c34189051222332eb788906998301d4039807700f25d6a427c353109d323e01f803d0086384c7ad8f5698ab0ac48fc82aa978f13cc259857c91e326e445588f112f70734b6c491d89224dda444c41b08c1205e2d192a48d07010c341803f2a7a22242cc807500e606c440b48898d06) (ReplayFast.packedGroup 6 0x1aec9258121109224ac95887f106b60b942dd86711c8e10c44a44079868201e201fc04300360074009803f00823c9c1e6909905d2425c1bf891906de426a1e6c041071a4082021c01b0026271400e8661007e010c15b82b9116657e41a0835b110624ac1b4823505b2048438086730d721df44bb844905e1006e0068073007a010403b801b056e0b4c1c58079abf6004c4e2801d0cc200f402186fd133226b403c8639103619c42478491129201d6328845c8037004c4e2801d00360ae445995f906820d6c47c892b06d22084946884d27ae266200dc3cd0026271400e86611332006c03c881b00ea26b435780410086590c2e586372b2d01e600985c9003901d631c895b133201d402180790cde17ac2f685b513724f9c4bb85510a6e43f200dc013138a0074330803f007a010ca9e86b112ee5bc442487f10c2e26b431c801b0ce2123c248894908b615dc44189890306206230bc04100861d8cb2185eb0c6e2492224d53d023a256a1e6c013138a007401e8449079a0e2c1c888f905da0bac72f43cd802600f41e682b9116657e41ad838706f624ac47c836905d639821e6c013007a01041e6827d1caa5d7445943cd802600f41bd83cd1cad1726b8c89188893004c4e2801d002600fc01e84491c1623e4bae82e7116638241c895f88893004c01f803d07160dec7038e0d05720da4459835b12550f361b7891882430b649b8401d8026003446b401b8c7200fc021866f0b6a3cda00bc04100865842009c01b0242005c00e8013001a0f3446096b711790f3600d83cc803b1a8435286a3104e254a00dc01705ca0034341801d11720d4400d864d0c2d0076009801705ca1a0c090863b0cb2112448188e70d760dbc00e44498026005c17286830572196402080430d4a1d94224864d0b9217ac9354765802e0b9466086838242004c31d8659001a223444a889d111e1aec1b786a5109e4d1a30bc121001a01d4039807700f2112446288bd161e22e442888cf05ae04740e6957c88930484009844927f620cc8b3924b11be54cc485444991ce54cc4a9401b8242003400d88c5113a239c35386168037004c006807500e6006c021807700f21a94ba0883322ce112430b88bd1172214416b811d2afa0734b1588ce8c2f004cba0883322ce20ec3b786590082010c925822f0572237c93592db0bd617244854449801a112444642e5807a010411d835b2959005e00b83730c2e0b943538121002618ec0209205248e59e4419890f1206459c2e39219121619e41d587d110b9185e090801312660a944804017801a005c46543cd8242004c1e6892311fe1a9461943cd802618ec1b481b5069a048443380130cb21a949a6885c85cb048400988df11ce0a963529678836b0da40da40178242004c32c800d079a0a94009865902420f3400b82e5001a004c460974311790b96009863b0cb2124409083cd002e185c998883b0fe219c435282b700e601e425082e511c615fc430811d191d0b96009863b007a01041b481b505ca0d0413e4617824225421e6c63b0082010c42488450fe21c4c62b893309224bf4671866d0d420f3200bc12100260034b7880171186231c45e86bb0a12595446440178026048432c924b0c7600f402089011206005c998883b0fe219c415b82b9112a17561ad827c824300342ea86831066459c09082a59186492c48041218d0620cc8b3800d0242185c4654121824215dc3b286831066459c009800d054a23242c292648ecb1a0c419916700265bc49258905007e010ca9e46838baa004c020920526e61a9c472825511d5175634180130cb21d94b78800d007e010ca9e85d48ecb124431d800d0082010c42488450fe21c4c336867119c61bec2f582b706821d8cafc88cf05722292341c03f008654f44378683108a1c4cb9988e88d07259c35c80130b2a499230bd24b120d0486090803f008613bc29a80130d6254f427a84b319a2185cb7789670fea258a30bc84b24361c54a45897e824300fc021812112761ac4a9e84f5126a12cc49c94970d4e2392090c03f008604842c093052a7a3342090c6b1008600f422d848f00820954009863b007e54f409096bd0bd6185a090c81d10361c4c8b393730241185e021803f09ea12cca9e8013007a116c20d84610ca218640208255114e13bc30b86830d4617b43b285e308d642ea341c073001a01dc1698041119e229415c909c8c2f01cc009800d00ee0b4c01e86170d06233c45282b91cb51a0e009803d00861a8c2f685b50eca39e423585e28c2f004c01f80430c2e1a8c2f685b50eca178c23586831eb11d964c7896f292e2612341c073001a01dc169804321fe1b8c127911105d6223a30bc0130cb2262c4b58981114a1ae4129915e8bab231c9258904802723dc353801325fa20cc8b3800d11a6492c4884449a4962252172d29d24f90a96006803f00861ae4a9e88c681231ae42c4949480270244009803f0082010c4ab894311ee22bc12a8651134e190417282a50d7254f44b942e5801a234c1b78910854b1a9c00688d30cc24f649a38929068208eca9541b5846a5d32048c649001a244435d88d311ee0dbc330801d8d4e59ea009c911001a234c92588450e264cc49b98cda801b003434186bb0026241a006c013001a25fc42a86832c960072047c2d7102d016e9328059a41a4812009c0130d06)))) (q (q (ReplayFast.packedGroup 6 0x24f431d803500761bec41d87c3086a12444c6425b90ee0d4c47741b587b2290c49c803b000a0f6452187e913061bc431d825b115251d446881b51379096e01a80390696096a1ecc03b000a1bcc49f883b12765d0448688d128ea0f62486c93f109226f4925890c927f24ec958841b0c7600ec00280390b76268c32688a711a223bc4de887706a624341b7942c87b30f64454493b8d4e23ba3f4c9b50c7624e490b87e892730d3443b425b84625cfc12d47e98fd226f21ecc35510ed047ea6082ed0ec21cec08f400d801a0f62007c00d001d24de006959c926b0034ba94933801a5c8a1ddc00d077511560068454925f0034b53492b801a562a494c00d24f10f8e00683e2924f00345004923801a2c423a2c00d0e892486006949e923300348714911801a5212487c00d13ed174e00685d2921700349194909801a462a483c00d2771241600689c6920700349714901801a482a47fc00d261123ee0068b2091f3003497248f7801a45fa478c00d25a123ae006929e91d3003494848e7801a4582472c00d2369238e006916491bf003492448dd801a48d246cc00d2461235e0068f9e91ab003491348d3801a4482467c00d237900ce0068032810f003404348cd8de61bc40bf48cb84a24ab2464c251049a37d2463c251049a393a462c283047a08ec0bd48c38d325ac400248258b461aac16b882491831a6434786950d0e5a0245ec35326d119fe2c5867e91731bb49ab48b586da4eea0f6c20703d922ce35c93de915f1a74ad648ab8d4e5a6a44cc6a311311f6635287d8912b18c444a488d911a0012122c0a30489229e379927082c7103c0b144d38c92134a452c6a72c35228e2c492fe823f051408f442787d656da172c42705c911fe14e847e882f12b420b44bb89765a3a44fc4bb2e9d015e02480568b7318e42dc489da17e472a44cc6e92715225e37693ae912b1884996488d822e296a399c73323a5220e353941a90df00342088227253d047e07e811e90bb0d541a88a1e8c171c4c3ca82d91612182c18d482da6aa4bf2415c00d078a12dc7cf9231017a1182266c04f00aa12142c0887b111a220c2cc8425090e4714331882d132e23544ba878906e620ac42388450f9e1e1c38989c906e6133433b93bb09f9133643792fd128e116492e83a9099a2562416c88d1106015402784850b3210942438663238a217444a8969119a264441688450e2648144ce489590ba22344418055009e12142cc842510f6160444a927b1092211442592b10e261c54902889708b20ea43958979135e307492e895c912f013c02a888d090a217444a858124f62114389920510961c54937894a912b223442e888300aa013c2428599084a121c33189712de22114389920513752176446888300aa013c2428599084a121c33185810ce622544c89265108a212c38987151376315c351926f12aa269442e8940912b19dc446888300aa013c2428599084a471444a8969119a20b41b988470f0e4eec48448958ce622344418055009e12142c0926510961c5444a889724de24da44bc67300aa013c2428581111a49944228713110616644bc8c570d46253c42e896c912b19cc02a804f090a1604446926510961c542c0806d00d606c402a805120fe3e2c281859e90ab12c442a4883a306220a447c4b10a8e1d8a446c88d0cce198c036806b00a606c446e903a911b013c02a8487084a220e036806b009e01440d892c9259521ee30c861f090d21be4e493731355219e0d08f868767081498e83b290c31a04343852e90bb107c92e485580aa01442a386c50a5d214602a805121d5213e62b920d2de10916006824515c52106085936d264909de1318277104f120423c863490431454994481b8db21b34a3c452582aa04ec09f852528f120162408804900709440c38d688ff70254ad147f5801a46a23e8c00d2b0d04de09b94208f9700d4070871a8f0300d406c8710838f00d438e87110e521ed40e383d3085a0e641e3477da536030c13980988eeb025c2b0817c8ee312c436292b28ecb1b3436c82f28ec71ac427846fd881a515a350c037006a380a341c4db2841185e00696492c0d175604e91768b930a4c14790dc8b8f3b74769828d1de1135625b91ba899f0b249e382ab23ea43b212bc63f045e0ae412b444198fa0734355864505b208c41a1844127c61e043fd8803233e1dc4190825b0306298a220cc7d0c8a0924641831712c25dd41a1823105b207343558645107620e441992b10ede1dfc8cf917504ae5c5c12d977105e20c841fb82110306052c2204449801a1a5c948925e879b0034348869d19565a3c01942e58486034c053412189aa19d4267407984820ab203bc27d050606e40ef407586fe4f42039c6652ba652ec2e34043830653d2020c6190c520a1200dc22d0501005e319845c80270ae4aa7400d8026003446c8017125e275400d803f139900f620d8074802f004c4e689d50c76006c353800d11b2196c01e899f002e22d4172894d25fa12443e540178026275431d800d11b2196c8c29533107626c43f886710cde12442f58017129900f6009800d11b20adc15c88b5007a01042ea403f8c76597a00ec2eb2041006e47d8013802623e4021800d00e600f40208077007e0b4c03c801300e6003403b803f05a61bf44d686ab138a18e4021801b003a198401e80411232) (ReplayFast.packedGroup 6 0x3c726d9c2f51ef12d266d98b489c973a543358e9c9c8f082c10890229b67038c6d94e3f8426082c1088e072155386673d866b1ced38567038e02937b26f40f08e118b621a7a703c201298e346a701c20d042a42826fdcf150cd63c926fcd03d0cd64162092c20d05d604923c0c66b205d1cc63c08731282537d6026804b1f4137b602580471d1537a60298219010d37966f28f9105da3eca456c8ad05d20bac8124de585d20bac7c94de19bc23ffc0d08f669bc3066c0ca8fac9bbb37747834d89842a36226efc14b028a3df252dc04f14b5377677c81951cfd2c961b18b249bb738c407090429bb3237c8d04dd79d6e03647184dd59bae3752433c8671d85375e07080dd1be5375671e80d91d8537467c381a3210d219e433906a976b013c072808696932ed45a48eda9b9f3adc7bd81a320912cce32c96bd158e2cca444c889094103e606880f89b7b16f43294125829604941884db381b63b0a6d4c3ed22a9369e07c80869b43093c4bc4d9d808e3a4a6cdc0db01be37ca1d2c3a509e936660a681451f11365e0758cd09b17362c17b82fb0706436a6c5cfa305ea0e0c7e44d8987fa47c2570c36315c1361e219813c9b0b0a341498e809b07258409d4d7d81e212826bcd44d09ae10342794d758a4605026b9c64f0b8b1abc2e24d718b12160c53e4d69885a130cac9441387e6104a6abc6f10b31350630d862b08b934c671f81871fdd34be7218ff3030e418a693c04b008e3ad268fc04d009640e268dcd1b1a3e084c10290d29a3f346c85e820921cd346e10382150422431a68ac2e905da4292062d4150189344628e88c09a03112c4b04cf7853a08640fb4cf585be22ba58ec37306e22c72679c3732e3d2536253894c8af345cc2bc4ceb8d8e14ba2ddc375269e229ca5a85ba99d33aec7f281951efd33960c281871c051e4e3c98f18916f21f40cd81971d1122c667288b71161339674f8f6503463fca66fc8c91dae37e41298ecc99b716145324cd78dbe13ca66ac3b90065334620384a0999b0d8c51a4ccb91b2487a660c6a7254d1f460af80f50fa1323e25485910aad321e11b8c858b56193c31a44498d36112261dd3bd23fa4fea598d19f22ce0b6c1b28b3098674e3c9254c1d820a501a5f5c40728ad06e60dc81da97a31a2434e84ec96b705340a78f16964318943178486962313742bd4b0f813a028c1584b0387f6126a580d479290d2bd60b0855095e71994ae94af181025a524e6d52322fa58b24c6c0291399261e4c3898c95c706fc0fd46d3a3921b4c278495b810604a44ad458f94ce163c5394ac78d761adc35c8bea95671aec4ed4aa1a01e404c2188e28931b263456c4a9f83063c6a2a2c3f90a89296e07480869403280451f816f187128060b6817314e526de4d189b7191a164464f49f79cfa40740c18f6093ab106c3318486939b009c17049c9a2fa5bda4e3c3d127612716029821d010d1fbe944816f2c061fba4dfd19b2ded26f60dd81e0934b08c4b5048c7918e26924ddc1891e4524fe7a9911f1cea062449f49b9aa7a177c3b849b78b2632124d6d0b3135a09341298e5c935b26fc728493f9ea6447c85c893f135926d671b905b03123c6a4d9c36f0a0d267e1b5899e9363448c7a484c9226126be1b88ab8935b0bb44ec49ab86860d2450f8365141116d612985b512f126a603f808505a5269e36296e6934b42bc1278e6491932324767824f1bf511065cc8adf088230b24cfc99f1801268e2c6858b0b0e321a4cfc363189126261b883731601261e4c38988933b00ec01c80351c950d864ce8c4918020d845ab499d933a2cbc1b78bca933b0da41b28b1e93330d9c1b98bd091fb2ce41b88b1886031aec18048f391e630ec47e4997a09e409c1758f1a93230fac956498f810a02042a8446996f20b5c5e442a7854e11a431a498d86e62a824c5c3731605262656783611549261e1b48365153d072624881c8930b1a9c1a393be93071634b7b4981a15a440c1758f4092ff15940be460586d616340b9860492f32bcc5788ab3158e2bd44d996fc92ef168441a86fa92eb1a7c27683a900091ebe3d7974292e717b49f149718cbe582a4b7c10502f91f9e20a84910b0e05bc3f3855892db062471943b7876e1534279496b882a5d624b3d23d03ed258eaee884892c3020c9c1463d8c7a1244b66405980b25bc24aec2d9102d256eb5984f092b3197432c8b5a8747102c1d183ca92af5b2c1b2836f1605046e04c811a92ab00d406f926892a705241f785030a85182e1a3860a92a329041a58a8c8e5f563c218872e929f16ac357869e929b0c8c2c293529297161419187030e0a1fb49f84949842a56324a3c64f288d25160ae84e52b21250e09a924c8e0f09041ba82b08aab1aec19187ed0b0a1bac25385550c1e184c38396e910890c8e2c2884b06461c0a4a0c6c3060e0c54189830103ca17a42f282b5055a03a446743238b0a212cb7b93ec82e30b6c0b88322927f39d412990b8927b1974ba3493b8c0e121a49cc2b92ba9243620e83a691df04a401681da91a3031c064802727d5224e32686f30c6a487c12395a50065216e42d8355112522a61e2962a90ef0dd419f482d8d4e55f23f4c63b28325bc212dc64104b51f0e04b817a8b770b7c46f4435a3d657220dac1b5136d096e35185ba836b26d412d81b487b31a9441641b5836a)) (q (ReplayFast.packedGroup 6 0x501a71ece3d2052410a539d1fd150e164c53951fd8b0e163453e450f871a143c36f90988d2f1a2434b43b7896a0eda49cc63f12714206083931aa073080ca1a4fad828a51aa793c0ed1f593b7681c88569c070fec76e44bb896a3c9a211c2111c05107620e966a83b318040ec41c7884612ea06cc0d9038d0a6632d82988767012c1d94ed9846e5d52751c0372701244e2c3891292531bc449447458de61d12287c50f071a357a746cfcd202e06648a1462f9db23a340cb8ea28a1f152c1c6850f1ac24202287c50f08de460c239838d0d8a14cc25e94052369143e2a586d70a1e47f428b862f2dc147f61c695e6a10310cc09d450f8a2a143c1c686d706f61b1484089d110f942068c1838d0a2a0dec84045f1a3e617cc2f88c0293930dac4e451e586e60dac47e51658d3e0bcc8b251d393a205fa85cc099217127264e4831c8c5f1894317848ca39f177c24151cb8d76282270ac6c50d0e45ac29948578c56215a703ce071c29274637989d0a2ab385c1278f76a29f38dc1279026a28b0bdc17a8fa49ca70a3c729513d9a3652ec70150b9a2aa46ca34bc6970d363cda577caef05722d5a84ac599084a561281ed15b1cfa10c48a74e479c8e4084106903c98a716bc2d6862b0c46314a843d13d228a43ea7eec6190c420ab27d8d095209219ac8434df99fc23fd43358fec9ae34124071908699b737e4828458f8b1e2a1c6b88a708b1f163c6b88cda9ec73ec47ec866b1fb93d7679090b920c13ce679c8f630cd63d7289bd0f5226e19ac89651bd849a09447164f3f8f863e42796c33106ed2cee87b8f90964f3d1c79f82e71e592c6e15c8dfe86c30d842488b1b16760d9459341d983b2251a869c0372585369e4a381d904ea369a726c0552ace0f8472646718cb22b1ca4886709d0b18e431f89789bff434c4bc4b4f9d0a37fc0c18eac95d32d3c15c8ae8837b00a40de8842a377464c9b5833a9277106ca25893b08b546d67f88f8b033242428d7c0eb26493eb6a869464926b3eb449a51a98afa15fc8d2c4b30ae91d2e04b817f0e9605ea8d0c1d70b99375e623834517610a9e15380a09b37366c6eb4f559fda3d5478e4af792f217b457b4ae992f217b457450238ca222721d0c5df0742121a5a8c64f20452d3e5a885ed169d462e04b87c32bbe05f28bfc35b262d45b616e8032a2cb025c195817aa2c34c942434115817a04548aa515f837a07da8aac65104ce18d2890c41b238943660279477012a04527e4c65108be137c22e4fa1830606147344ea98ca20a0a313c6270c3203d40768ea89edb0bd48f94ea99f42495274ac20721b117262e48f6d1d52068480945c99f92172474a4fc9833606547e44fab9d963fd40ca8f8e9daf3b5c7fe81951f5544467df8ee9032a4012885d51b11e2575a2adc4790ab507b68238f8b1d8e40ec82a828f03d9104e1068412a207088c9a250f99fc23adc0ca8f7aa17b3e1c76181951fd93bb64c688288b93065c77645c78b92171c85e90f8a1ff12cc99b4e7baa7e4b240be88df1cf543f67c581a11d8d43ae8358f87032e3fb2871d041032e3f8286dc41b24b938c681f8e3103123c52869c5ed13d140a61279028a19f560c91740178c42005a864c2b12996005a672cce51bf5431e8068f4b030639b2861c61b0c5611627d0c4df289533567d0906491d3236466a8f0480330ce44748019067542f614b90c2a17715842be41158d361a6408a50b9830a3fc2859d427091142be038806d0aa142960ae943e9b3b01246ce50a1809a01247c24e19807600d470c50758ac615ea70ace151c7e425c10790e69c4b3c74672c1891c791e4e3c98ce51c4a3c1a769d0751a963b4c67e509fa57e334a00ec01d0f030bac3c04a5b844e296a720d0611c82061c7f8509d942a2a141a38a3ea133424c823866b210942262f985f1151142060bf887ca0b33e2c83781971fe117262e485c6a07353c4664503385ee47ca817c09709a9408e01481dea01f186c31682849fab38f40c38fec9fa718b413f4fb984c209cc31a4fb58c3618b41414fad803e05ea7d3c4ab01853e8681f866b20b93e7e30f93749f2f1864b364f919e4257a47204f67a0ca3c940c48e449eb73c9472281831fe9098e13192b89eab060c71e4f3782ba4c5222fc65108bd32de2d185a5196d3c9e35997369e1b19ac89a4b1b9636124458f42799f66440c17f90c882eb09e40ba4f058066235c1d34edd87ee0fc48a34edbab5e1acc0ef48ad915a3c4478b82e71e313b3e7678f1c9da7052ca98401d9e2a007481e4ecfa0a20bac8144ecd8d4e5d0274ed301043e09a49a2869e9c1f00dc01d80351c1d3846ad793b71c213a4e0eb80329b3b01346ce4ddf9bbe3be40a38f169d170ea400283a12681396610081fd1a35385671f8e149c33386472c4e81809601247bc4ddb9bb6038c06f8e3c9c0b00dc01c80351c09368e8209049034a3dea6c8c66b1ba135aebc8978512f13366002827d19b236446d185b51ad539ee04e84889cf33b2c7c781a120e5230e34288c29cef39dc8858fc905f6436a73bce771f6a0bd47d14e7785ee0bfc8664e5d85ee0bfc8674e5b85ee0bfc8194dd19ba23b0a08ac11511a920062d788009ca3065c7f24e4fa97653148f74ded809237b2726c1bf006537d6244848508460f9a45bc0491be921f643e88b71d3e06847b24dfb9bf6) (q (ReplayFast.packedGroup 6 0x185e30b9218996f09f484c86c9189931f61f89150989b1b5411194409863211c42287cf0e2630c45c99202986331ac63f8c95261a32e206ccd9d08ca3e0471b9069204e41b48278ebd0a06083406c4c25ae56477c1b18c30978b3a143384ae786be2f141bb8c4d1d0a309465b919115ce30c4b2b881318f930c661b853718592b9e4bc91c115be2b9c351867e984b1964912882f186214dc61252258cb22ccc4179676978b13f48ef8be31d0a5bdc9068bc4989b1e248fe927b0cba2114417871318b23134b848c28a16f0ae45a14b09ae3a185c31d8b08964b2c9447e4b0992b22b1cb8e86ff17262c2208fd0b7223a3f3486e811f1ea1255e4c4895716e5477e5f2853717e146466418537193138ee2e88e3a9b13053c6c44bc590162afc8ef8bc497c72fbc29b8be2982b051c7c44703958e1c0a5c9c6a50d461a9c5c94b8592b21c12584c845170a1c4c584880b25fa30528b0c9a928ad453e164823704fa3214b2d507f86da28d2812d06f06e6141a750d70f13c139d657c8a1e9ce7101c20083a69ca70db44cc4bcf86d60dc45e7425d90961c5442287131016464412e4b85908a212c389871525fa2e1c8c88b8495530d545544df786960d445054def8792177c03f91609bc718841574a05940a5ab459b4daf8d660ef49a44d9faa12025c6834d859f1641fc281908a92bb1bbc4ae48198cb2206269ed44528b134ae12790249a1b10942b94cff8d624d22654d08b2122166c8424be1847200ca4dec4b3212a15ba4c8c1052cdd23de351949491073b240d08f8c900f40647a981831ce91e5e05e88e88e7b3d4480b81831ce51bde7918e4303063fca30bc36b245914ce2998617051a0a4c6fb46179ca637f2299c4d103061446288828d05263a82288cea7051e3fea268cd851e620a3c74144c79fb6587480e40c581e20312213c19b03423dc2190c2312e5908ae1b38882803708ac00d86990d2616ac34285470d8a143c1ad89bd28420c8463b8a83175e4fe408e8cfe86430c848c183210456006c316869b0d0a1b141bd833f0c2e158442843218036151c1c5857b1b3e1cf421386e31b5d08ae19091830642165c1ae85470afe006c2d6850f0f121d0c35b838b06421a642a586c50a920d04428967f09a21b7c1c6837b098e348c05f82750a66021c1e884fd045634f40f2922b2cd2265440383650f2d131e3a1862d0c3623dc1408217098d134618987f5017e23da263d5c109fa3d346a943218a8e006c2d5850f068214d41908c77196232a464d86a50c82129c37b88390f9e134463b8a83023a2eba190c35d0492006c2a3850f071615eca108d9f1a1a1cf42638def000a16ac2d687430f121adc19044c7800a00ec28a8511001234aca838de3028a2642190d6c706421614b6284c719422e9c16c8898884f001401d84f90e8616346f785150a22002469595071bc6051c1f5870f084d1f0694687c097bb013c02a848480370e2c00d47018e02167a5b4d14f208120d6a408bdc8f9b1a9c5c84701906a4e32190cc452466316a11ac2db05b22da20c8c3a91141048601496848037151c28785350dae1b7c11a801b03220d6c0908be1172a2b7463b8701230904861ad8341279e20e441987cf0efe459c19087cd175e2ff408e82d702425cd41d481c30b964fe23e6c34109fa1d4e9e787019066459ca404321a49a2a0a0c8c01b046a151c287834124620d0400d82350a1e4f3c41985350a8e48d459884fc803708d436f86d70a8e143c1a0853519022a6492e86a5279e20e4419883d0f9e1dfc8cf875100360d6c9f28bbf024213441d4867d2c2a5d94416401b9532316c0b68c5b153232041a0835d27ca2efc328819105b25cd405483210386006a11ac38d0a8e143c6628cb118fe2a5c11a9421177a047491d42358a1e151c63f8a97198a0deca108bbd046a04742bf8752846b143c62c854718fe2a5c66283410a6a0d74a108bbd05b21ab408e9227046a5aec8e387890caa1adca71423598b22d7c9128661046a4dc438086790f9949762a3857f0a1e0d0429a8cc5190231b435286470dee20e43e79183194a129c9f284d0a49b16349f452499ea204cc7a9523b8b1a3c840998f22a46b30a462293cf107a1c54b5a52338b0a30f2918cb9518521a9c9df8be0a44f31fc54b811d0af61d4e9138f508e9b0b640c6874d0ea6467c41f93cca45b0dcc59a522786d63162912cc5906d22d7a90ccc5b06ce2d828feccc518b63204b2b8afc9b4f18ec91288ba995718ec933450f8716143a2f8c19d1d79143e6d3850f0dbe0e34a9b450f86f60e341c3850f1b4e47f4abb94391bbe1a3434d80090dbe001401d86230d3218b42d585ad0b621a142a3857b2b721d0c65585330c2e11bc15881ff1cb237b46b38d531e9a17c4af24f4d86c60dbc47e4de1a02639bc0c18f4c8c5f3784317521787ca2752905c39b07d60f5a8b2ce89051e3de27f5c22304ea4d12760cec11f0a06547f55097acfe15ea6d3c6df1b4d083e10782151a3647bc84b4da7871a143c2a3857f0af61b1436b84b9241645cc4e8835d0b2e214436286f122e60bcc25c89d1083e152c2a385490ca24594afa817b08ba02746d383caa423359469b819f1aa9482e28785470afe47f4adc857b0de2112c36b86c509722744b0482f32c0e11b445752098b1a2a6a8fec50f0a8e45cc2bd50298216) (ReplayFast.packedGroup 6 0x170c44480eb2bcd0976062835f0082571c0b386f10b0215a4239847108d64ec412e837504c20d9c7c88105287e22741ddc64d12c10d9e1b38ac70e060d8442284fd148a27ac3ca89a486cf5e8c83043619306211c42287d70e26250c62b8ea122f628e2130d30f0ec633fc0828cd102f601f401480a32745097623593b108e215a42c0835f2b8e1094247837711f618dc3268961192250fc7c8822d8a0e0f64830822d04672a6c42e89ee845b260c338884505721c4c4ef89e1266227b2062c381018906ce0198447121903161af8425091e01040628375045a41842b689fb0bd606ca116c0c506ea57d402095c708e208b413095111f2108b60208167091e0d7c06283750b0257d4238826104ba3a1423584730ad20a24378822d0c42194c223844f055e127c24e91e1133a08cc2f58c31199e0b544f7867f14c6598c52442339b3649441af81672c3e4f54a888ddf02ca021c100823313de19fc2209657149108ce1af825d1d0a36743388b33137e42246ff8ae70e222324119978e845b059c020848f06be03141ba85812bea11c4130825d08d615a492886f1113a49dc088822d18624f5457389bf190509768fe84fd0ffe1aec42388450fae1e548a8825d18522b742eb8a5e84c315a4378876319fe0414a7584471139097ea1f807b264a579a062c377066605e47969251084a010406295830ada4c0c49189fb2a22103c59581650382478c10e89c503fa03ac2ec848c818b0ddc199817702f23cb4928835f091e1bc42c0856908e222742358c31018a18dc329844727aa33fca888f910a0e097c13089ef1536313c42e913484c32f1458d8b3284bf1e245458a9706122a620ecc2b72556135c171865912c65bda0d9d2ab09ae3a142c6811fa556333c26b404183660e5c164811f1952418483780410c9e15a42b581d902f205dc11d920f296a4de423d80330776587c1d3851b2bb101060d9811f195215ac837839705920b3c16886f104be0104328845f08b20984205918925a5010636a86f10d920bcc2b493250ad650dc1b08179296a31340198041090e233c1f094ce86c3185c842836109220d9c6798c2284bf41bc83083970592587c9e881d992ae266457c411f83660e5c08f86af05a249440ec825f28b2246498783a3aa22059212fc9fb1ae615b420f8bea83b30b44378856b08e2076412f945928c1047e0d983970de2047c20f86510bf215b498289fb0746103c969846104c246222fcc1b3072e047c20f86f103b10b1657c8b83069a2f020ecc65124a211c424e921f2cde23c40828164823f123c1cb82c905a209243788961214e515c5f59459084a4fcc2008cff13f6587ca1f856d27a23e442c0847308e2097c9ea91ad023e2c2461241b38de2076465483810ad606cc32781ed06ee05e40bb9561058a075c1dd42c58de232a42b581ed070215a47968c3121324cec3788ca90ad607b4357864f0b6615a41c0824912ce3cb41bb8c310476424c68d88271692411c16287770f7217e41fd83fd22ad07b63338c8683670764654856b07021bc440e845f28ee24bc082902321da11ec8fa86512b7a52f4082951111d206cc0f6492f995215ac32884590de2117ca3b9475085a15a469e945313aa3cb4618838121320e045a490610492135c1988c312126396482382c50ef61efc5819084903b0764654856907022074082951102521ac467f895b010201ec1e49437006227d240ec1d9195215a42c0838106be1bc469e892f0c6e20741988bf7196f4264618c6d50d921a7a5fbc4fd18621ffc9f28f2093eb077c13e481d83b232a449785690ad60e04378881d20c232dc26b481dabea1864830957f0f8650dc243807f103924be0ec8d3d195215ac1c082490de224bc0bb823b23ae558446291ef24a2209c331847b286e37b46ef8b49288a551c8498d1b1c06426482392ad006e00ec7ab492f925e0a0c11b8376925f57d4830957f0f8650dc016807f00fa077c8768487103b55ac17986d50e97426426bcbf714362a5c1a38a4483b31d2c1c086af03b220749879511083e193c378892f2b0615b426088c509ae025c749936e925f11c424e849f113a021c0858164903b193c37890a7084a3e5c64388fb06ed1d2e40e83810ca2107c4978569098227ec462840f01e21d2c8c595610cc627d2497c6f1103a194420f856d08e224bca3a83769a7b12cc3b1481d891e25846c2943f214e3e441c0827d0386453c2b484c113f623142f594591a7a47bc31b919101d646fc283865b0cda2074389909123be48228a7d0a704fa070c4b0943f1f221094247835f0de215b42c0847308e211ac9f9914f06ea0cc428393d507b2480c62791c11535480e5638b85108e21143eb87131286477e5c9920492872984537894314650f6652f8a97153228c41ec8a4ea29f453c1bb51c1adb22a3a667cccf2ded464654b96d91515429e07894369b0b258465ec4b3192346dc3b14c83a126313eae197211b0a32425bbcac70dfd2b66567836315b12496492922124c92666b8e8f4d068e2662568d3a709f90b8e96b82e306d62e4c568835100b22dda568c05915a10b8e37586a906d62e0461a8c4f18561ae4b7884a50a6e0734423881705c6429a354c36b15ad19fe6418cbd1932317460985a30d5219fa572cae51599454664a894318fd2c66b8e89871e9a0d2c4ccc9991631)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x487c90791ef19fe0f1c1ba8fdc878f177c1e784871bde0f1c99243cfa9d633441e3c03100fa077a1ddca1506a2279a1c2caed150a0d3c5d8434380f632f207bc0f706850d860a4836086cf05d4139c0f104e64a6a1b0c14f1ef90d0e3be8fb904e74daca0a425d9fe6065c7c6404184ba01044d1909084bb01042cc41c19c5e38ec72241098d1e13b206cc36924e5010608480410de203647ae8e4103820f1c46841c1896648dcb2c40d9a0c2042402088e32f4606cc06c811f1d421a9402c825c823f291c50e834313d9036606c80410775036608480410de21094ac285730ae21a1c34780d91eba519c03d896108e20d8472040d9808210942b9868f0d0e561408486f12c1a09cc17184250ae61a3c34388e30dce17ac2b885812b0a123c06c81c106ce0e5c1af811f20c10d9e2b984c1123205040b240d989ae291452f8a9713d6036450d86a505b20e121b0c799236509ce21285710ae62584239836082130d9c02082731eba1bc408483c7a31e1a1c347960c821301041398f5d06ce1bc4096812f005e00b40138109020e020c040807b0ae630c41e380c32bf635cc0ef4367808209cc7ae83670777425465443678de21094ac285730ae21a1c347946712c2194423888e484e70104471836720c209cc1c886e10e9509ce1b38ca90b02418402088e3137a34342b389fb0bd609cc22f84d71cea19641dd835f072e0adc164971d06e627f4935427393f632a42b388e30bba160483086f11cea09cc328845928ea239426c90ed07024092139c5eb0d0e57cc26b8e750cb20eec1af8397056e0b24139826b2e3a17345c9926a87771c1442488450fe21c4c5838a51146e14e45064367808210942b9857108e211cc472865112c20d86aa192ca845b1a9c02c41d986e20dac510404180821bc40ec906107220dfc3708313239208b47c8909928ee135c5e684cf296a07dc2e38b5f06a62c4a116c1d9195215a437880410d9a1b6434f837f20de0c4c370839120c208b41dd94b5066a0f0c33382ad242607ec23e85e2845b076465485690de2010436686d90d3e0dfc837856b07220f0c33384cf190e51dcb6a827c83b301040ec95c706ce0d848e48d3d04590b8e24f82e2845b05dc0bc8425091e1bc41c8837f0d9a1b6437094b5006612fcac18e730d3e160423984710fea0cd42359213093e18d42f183c30c6e08b21b3d1c91f210d860ec804120c20dfcbd1836720dd0766020842503b20f3c2b4836123921d8a1e7c56d0d3a01d21b0c17702f210942b4847108d6483c90f83cf074e00cc1bf94b483b301040ec91c91f2203c485382e3893a1fd20ecc04106fe1bc483783c3099e02743b2817a83672ad452240c5956a2b541a78b7e808301040d9839720de0b8c062817902ee52d492880331b5e076457883c3287e2cea0ecc3972632587ca8885ff02ca23fa062c2e3008206cc06286af20de0e5c65485690ad6418437895f506c2199c0ec83bb16760e8ca1f91c501060f9cab58b2887775e8c1b3c3bb06cd0b8e06281b320de0e5c654856b00820b8c92883d915e20f0c8db8b3a87870f0c28343d982f20e5c16682cb263216ecb0f8653120212aca88816524390f0e1b9907e877726ac5058351148d0d9e4ee836513b50b8e02080c5195241840d9839720de15a42b586f1083a0d84333836705c62cec1d18105238a514c1dd42e385c65e8a1b3d5f50de21d8c358810502f659bc04e865310f64cacab58eec86c32c64bc589868367031465485690b020104378838124a206cc1ba83311862424c82383670a0e0d8433582b913c6276c09a8fd686cf42645e6906086c327ac54b8a992a8a286a0d9c041018a32a41c0835f0ad215ac2c0906102ce1bc41bb95f50cce06cc0ec836106ce0e8c8e283c3287e020c84c85fb07cd0f0e3578f3f1f220444acc8073186210da1b0d7a306c229144f58a5f2cae2a5a0ecc6af2bea1bc43b18cff078604140bd966f013a21ec2de956b0dcd06ce65486670b0241840b381b303b20d9c1d191c528a60eec0888cb687771f0cb37845b0ca50e8ea3b809d2e223e421b3d1fd09fa1ffc35d88470fae4544b54835515a90766bd181d906c30d84130c6b90d76289a0ecca45151627ac4098a968367199c3b186b1020a1f0c0bd966f01460274329887b055e24ec2f091e30dcd03665188a4506ca2a62062c0c5072e109492880d90ada4c0c4fd83a312310366062839701ee010406c81b303b24d3c2dd961f0c9a51620ecc46b276211c4239856924a20adc24786f107b2076459d8105287e0eecb3741d98b020d9c1308c25038219c20d9c0c5072e010406c846b08e215a40d983d903b21106a888b3a883b2d0456841b382f205dc2dd94b50366194a0ecc0c5072e010423584710ad21604928836704c20f64742848f03b241821ecc6f10ec633fc0828beb088e59ba1b3d11d1f0241a4836850304bb29bc51d834b13c50366235847108e615a42c09251072e03dc15b95c7091e059c37891611b2a0b4c4d48af12c3e087c9ea91b7167634f46ef825d02f205dca5a85070066107448680d904c22f1483f426189fa0dc454c425d86ce22b44ab41c18c7618fc4f640c58702031492880412b8e109412e95830ada13044fd85fb0c0256c40e0837502f600a404e8dd88383103c212856d0d3a560c1bb81fd02f20ccc49181c10b7e) (ReplayFast.packedGroup 6 0x385c0c38f649cd304bc0968e6780f656fa72ece5d228a3eda732c38707263e4208dc0f1023504e636294c3134e04e272fc38306f6390272ac4b1027138ce72a8e3285ff3bf479782ff1e7925b64b6904c9cab061c7f14e3b896214ba717c14f02963d12705c0db01c63ba2594d05f1652418a701c59b12bd23961bd88e49bff1bccb234defa03e40c410190209bb3099c13d8634984f00cc4818c26920b14ac02a89049baf1a04343852c961b39a4586900896b708dc5ad82809b5f00dc01c8f109b33335466d82e91bf534562cd904490f7366443d81491df12cae68a8b2b22b20fdc8a441bd837a3f826d0cb9720b935ce6b9908307ea41da6b9c3f907e641e268ac3f91a292d6e9e391f505552b565ad8d72955343b4859434986922b545544d9d810604a26cad3ab219136167a78185202935ce69590529a833adc3358eca9a57052c78f4d1587e60fec8a64cff87de0fd48a34ccf968a47d49094b2b87ea0ff48a547df87f212643ef8b2a997b00dc01d8f58996f084cb1c4c918a96152404345c58bf61712641c049008e3a3a627c6a72cf131368038e6703063d124c3cdb31ef9231e77f8f690306387226cc4d9118e261a4b6c96d1e2d30a671a8d2b207d3096a9e857a89a314440c284d085cf345479582e71e7930368028f43030639920dec1851e2906de0db81bc97ef2974097942129be58325e2c6c50dbe533c467852e9757088c0ed4b979fda061478e4b9392ce41925a0c4530af92cc6a61942f0a5904e6097812d284204e2595c3f90a852ca62cd905c8767036c1d944f1896613c258dd1310a063f1258cd00b1e92060c7354b0d83063d1a584c15926292c0e7998e5503063ff203bc65100ed2be60ac956e839316240e496f0912f0a24a6e45838952160c44b4ae787da1d7a554c34d15512b7e85b8ade95bb4dcc4bc49f3a5f627cc86d4a05940a0d4ca444ad7aaba077a1a4cad506922e0256ac34f068a0d4c56b49fd83ca2692282c9fd10ba0d4c55c43c18d5e17fc1e040c989fe14147e040c7818e5b6c0644ad18052009c454812c956b1d6c193906e953f1af43608c0c950f1b040474a3f8cca1122515c0ad0e1127f65e0834f15fd279e33282b084b318fc15c822f04b12756ad8848486930d141a48ab68bfb1a3c27941f383e617f4ae849bf85020d724ded129224e14047de49bb86ca1aec16d834d0a7f2cc429f97449057194441549ab869a2de2454c64d115126a68db89b4934b198cae845e7896a179a459c2d911651d8e3468762933f17ac61947cd8d4a1f324ccc6a70d462eaa2b7c05f0add25d636186af1651259e7fa81851e49258e3798f36928707cca3945d3878a174a06cd17d01b124ee946883f117524be7f38a9f1c6d240678b8e3303063f8a47fd0631376390a47dc54f0a9a23fa478d10f11e23f3a04dd305286e030c04d91a48e63011c39848f185f6437a14bc293052e431236ec6dd21d123a68018f410306398a303c8df1e09108e72f8f3b03064002209d109225e3f1c80691251cda3d2c0a38412841f108c10790ab0416439a1d2cc4b0c0e0e92472c33f06b9234629995ee91973f940cc8f7e84bb097483848c98a0213fc7c243a387463f9c0d28f64913b3aec0ce8fe4819b022c066487b9b323c7a2eec035042209442ee481d8d0a1a64bbe80048e8f1d1c78d420f8426083a409c00507523502401c247014d1ee648885728f33401488d81971f7d1df601b80351c151d8e342869b0d3225d23a5c22103b5109e2138ef11f9a065480b4427884e3ab40cb8e988e8f39fc0cd8f068e4f3fbc83681971f1119c633887271f9606547774727832e066c74b45f98bf217640cb8e9a8e23321c11b94da8bbb038c2ee849125591b7688c90ad1b42398a368c2111195178e06f82110bc5097e12f8eb88cff41b47f7819b1d8919c6755901503423dba2fcc19b0bb1178e1288727100517860cd8ff08bbb038c10892008bb33bcc80c81951f9d159e80e8fdb032e3a3226cd13f216a446c73785b5227111a687a8eeb051e435a22fc04b008e3b521ddc28d040a53720e0c6dd0da106d601a81c103690e8e0cc819f1f010d0e5cb85371741097e7f1819b209d01066af8469136e01041a1845f08d20eec0bc81772b0600cc21282dd24a24c0c9a783a304be3e44a9795e688d30d0c848443791ae179c01943c78de60dd4164934f072e09f47cf8f97190e5b521ddd635136d0e8e543859514cd08d611a8468868701041a183bb078e0e8a1ddc59900820d0c1e383bb0de216044de8d0d28ee159c2408e4111ca2a145438a67147e296431b86b906d6505a1e3c8e30b310eee1a185991a1a13040a092ca868701041a19061070b0e141dd8a84870b0e141a9835515610e8e830843707460d541a68ad287472bb41a48c4686871364466859928ee15ac240925100820e8c90785d91f2205dc096809d06860f1c16480d4874723341d18a67145604d422c8fc289b3494402084d908bd17665428a8714562a0c53f85d78d465bf226cd0610b9a0dd426c45cda1fa41ba26cc49d02ce13641a98b9b17662c345b585bf8cc21d6226ccc8b17fe04d47c5449d950a2a1c5158a1515061a9cb7e445f8082418422cd09d1bae42741a6835316f5113e32791a0886f2a143a389e687b3267c624837117950f3e22392f6878f05dc13e8f97118a)) (q (ReplayFast.packedGroup 6 0x344c02485490986309427c85032b6235622a4c6850d1a1a4c5fb409589b202dc00594fd103a0254a7244d989b2056c8db85488a97534c3b1951710e5003680780050b5600322a4cd352a1e002c00283a90c5a1a6c2d586e12f220e1c19e8d4f14820c641bf8d5289b31b846b38d5d19fa002c44642c78a4604fa101cd5b01c635220c0cd450406351a0a8c0a70016001401d8719252e4a8c6f3958f19cd03166c6977f041635b2060cf4b1ab9029e00283f307ea379a04ac005075253e2005c00b012a05849798623001602541ca86df014e00141d4862d0d3616ac2d88bd519c20e0c0ef80e701da517419b82b119b20d24062815109b1029e1c680958016060405380951e0a1d247a040959abe03046b1800b003626dc04a80c1213e029c2d685af0016006c62586230c561a4c30d848d009e46bc7a2835d07160dec3888ed88183025484f800b0036170204ac5ad0016006c053840d0c4643bc2458027012a45dcaa4828a814f002c06080a7000a0ea4315861b08ba2d746af40a7814e030600283a90baa547c005803b0c5a186c060801b0a92152c7828f411a46002476e952f01ca516c5da8289058e092410091d92af234641108f2f1a96537467d91f281830304629800a8183002c00283a90ef603042a3801b1e8256e48618d9f1df11dee00283a90c56186c6af909f08ba42ea060c00b000a0ea431580c1012e215c2e080c19ab63d0400586e3000a0ea42ea951f0d0a3b74a97945b2afe03041448249085a35240718e3f057e1dec3df95370935215e7d388c32345175636f800a830350bc6af40a7801600141d4942f218655fc76e400b801633241c9800b8302188c2d685b10b5e27e400581050522029c05b885702c6103c03780330baa530ca8045b5800a00ec1fa8f4b27ed029e0c091c9001500366a28d4f19a616d46b3400b801627e40c0868d0c561a64316869b0d0a58ec6ae8d5f1e7e15f402f881309860e1c05b816304020874621800d014e11bc29494bc988700141fa868d0d3216b42d7852d00123464ad88d251849002e4fc81810c4618ac005829129b2534a005c9f90302310c05b800b0872357a005c00b0d1a188c31586990b5a16bc29695b10905310e34d86850d3227e4346963b1abe0fa41c389f92a2e18b434d833d0d0a1a64346963b140234d24fccc43016e06044fc94d1236d310e0c091c913f13096002803b1e864fda3b1c1050d26534c79987750ec527e661280b713f23cfca7e862d0d36186c1c58bc5850223924fccc43184a02dc0c094d12ed61a3434c862d0d2616ac30d85ad0d0a53f4a618bf70252009c8d9884313f2089c91b8bc50b31310e612837b016e0604a618d172a5e0a2a21cc44d087130966af8c25070e3cfa612c1810d1a1a6434985ab0c360e441c394c3184a516c14541818302310c664c9bf016d310e1c98180937f16ac2d6925717aa180a0c0cd5f19923c1434686850302342c621881d0af64df4316861b0f16058ca7082231e8a26fa621ccc9103a00141d4862b0c36310a664cd0b0302207434686990d361a4c2d685af0d0a2d64691852d2a3256c497586e700fe3322685c181103a1a3434c869b0d0a58ec2bd8d5e999318b4a878387072255e20c0cd5f103a06045ac95b9213d060640e95b9103a15ec2cb85ad0b5e3d5c05b95b115aa00146ad83f31e82427c664952f28b60304144824904ea35240718e47000a00ec15f94dd0eee013400381811b5635dca3f8d0a9eaf0e1c7a04f4b829e352a6c6d77f1b193d1631585b10b5e05e44914f438292344a68cc04b009234627a0cd4f1a6a061467e4f3f9a9e334c0c38d3486fb0df419b4f3b82161f0a573c0dd15cd3cce010806d025537ce73f81891be538b601a8e2c9e5f352c0a38d1299ff0fe467f4f2b806a36224c8c6290c6218844c84f0d9e1a413a792c4e9088a15fa588c55d16213be600283a92b32571c86146978d221a5a73cc8670cd639e26d9cef905ee36ca77ccef91f0113ae09784eb262937e66fc8f1f830e391278bd5cf207d3c567cb827d1f3e483c0ef4dbd88a236f2719ce3320993c460a3814f1f113c367be81971fc53c268718f7a9d733f8c75c81951ef93c166698d4f031233f277fc0a50ad605f26ffd0410cd641ca21ec44b087a37fa728d05b1ca23dfa77ed04f1df30bec81b4eef8f2615847c84369858a0da45024eed9dda3032704ce0921e53bb6581866b218d36a67738fbb032a400a4c5c1951bf90da61b4971d06a6262a0dec1bd207d30561fd83f91b510d861b08c1520a538e601d80351c713ba6108820b21453b2e2d686f1084a502a734c07d01025412063c0c7246e39a2762c1050f853aae07991f69a6334c482f45fd8d0217f246bc8d71d1939be13e969d0505341e328849f1cde57c25a8cd0704fa1c4406a8b5101413a860dc921503c53826786912a8dbb1c44a5d44239c12108a062c617018a1b72675c3e519d53a6e2f08ec69d2f0dec43e4e95870221f2749ce5f20b1309698d9539005a041c34f94d71fa52d065a08c249ceb1b1473a44e789ce258a739c23b26d509e673982791f760bec86a4e8d878a1acc2794b5ba9962d6a04dc07b013539d64d390750a59395610a8e94966339545984e278a5e177c2764e099c12061c0c48f089c1338240c28e269ce709e417b82f51f3939be27496449cdb) (q (ReplayFast.packedGroup 6 0x20a6002956e85e700141794477800a11da219c00508652076002956c8a3f001428f4813800a51e23dcc00528ed1e2e002947c8ef700149e246db800a1b6a3b1c0052829028600280a08e9300144144743800a47aa3a0c005243d144e00285128c6b001431a469f800a1a7a397c23b281d1c7e4f79185143d1b4e0b796908d3719646d3469987360f5a2e0c16f0b811a4e32c865d197d1a3631d8647149d19ce33992048d0b06947be4309aafe0c220eec3bd03b919be01580310852234a320c1a51efd0f361e689b48c5b394c592462b884a5802311c3712935186e0b795f7187d17e67718ed105f63a422f8cdf713ba0d1c4ec4309861221f22f7c13524a23e322eec6592e1622ea2eac6890d222cc496a45c18b2632aa2dac0050de64c522d8d5ed21190f361e688fe8b5f39e46e74493a0ba124c7b345ad87020dec7188f670cd6339482e45ab8426537221cc7931eaa3d6c1c584388a971094b134549936a41ac1c58dfe89b319ac0de44938cd638c221cc66b23f504b6096951109824cda1d1c45506f624da12ec3a304b90f360d38df31d750f1e1e383cd033e069c74f43cd878e3fcc0cd8ec8878f41c42f88fe6876f10948ca82dd07990c368ee830c875700142b189d086333334524430d9d962752184c13f2c1e0502160c1670bf10a463dc9262851704448bf4217817e341a101c35b078d030610880c083e7162c9c341b3829e34aa0c0c6b9153d058e35883b682a319940f9413da43648fc93241258cca2502062c68f0da50306183913c81772cec7ae40b78d223932053c36b13990256036806b036102262b092c8801b0e0c19b400b8b2e15f2004c4f90e3d00160448009001a002c035801f00e200141d4862d0c360e341ca80c11112070c42140898016013c76e80a6801b029c005805500a6008402880090b5616b4a3886e30dbe0e340118d0311da23d44708b3d123e2702005c00b0012342404a800b016e058c04092f30011002e0048395014e02ec006861b0012002c316869b0dbe02242a688c307060cdc06282831b8e37c40d940c5800a0ea48618e692b8902ee0538009000a0ea4315861b0176138c3a0857e8177003405380090dbe1b8c0b08005075218ac30d85ef0012002c2d585b101760c3468140a7812a02dc4df8008812b0e4c0044089800a0ea486180a6801b0e34004cd5f001250bc044800d2602025468182b700161d0c2d585ad142e286450e94e714361974bb440c18016188c31685ab0b5a4b7443a888710be21e442986a30ffa21fa006cd5f0182031422680950c5a186c14180090dbe16c42d581e10019031606080950012002c00283a90b5616b42d885af0d0a080c40981250986138ca9e8c4b01121b7c70380c51a0607840118e4f0f2e0b0407d8ed2824b002404480950dbe002c2d585ad2a6e2a5c5488a8b14be0e5c352864106be491c3a14115adf62a4a062c00b29ce359a060c0c11abd029e00580a68183002404a80c1081a16ac2d880c503c251347da40c58182002404a86df081a35f400640c180122d740048005075202542d585b10afe54f42a780c103c2077c7da807d286e5424abf8027027a0a2a060c0090dbe1b8c04a800b1a0602ee5068a1b142a539c2488dea812b02546af40a79be200142d58a5f15160eac5274095812a50bc00440958716002436f85ad0b5e025400d8c4b081a123c00586230c56029c06085810b1e02eca418577131d030629a800b0e8616ac06085ad24f62a245408a6b1526167435c86a326b90306422884b0e261c542ce964c814f002404a86df081a00141d4862d0b56186ca2682811ad502561c580a70c460254316837b0176085c156800b0786354a05dc00507521a3434c86930b561a1470840a7814e002400d85c118a5029e34d80890c5a2394004801b001618ac34c80a7098602ec2ba858f1b6235ec0928d0e81770024316861b0502006c05d957f246e166205dcedd0011029e316861b0502188c3158693215e15fc9948114812b1b7c00440898dc600266af809509b202dc004808902c602048db408989b202540048291020a02dc2f580c1001600141d4862b0b56186c2a5845d1baa42ec2bf9517098617545268151011100266af84d9016e18b434d861b012a031419e80090f1610e41418d4f09b202dc3c5848f0bd6002c2d585ad298606cca808e85072e0d7c5998742801318b434d80c5067a136405b800b000a0ea431585ab0c3616c41848cc3080a15246a7800908ba334c053973d0702354c6ad8d352f0210c418c8b74814f334c00280a7049235746ad8d351ab202ec046839b0e521cbc3d285372b11002626c80b70d0a1a341848cc3080a025434985ab0b62124c5fb94c309860024a838d7f1aba06046ac8d130a0616d22a4c4d90a920c222eaca7f2db22a122a4c0b7056e17ac00585ab0b5a29fc5408a830c72195c33796a515090c26053862d018a136406080b7001616ac30d85b10612353c2a4828319a65cf46ad8d4b2f023514bc48d49112217722a4c0950a92516ca61828a8a93136406280b70c5a186ca7e827e8613031426c800b0b5616b453f8a81072e2a141af83090e85031626c80b70c5a1a6c30d94fd018a1e2c21c8bc4818b0e2c0624151841a36b2044c00b10e221cc0a8808911a903160538203012a136405b94fd018a16b42d794c31aba) (ReplayFast.packedGroup 6 0x7c4814089803e23e2043c01f11d501c600f88e680df007c471406d803e237a035c01f11b9015600f88d880a7007c4694033803e00ca028c01f010d013e00f87f4808b011472d8efc808b261c7c040238afa1d242bf4021a0923454821401f80da01ac0d8804f00a2007c01084cd01123a52010c01f00aa1bcc428806b00a6013c037847108ce4bc407b888902564c9c169401f80aa1bcc428806d00d601bc03880952a3655c47398651023601c4036806b00de0254ab8805506b6546c3289561085a06c442880450042007c0278051099a2d243ba95a91a0e21f487c90bd10b24b341f6837f0252008c102803b0736377c2d98c68812b01b404a806b03620084027805101861334044887d06f604a43c9408981122142061c06d00d606c44288021009e014409580c310f904ae978842d00d62144233847100aa1bcc0368095036200840278051079e341c42a844b088a18d496683250f2604ac26185772aaa13e42cc4855879e397c04a43cf80d6214403681b10042030e96485610252217a02ac06d0042025403581b1003e05ec027805110fa21441bd886501861e4c09580710942015442a8599079e0dda42cc06d00d606c442c486580da025403581b1009e0144010801f02f621f4428886506f621a43c9812b0aee21542cc48698042007c0bd805100da01ac0d8804f10fa0ddc027886500e2513402a912090cb01b403581b1009e0144010801f02f64b2a08dc4710235217e04a8021003e1d6c0bd8095009e01443ad8f91064e1732428c85117ba01b4035804f00a206c497888b125924c14799886521de217a428c05500a2214429588690b2a162c4d0486992d216344be486580a2013caf3485190ca21a4982806d00e221442a8486980da01ac010801f009e01440be81b1116121960358055009e01c4b98486383423dca42fc0950042007c0bd804f00a223fc19394a090b3014c02780510c151bfe8cd86fe8c173de475a81951fbd0f3e21291c4812b025444342b3a486166204ac86d111621fc32c806b00a60144038809506be1c14422871305660f3c964885f10e6315c434837f260a2194250849116790f3e0278051070622c2159c0950c1621fc445865910da0d7c38288450e26315c43486f300da21542cc842510b215841998331188613341e787490d960aca42cc06d00d606c4439887f009e0144038923710ca128424890bc8c17222c43f865910da02541af8705108a218c3058858812b0254436c88b0b1a21ca04ac04f00a221b404a94a090db01b403581b11116013c028887d02ce4b2442f85970dca21b2683c055009e014476049718d7e25c2681c4b90de21b144a74d01822245b40bd465f8dbe4f9a182c65f060908e632882390c6933f61f293b0927708c41a5893b0635160e360858299f71dccb0c4ce7816e1d22182c6bf03d60c12672c6ad2c6d3366330962c99a74edc4e64ccd80825b7c69e4ccb8b1a49ea51fc375147e4c62664c19f03323eea661c6670e0d200e0bc880298f705b44e44c79a3ca18b263bd4c310f90b967e881951de9026604c82e498c7027c4134c6181ce47da5dbc4b11c4d2cee4b18bb6888f22c4a6184468a332cec28c932898bf1ee413e4c5397aa3c52625c4671a0211c431a4221a63608840168eda82131a040844c4380d601c425084cc98630fe40a7871a984b006c8d14be1891651340138d9c9283250435895b8942b28542c68a1e8e2309f47cb8f9f0e212f7e20789c48f3b042c60546158062146a14cd11505d23d7a117c22f05720a62307c663248618d491e915e82e30d9435d83230fda4d0c30a860f0f3a05c25e9c6bb2d712f16965832720c116462c88a4a976b0d2458c4b918dee4d4447f4b8780365baa5aeca07297e1b9a59ecfd922260bec870411f8692047a59dc813240d2cce990961e928315844a086c50b3129664098140914b31e452c8c7b172231dc452883322ce188c5ef4b258d8a224258dc5372919292e5c38c6318c2292c58d938d1066459c9f08bd29637163462f436f86de1aecb27467b8b1a0dac1a3867b0c1620cc422918096131b1435884b10d3d1f563ea850c8f071a9c1a3853905b21e0a2f8c84727c108f611e8be0823f17c408f44479e4639fc0ce8f068877111c21d8634960301f49924af9ac6629240b78c40953f149c24286631895086e10d95c09523237cb898032937b450489d84c91ea503264de80c916352a168b38a838c4648a45134a81936a29fe32088fe887b199c03c4005800a10f208dc005023529360028ea089d7001427549f9800a59024c8c005132127760028dd889cf001427349d9800a2be24eac00516112746002931492c700144b141c1800a07021e7c005079d03de00280f6939b00146184273800a09ca1b3c00506cd270600294a4937f0014b37498f800a42e24a0c00523a5247e00289d0854f0014153455b800a156a47ac00528f505d6002817484c7001413148ed800a3cda2ddc0050b7523860028cca91ab00146c348c3800a2c0221ac0050869224e00288928a4b00142924277800a09da402c00510091d9600287649037001440d4443800a110a413c005104d229e00288a6826f001409b4891800a581a446c0052dc12226002924090f3001485f4875800a471a438c00528e9215e002927690a70014ac04099800a0262421c0052ab1)))) (q (q (ReplayFast.packedGroup 6 0x3dac0a48ea72a4a38a47558fff01ae088480889d90d86470c7fd8511040a1cc2134d1f701ce50bc213422187da38a401a80490292254c28187db05fa32dc3ef87b50416406c2168aa107a63fe41cc946c82b7019407c815b01da17643dc838d1b5246ec22c415b80163c2c07c85250939019607c925717aa002c2ec94c3281a054c605888d036216cc25e86b101ce019402f901681f33f9c005c5d9093a002c184892f29860a8c43e830f1ca23e0471b8049006a41bc28e84650d2e03e4827953914ba056c3b584c309ba13a44e887272636070411086c302924a5c0169073297e474207cc5d906121274005892f0546530c43e8e3720de1a5c232830f1ca2147401a8f81009203e40b6814704d2409c10683890e3a1f843e3827120822da444b8f8110fa035423e802720d24e544a9872684e321f423990eb053a201423e889504e2126419f80b315a50a76411829d0c2d1a5e070847320d509a67c081471c6e00d443e849d125e50bc39385450d2e037c05790412dc609a46d98ac48d2f119402482fd0a0611f483445458422081c82096e3206d147671b80351f02012443e849d125e176434486910d3a14740a1815b17ee11cc82784c30d2e43ac39383f90a8a1f8407092690712084474e904087133e049e99026861f061c71b40f9893a002c184892f00f647a415185d907120c3c07c812e8c2f36cc5e5430fa3d2147207cc59909661a7c36685990966130c49794c310fa03ac87580e900fa413c84a847d01f2120427187271e2215143f18791139a4f5472c81fd1b660c3a28ec69113a10e268f486c513a10c2600585d9093a0c24a61940d02a6302c44681b1097a1ac407380650c2e017c8a14309893a0c2407391f703625a2c670851d0286201c2398de10f9201244c78e0d1cc239c401b818507f223a41c48e570422038c4c590d2931f012401a8187030603844748f4f1e7a0e241fc8f3525b208444c5c13505f91f2678081831c3d0c2624e8309030e0e346d443099316387a005c49d02da17643dc873706122f5492b80ed0b66054c0b4800b0f9246ec6d48c2f1796061409a8f008f930e34184c5d90f721cdc24e83c710fa41bc485800b2d3e4fbc09f814120b60c2403d80272372106c22b898f0c520cfc4cb8b7a8e6f530ca92887c8c2f067474181831bf9176637986f1140114967148189272d14760cc8f011a42060c3dc8e1e8547530c12e91f701ce05a62ec8019803206740cc8e9080333a9c0d18f6a80170064032816910fa145433f8747001622942648e9b0afe114c7f4819b1d7d002e43e85150a3a1ac44479499001505a624e801900ca21f428a867f09f241bc485905b0e8e11947f38d55029a150c0b487dd0e6e0a8c26186b11612048c29296eb1fd6265a151c8a50afe1324229906680cb006443e8515093a1e4c497802f07160e1c15583d916b65cec12088e513ce281cb0f402f805e0dc41b68b56805f2c7c1b98c0080330e340328019084e165c2bd401980ca495c5ea849d2576249c07680f3054615ec2bf802f0abe00646ca845d0ca211644748b030c2e479457742a3a6fe2d3c586819b1c560624787402fa4ae054c032857b05461abc1e5802f18150a8e378888c80cb495c5ea86b1111e01942918153124e2c844464065898613e42a3867100ca1f843e486c51c760e54235862f0b92038c1fc82a3001528065008d3e94cf530c4474a578d621bcc36284b11612151c447933d126e16d4a61931b078a0efc0408ceb0c06587a51fc179003d19ce41d88490ce64992277cbc709dd28ee3a1931a934319344994987a7ce2a4a4beca7114da299c4b4ca6f12d2278c54188450e264614508496994de25a452586510c7625f451d88891266289c54186630a0e21244228a6b10121c4ca9492c5101629a42f592fb14a925f633d8a1092d31634542894389221fcc2d04937896e0b7c34f49338836229a495c5930b1a326a494c3cd14e5248e1ba824112851f06b38836b0f8123f659b8b39165e2cd447e8983108a1c4c38b850692435bd462b47f582f21fd248ccec7034e4242488c2d918f5237e0c2906281b3036446f490f823a3c3a210cc630841242e7f381851e35242617987c2920f198cb764299853244c2481d0490b36410a47dcf1d0b363c8a47cd05320a2166c82b42a781d60a9a475d3db0cfa0dac9c8483598e62e3c52b835318ea23ac4199167106a2292475cc73117631c2473c3f907fa454a46ac6290c4203ac05041578036055c46a48e386ea0b2426788e18f721c4246fc6612e09204e409813a91bb1bc4ac1957b260612cc34f80a5003d009691b8179004a007e00f8d0091b3007c66648d7803e28fa11ec01f0479234e00f8a908cdf007c33743a3803e0e8a3e8c01f0fa1224e00f88d69117007c6484887803e309a43fc01f11f5181e00f86068ba7007c2e94291803e0a42439c01f2d2d10de00f84368f2f007c3cb42e3803e0b8a020c01f0081006600f80188b77007c2dd486f803e2382436c01f112520ae00f882a848b007c1224449803e1122434c01f2b89219600f886e8453007c114485f803e24da42cc01f1265115600f845490ab007c4954851803e24a23fac01f124516ce00f955a899b007c4904467803e24621e7c01f12210e6e00f890e864b007c485412b803e242207bc01f2439030e00f8906812b) (ReplayFast.packedGroup 6 0x36ec00a8dc30812052403e82010e3201341fd8dcc80d300541ce8dc280cf003c6dd80151b86019c682803702c237040218d1d009205242d285a3050e337407086e30dbe01a46d2406789ca515200ac00f1b76010c68e8d4d002a03f40808d051a7234cc6e240159a9a010c68e80dd1b8235340558d39001e36ec5018dc5002a166c6e492ed0b76114485d40159b823534049814901fe341466387b919ba038407d80431a3a01242d485a70206130c03380150fbe02b424e406787f2003c6dd80431a3a1efc3d5849900ce10b4ac98dbe820703841fc85a90b4e14f4a14830b14561f6a055c0431a3a065c05540ff801e36ec0218d1d1b8a34cc69c819518c233c207dc0431a3a331c01b80351a0a33743dc8cf1032a5b7c69c40939a9a010c68e809301bb33c40d080ab870636d2049c0431a3a14046e480431a3a140c23e8dbe80cf169c2d2850307ad003e00780671b86168c2d383f50762371426183af085a15fa033c00f0b4e168c0498dc1081a353403383af085a364a033c0931b8210346a6816101ea014410080671a0a0fdc1f580ab1b9a36fc3b487d12a761d746d281d31add024e00785a70b460fcc1d7843119ba0e746a640699b9a08541c740679a9a168c2d3800f00ce37341fb83b109860ebc216815d1e4e515466e84311b8237142bc822080cf003c2d385a300ce0ec4261942080cf10440ae85a90b46019c1f983eb1b8236fc2338d8f1a9a02ac07a876900a254ec3ae8d6f03a20924127829f19b9003e0078d4c809b010c68e85a90b4a057411489c51b4a07c46c0400f8f621db401d80ab009a130c0078dc3099234140ac943f01fe34e2007c7b10eda02ac3d687290f4600ec0218d1d009205240498dc1001e035c07980e701da01a46c78cf119ba056c10594cd1b0235bc12494ba801f024c6e081610f621db405587a90f6a00ec2d385a5001e0f546df400f8f461ec40218d1d009205242d285a30806003c100806901ba038c6788d8f14b630446e6409382c21ec43b680ab009a130c3d487b50f4e010c68e85a50b4603d4206805115ea080427c85f7241637346df87d1138a024a055c0431a3a16941fa83f307ee0fac6e18dc11b9a36fc0b080f517be1f44049d53b1b02369481c8d6e809b1e8c39f87670f8a1ea43da803b0086347402485a90b4e16940268d0501fa0eb4384809319ba022c05680ab19e2039c1ea8dbf08fa11bc6e48dc10932166c6708dc2812701343d1873f0086347468283ad0b4e00ec3d480490b5203f43848fad012634e40a48cc70f72176c678828702be36941758d6f04d6363c10880db00d1024e6828043198e059c0c1809319ba4364678404d8f5200ec0218d1d0092331c2d485a7296603ec0828709009a34e207fc7a9008634740248cc70b52169c0808709009b024c0468cf10f723372021cd4d0086341408194b2808735340e08dc902a6010c6dd81490b4a503427c804d0f6e1f749058dbf0a2e370c1fa84c90a7a166c9798dc0809b35343ce8d3901fe010c6dd803b0b52169c2d18767053a370c28b8dbf009a0fac38583af012602342168cf10ff633720e0cd4d02a6010c6dd85a5058e530ca0688211b7e341427c8dc307de1a64aa98268810f10cc90340439a9a081469c94c31a0a021c6c78cc702a65034605802d021a07bc6e681c1043e36943b0851b0e7635bc021828719b907bea0684f902a60864a618d05006e021c6c781ef1b82038c2d385a50b46084c1fd866b041217d46e1880d0b361ed46e483d7058e36fa10cd4c303de37040438d8f0b4a168c6a6940d1816043410c87f90ec2087c6e6821307f619ac2fa421f805a341466381c11b4a08440e9851b1add08666a68c0b021a009c016940d040a34e4a618d05198e1cec10c8dcd0382369428d8d6f00863374ad58dc4838312f40e042198fc23534a0684f92986341401b80871b1e07bc6e080e30292084c1fd82090a86370a102c79d1a9907be6a6840717aa249a043c0871b8a11145f540879a9a0e446d281ef1b86102443280870432373472a821f1ade4ca401c85a50b4608141048c110f7907be0798153072236946e081490b5216941fc82a31bd201446c08201044e087c0258dcd1ade09c401c880d0fca1e9c03487230f9603740f78cdd19e20a24a9642a387f2054c2d385a508160ffc6e68dbf04e25684406429d87ea09a20e9c5a90b460bac0e9429b844e03da138c5a50b4608541fe85f684d3169c2d184c90761088620685508433086404342098a2e36fc0268149040a0fc438742058b4e169427c85171b7e0fc41eb415b840a08246c788651b9905266a683931b4a052c0a38d0529863472094cf531e02068c74140b1a23e3eec0d18ee680cb002c46681052986019405880f91c6e1dd483740f9a0e23e0471b81a30f723af2058c0652986002c082849d006a3e0402480f902b655dc838846520da068c0a485011d7a150c04e87e102fa05ec09482fd12aa035c07080b11b464c94835829b10ae11bc225852b149504a609491c9209d04a60948211040e52d46d18cf7206d056e032906e81f3002c03280f920dd04a61068545204d03e60828eff015223342b094332b7242ec58884e9128204a4625845d0ca20e1482d4065adbe002e2ec80f902b6002c36289d88017176407c815b0016019413491f701ce03d42e4867107f2)) (q (ReplayFast.packedGroup 6 0x55945244125832208bc24e8125063e0e3c9e0830f12f10c7e1c7849d024a08bc0c88649061e161435d81550d4e016c545430f8d460dc45e94191845e1aec092830f0aee28f44f286f3063e16042c7838f0a8e2c2453a85d50322055218fc577063e46741d6c35102a90c7e32c8a78845f15dc514849d024a1614117831f0de60e3c51686a326e645c44198a2722ce2c2493d82dd2ca228ba18fc30f144108be1878a21093a16140928933071e11445168a310d46016c35b8261145e12c42a3953d298633aa092c30f148e08bc12089ed0aee29ec24e83ad1296211c3c3884925621bcc3588a9706ea055451986bb05ae0c7c5378b090a8e0b744548a8d27c625cc2f58a93024a5baa117c9ed0aee29ec24e83ad129621242838661075e29bc99a860914661dcc1d88a930d86198c1178a968763586454b43af861e27b41d68a470aee29ec24e894b1092202495886f3085a130c27c8b0914660b740aa88a9151a45d49f185eb2aaa25c44c343ad86e228ca18fc6eb0952205c4d08a8c861f0c3c18f8a328733252c422879506461fb4475431f861e0d9424e857714f616148cc88450f2a0c8c3f69392861f12742bb830f06ca0c7c1a589e512962114389838f15b90c7e1b282db0d7614fa187c49d0aee181451441f1a4f628ba0aac31f061e15ec1cc8507143a07c45058a1f063e284c24e858502aa2844254830f0d724d6441993730afa268450b4399943e0c7c509849d0b0a055450884a90d724d644198661266a475420a8849141a202450e9373142e4d8c97d8a190bd64b1450441f1943e0c7c5098155142212a49ed4155893a0c7c5098a1f02aa282c3028a1c82ab127450f831f1426161450e81550cea19e402d8a1a82ab07c4187831f0afa227c50e86f302aa127450f8a130b0a1b143588b09043e0b5416e8a0900661aec1b8939d1132059c50b82a7071f4d8c01441f1863e15ec1874155863e0c3c2bd849d143e0c7c50985850962087450c927b1092211440492390f2a269c3b885470d620f4440f85eb2dd605540f888eb14150e2653389a6861f287450f831f1426286c24e85850cb218ec09e8a0d0ce61fc418786a50d46283c4f98a16861f0c7c5098a1f0b0a0c3a18fca1d143e0e248c18a11143648a48b3849d063e0e3c506431f8712109450d849d063e283c98195850d6212cc50f9183142248a442492b10c761964378830b0612024450b834111b2529c27a83a90e5616dc50c85eb0d86198cb1082f3063611ac3e18fc9023d0e2650d849d063e283c2bb8a0d0712459c1c7ca1f0b1a250a1c4c49d143e5bc450896831432285493d431f943a18ec50f880b109e20cc50891672d06332c50c431b804a1d22187d1cb00b50c2620f83088617107c3518a170613174c2a7930e85ff41b47c0850320d1025604a852e85f30f6400542f5a2ca3dea173d0df21f60a3c77942d3897e0e9a163c31b25160c7c16c816d14110aa617c8181158e2fc2153c651084108ce282823285470d943d7429f9216416a14ecab51f210a1e46689be84031204100427180d61fd204cc879013105c62c2817084d700c4483426987de239a113c63111a908861658922843f1bcc49b421d8cbe4af210cd3e7248608741f2865f0cc6123415481f70d8e4a5403d9540842b00e4209420b9f3e2d42104c0df0da1012e02583ba840b0d143a6420181d2156a062c6b10189015602a886c83e31bcc44641efa09a3dfc17d903483bb15342a7805083a70dcc5918353131107465108a09068e28ca0adc79d02b507067a6862c821b0434a64418385fe060c79882fb1e01060e17b82f51df502b672e80ac82bf1a2444d415b86720b7c605414985ce2602081cc791b51040607f8fc52016065c88f40ff9992400c0d28f6881fb06940d38e8e815705fcb3a88750bb5024e0218d431ac233e41c1819b1ba5010e04987b90086024ca2d80fd283e1ee43788d431ba602ac57c40fd81261ee41c18d608127024c63080fb8126530c74940f188ea0a9a06ec16f02da30f2056d0dd1cba3f3417d910c815705bc0b683711791024e3ad8093071a2c347d081871c25024e7878e2b022e02a40c48b0d071a1d6a034c01f269d013607692ba80870e346b04029a5f6013435983c500521a5466b4029812601ec02680430aee193435983c529524bec12a841b037222a488194bb149a00a432a866723660b4ca9e854f2c8a26dc7468c4b108601a4a9f86f7071a51a45da40698946141c4db806902ce2394a34811f08d1024e02680430aee193435983c529524bec033964528b65694a9e95b10b321212034c069106602345bb88452472155c53d89e5230a284a046c71f153501a692d91670aae2ddc53e4067881e127c028404d8086193435983c529524bec026840f093e01440ac80670de60d7408f8d5080cf095497d910309ba2732026c3c504aa193435994a92c8a23bc03d8ad12365010e32683c50836118493680f1236600a4b15401580620772007cdc5002a35340078dbb080e11146c940159a9a003c6dd80151b8610246e080431a3a01240a485a90b4e05840338d39020201a466e803501c2023438587090e6a1c940498cf101ce0144100804d0e3234141f695b5286235a46df40938086065468e404d8b4e16a40218d1d00ce34e4080806919ba00d4024808d0e161da46e080e1001e) (q (ReplayFast.packedGroup 6 0x824111851b0bfe195448685b308da050c0be8219093a22940178129137a04744ca81b517662dac3e696fc8433086465e8321137a26c41e1835705320d4c29b82fd17dd0d5e4c48ba3177e24845e0432186422d9c5c6875917310c8614c82fd09fa2f8c5ed8be50fd20d4c51242fd830609e473b82e907f2434487283b31dc908662c5858d174629c46378c99023a20b203fc383067501d61ce800d80ea003411d8ea90af9003603f8075001a27fc13e86f32aba535c78a839701021b5c365835f13a20a745398155043244ca03fc383296a314a03ac23b1d523e7c4ff827d00ea0ebc2b6407588aa27fc13e807506624edcb6a969280eb003411d8ea90d96008a006c9ff04fa01d4006823b1d523e7c4ff827d0de60d5c17e8331070601fc928810b02762c24040832115ad0bf613e94b505fa4de21abc27d047651a419e82fd9e2a088cb0f41b5974216545e0400d847606d417e83572c3e00321abc27d13fe08ec17e96d506f90bf60da823b1d520eec4fd961f067a0bf4362852d0216360a17ecf97036a09f44ff83bb23de574411d961f067a3aa47cf8203235e123420083e70762128203ad6d500e908667b082e9222d082611186f319a506d64ff827d0446103c11d86031d523e7c9db83371b261b0c0118219008101fe1cb833104763aa47cf89ff04fa01fc11186c900460104295840526ce180a03fc20304fa27fc8f78f972ba227ec0da85b11f3e3e5c992807f00fa120c78a80312ad614b41f341b5847609f44ff91ef1d0209247cb8f9f1d52080c1ab8d1b2ba2376c1b0839706be0fac0da820907ca3ec428082fc836b08ec13e89ff23de080c1cb8f972ba209247cf8ea906ae0fac7408d1b1bb60cc41b08b29195223e448182e9004623eca0791b70986020c0408f15006255ac0da92ad27ee23247d843e589fa2d4c3c48993196604d4b1c8c328413346c10483e509fa2d4c0f5878887cb0bf41f28f6287d72cac2ef826887cb13fc2ca8c0116ae32bc1ebc2d706090bf617e89651c323854b7543d59966265449542099f3a3e6c7d18f991f52386c1fd866b006a08221abd1ef1d0247bc68d8ddb072e0cc41b0835f062e0f548e78e0f16561c74934879f0f1e0c4447c896d17662ebc5d8899916d60d5ca1643d58de654446ed8b09008213a48db807b264a57f42d895e51b120f5401d8f8287ab57f42d88f2b1c850986130859118cd0eee11d89ff04fa5b541bf8336876301f40188f14875f12cc19043ad8d621a7c26d86e68643070c22a8177232a1bcc2bf95830ada00cc343868f296a2fdc19083831f210c8625c832114aa29bc534864314950c8624e858b097215fc460949d145a28cc51286431445041e8e4931b020e0ce218fc1b906750c3ea5a812085e3460c02041b79fe6237c22340cda0da554483840b5816a0c7c17894b51a5a02d43dc8e2100de3f0c18781b71e06062406681550e960bb47ca41b780de5b7c7c540b580de0c841d680b5036e17321d6c321072a1732190c3831f150c7e037837514063e2a187d4b50e222c0478a42f1872a3e2a066cfb71f863c0c1748154816b01bc7d78fc3016a094471085db1f1502d60378179062e3ebc74c8fc31f16036cb6f959f1e0638840c4808b019a02d47d2872d0f420d5c17694bb1f290a8e0828ec5118906de7e182491f5e3a6406d96df1e063f3414982a301da0e4c7db814b05d2084415f87770f1a473405681b717aa073a151ce991f5e3f341498fc31c423e5c0c493c70a0d09862ca8a4a839b027400f419193de04942c9838f12f227b435189eb1566016a092c125260a165c0c8808d024a0c244bc89eb13de12744f189ed0d4601620c8c125011a0c2491b8167260a16040e682f1063e09840c88a8f14820a8c51642618d6248dc378802502ee05e418d8b090d96010421b83832969064631f86f106422c2418782610cb20eb40c88a32864318fc16a83af153629243518320875f0b541d689c914410eb632c86bb230e0644523431f823e0c7c9828581004a1d2435a86c30466499442488450ee61c4c9b98a3315264d3c1b896190a0d0c7e04683090de22a3c4a8802516121d249a783c3145a2a0c3618507109233ec54442f1824a073404682f106b90c3e54d8a8f146a292435182db06410c2e1e1906e85e30c241a0830b151e2a6c960883b25620c6c36182f115290c2e0128309068218fc24e93050b021bc432c8b09063625a435a86c32de2212442292b10e260c3c5468091230a0c2a187c6590682064454982f192e605520e6c125260a02340e6834105e20c2454542f1952e192454c85810d46553427e41cd824a2a6491b8167260a160454b81cd2df229120e6c125153202348c18a6d0d724c142c0802505e20c2418d86c3269e2a2c4ac81cc85e30eb454b41cd95322a5c0c8c64511ed049653e8a79011a12740c896f1024a0e24532419193ca29ec4228713230a0552092c58114f2493c514408d8aee049453e830f02aa1a9c3768125093a0234419925b032229c425488110c261c8451a4191824a0644187815513de217404688390efe1a9c3798b0905aa0b744548a8f114207341d482f1022e54f20c8c191061f049454d422fa35620cc92d8912832304944f7819114421274092838f151e1a8c1a584d31066496c8cf891283230e3c24e819115c229020c8c1250d46) (ReplayFast.packedGroup 6 0x163402d451d923a4bf2285c6b3078a113c41584ec8a070db409a858b2f0649d2271c58d03cd0fee34e82df121a00ca134cc1507f609a48ac44999fc241040cd8eb683f31abc0fc40b381662f5a245c58b0bdd116e2f6863d2446338a222caf92bfd08b65e18c231842307c11685d7183508b660f8c2116ea1a9c61186bb183210ac1168c168857161402d422d8d5e08b452586c51a0645cc285898d003d08b660c8c23184208b45ba43b580d61b9a130c587196503ce8fb91a309c61b5c365894501da03d40798261207a23744db40f381e6098636b86cb1aae23b2079c94523ee03b407a91a309c6116c36f86e30dae1b2c079838d11ba5b7c13083b48793126464c43b5a22e45748ad9133203a39f4880866b0bc50d5e34886cb06ad0e7671181a11c010bfea6185cc85cb1724317866b05ca0bfc75881971c950bfe0d0819b1ee90b9631785c90cd60b941ce42e38af652642be42919f0641ea141cf551c061bda0ddc8cb20c5058e374938480d70e1c035407180e25cec148833f085210ac064c2df006501ae1bf806b07261b8c37883150db2223422380410ac21b8436683910aba2704064919324c2140c099887d1ca211f4a978eef093a0f0c11982ff12d1032618a86f1111a111c02085030ac22634064897d10fa076423e82fe819315847778b93053e06f4245841d0cd63682035c31507260dfc37886cd0db21b8c4469179008201ac2b1825c80d70e4c37186cd0de20c5436c888d22f201041bf89c1019213ac1e483a3296a09c403581630afe0ed41ed82d281931bc44e086cd0db20c4c1c8837f009e032406886f1055606fc0da8425005a0b82064c04f0de227041c986e30d9a0c5436c888d22f2010418983910dc203240dd9345168a56bcab48283090a1094a2684451f2e520a141d52f01d63e5c7cf848281931bc44e083930dc61b3418a86d9111a45e4020837f09d60a0c1e480c90afe14741718b288a3b127401795eb2a5e26d2064c37f29565a3437186cd0de20c5436c888d22f20e4c370930509e61d1406495eb2a5e365c594849d005e152464443c98a16263400f933685070e4c37186cd0de20c5436c888d22f20104370837f0722270402784eb06260a0c98284f30a3a142c08f8947079114761c986e30d9a1bc418a86d9111a45e402084eb06260e441bf83a3296a1474acc90ef0f722aa2141c57f00be0bcc18782e10a3a43bc05f8233070a033414183c28a3b3c5411983850b1a24fc47f83c28a233d744848f908a171bc425f88008a071bc451d43fb87f60ff463e44ff89fe418c82d819f1fc913fe90883c70f7213fc280d261023e0b2438844ffa4220f1c12e84ff00f603a409d881b072d13fe90883c70f720974a61879307864e6c06a8027131a0504584909720dd0c660ac831889cb315c41c87d703e504a60948b2689b757946c485b089a72f142e64093919a024a09ec043259500a65628acf0b1a2b3401488450e26276c9c68aa68053134c560802915862b3c93d9683159100a65678acd09b620cc0148abf18ae2b2a014cacd159e136c419937312f2181455d858509a62b040148abd027a2b2a26dcacd24b6558c4ed402988361bcc359864d0052229c30744d389f213265668acf1582132455f84d30d4625e41c78abd03922b2a269cacd159e2b0402c8aca8993228c56644bd897a32d42c58c98897b16342ca8c8a84a745ac373424d897a094c72b824d1c91094e1298251213512f685690e9049e398a251cc8713e9127e04b83270019126609a8c12891b324c5a581eb17e110c62188a4a83f325d40fc44698d821f4a233c4950be619b2230d3e3012106460c889de876329c44b48a6c850f1d0cab9869e84870ec47ae423f805a18d41438243047e014a223c5972c6110de5d98595173510ce2b080cc88430a7cb8189b4882b16342c58a70882708f49b5437dae760df419f44118f3604d42c5816d106d103e361826a861315dc184440dade2212c2c28b1a88131adc4b992c724c90c7616c836b06390f8e1b2943d22fa1ffa136d28f0da507d61368b2d03ea0f8a203cb090b3100b6016802705e6014a202cd890a1505ce0b988b2838f071c019440382de4c4c647440186ea0d6c26743e7834a3e2a1bcc66b2bf90b9e22a837910bd0b0694983e6851b0a341734169858205a44318eae87ff41240d38eb6833306640ce8e9887ef1d8c85343f1918222c21f7c037028a53721f6c3f925510fae0fa803287cb15f4046857a877721e44bf8634832306444f043b18f2611346d043af86ee0a7a1ced01b202619ac7ff42978c4a5aaa0c3d0e91ffe061c72b40998cce0262048cc05181228b45fd8b6d180e163432c863b0d4e0d4ca4a80910b821adc5f48c032d062fd2146c2971daa0a3476f437d848e00ca00ac015074d0c660ae804083b3076418c43578d162c240204321823a1fba17ed4c312290a4e41c884726b5036e06d821105250bb630a946c85270a4ca6e4019803206940d3819f1d0d068e75681a31ee10a6630c8de2851f52d478a428386e2074a10cc24f15b1082611b82830c3a1c420dac1f723f21c1a094d0b121520bb4882407f9d8e40ec147904680eb0034076823b0de60c5c124807500fe059c3ce80972cea1ee4abc81c307260e0ca5a93792dbe133c667868905aa1a4434e82df2c3e5264482886f0066))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee41a0806900a60d041c281d31a5d014e3dc8f9f1f2e46a43bd8ea90ca208e404f80a100a6085c2bd40f1889603c2034c26b06820274082896f02f615942b18203235e11bc79283a700d1080e1358c6106821ee410a8203054247241cb42a1aaee033404e810506820c3c019896f0aca05ec15b80e921e20a8431588a707c20f6c98c88d30c6e21ccb0f88f90bd60b2415481d3179a24942824203813a04140bd82b1040643c2158c09d020a0d040bd800d0709085604e82b1042a0352158c341013a04140bd8331269d09ae63083410f72390404e810502fa09ac5b790a484d70d041784261ab2a0352101c2030709085603d91b683a7163428241bf86e20db455241b593ba516a013c02701a9060e62e8c490e022e0a0b0c87d25da1732079c44b10ad033e4958261194902de5aa8bff2d3232b2056c383002a00fc2a08395002a12740b081b101ce00fca0e932917aa06d405685810556141c07692f3072603cc0aa83c304d602dc0678a350a622a52067c395036a0aac2838cd910961c54677849c816f0aac1e185071bda21ac5138a6f14e229ac0c18e7703d617e44b490cb245633040a590c104222b9a056c2ab0a0e10541464015870602dca0e80ad06ca00543588d5702c206c407680e701e60e5429a86cb0dbe0e343a489a5019e048417982e0819f0aac2c082f90b3e1fcc8b380cf18f22342067c8fd18f223a45c2834d16c502dea0e80ad06ca00546ab932902c206c407680e717aa4bcc079839507260e0c1c684250d961b7c3a48ae3037e198cb1081f7039e0f8406782b1299602dc00f81b910a214040018f2909be320c4748c0d042a19ac20e40ad8b320d9200ac3650b322f54a0e83651aae4ca40b081b101a2039c076826b03fa0e4c07992f3072a109425983a508f60eac0bc856107ae0e0c365838d0e920a3c00f801507c602b4014824d1c12074c28243e389fa2f3413c43d78db6511425d801e87574ca41d59094874b50741b284250d624ca40b081b101a2039c076826b01e64bcc24383a50ac20eae0998395073b0e0c36f82e484d71ac4361826b043e1664212874905ba200c0194365a83a1ac40b081b101da039c5ea92f301e60f8c1b289b7073a1b0c331821f091239ec20d857d13ed0e760b092f30362039c242941d0d62495c0798df5074a189c2be436581ce12141e891dd072a03443589329062e03b487f8a9f0a4e4c140189583081e552c1cf8629075656bc140839d132a13f45e6838d06c90e76079839307ae0e721d5c6cf288a0eac4ff962a87af0f5c206840516ad10362c68b4687af12f41eb858d0b2a0dcc5cd8c4f17cd0f5e2028c8d195e30045d9802f026a0f5a202c58b14962fc424684911b1643321fdc2dd07f50c9651f832487c705840d880e725e60f8cafa8a9f02fd0e761ca83830dbe0e3489b8f39210e06241ce43e3a83a05840d880ed01ce4bcc079839507060f8c4db89f7100e137c2be8d9518f10f8e87f941c838f034c0e343659f8a44b48918e6b026a10c2059c0b3005101867cb80608607376c2398d9a85b750dcadc809709550b1e92880b481a30b340688cc2856b1b0c18d429984fa3e5c4ff94b68463027492941c9a8c60ad201fc03f12f9068e01c8e2c83330664756819f1de106660d3819d202d06462638199034505ce7f88ec7033a4242031c63b0c722a3201fc1731536018c02d849d153218ec2c5815517761a9c01f85390a0e20e4419883d0cce1f3c92d919f0e2a244c53e86f100d621d421281ed14a62a3c248845b261a167454a8a630a6a1b0c35881d9058e1b9c30885eb0a3905ce0aa81911466016c54b9743108e0b6c35c80630dde05cc28384c502ce07241188a7b246e29842528ce512ba2a4c54686632ea108c602d81730a0e06445198a972e86211c35c84a912ba2a3424e840d14c24d8c0e8d2fb133e2a4a0e4c05b032228cc0aa8173152e5d0c425875710921fc4423865914a21e1c519850700b60b6c24e85032d7d05ce0c88a3300b62a5cba1884b0eae211c3c3836500c60b2411b859502e604d49c48a7b03ca215c14c80cb035d064635c805b032205540e882d90d4e0764b51419180b626140aa406380b60644118849d0392018c440888515362a5c35c85890cb25bc44248847108a1dcc3f887870fae1e5451982db06ca461c4178b0502ce0d2c28381f3026a4e24afb8a610606079491b83e314a22a4c58396bf0ba20af420243e38cca1b0c57985e5151a17ac2dc434b9272586440785eb13fa2a4a031c05b03220724031834b262220cc8b3849d277e5bc451841c983922a6c54b805b0322047c8c38a32839319dc02d8191093a0d2c0e4858907c61fa451841c980b6064454c81d91275064624e89ed13d627bc42781c90321018eab28a3480b7127402d8a4880c308f4642405b948a291c02d8a410a56290c35b8061147a018c284822c80c31964523863b0a4a01841848a37039225f42a386c5076a282c2f586a70a3914ae02d8a410cb2149403093630d8617ec51b93e7092225f42c486b92e2a1bfc51e85350769016e52386a300b628f42958a432d06016602c897c8a57016c51e86f1148e149422d85ed045a0494438850718662882031c525148e28f4522805b148219341e285c514861adc0aa86a70855016e52385850d46018c02d452580c628e452386a5148a) (ReplayFast.packedGroup 6 0x2d8206ed17309721b143588749123e06ba05fc4e10a3101560278835014e4b049fa8ca100a23192027c055009e029c2618bbf15324f940b6820480ab013c053805509fa4f2c3a9404f89fa06ac0278055019e037465284a70de6029c35286e9153202fc94496610fd62bf41ad80672aba59445dc933f177d037605380550d761d4c37a8127174d013e0d580a700aa1a944ca804f017e520435d8293108a1f5c38981f301b902fe02a8469192d013e05380550986013c3a993e51532029c35286f9107a1d44b29818c809f029c35280bf009e07540f48229814e4ea454c41d5814e191c3468353171102fe05386a504662f3435d8371276619244f5404f86821bcc261823b00ce503c11481d70ca2214c11d82490d8a12e437997290b2e45cc0d7919502ee4f4444895a707021d141ee83df08da11dcab08f9700ea32f41388d7108be02fc0ea804f0c06222c56a8e5916564ab482442298cc6214a0ebcd03035f0b7c36284b90b2e22bc8ca8745076d06ae053805518b65204422871309ae4f3a0b8c4a50e41049e1a98a7881bb29b4053938d173d02f64d9924680ab015424e84c3017a326c2bd84a70126127464d816f01ba31140338bfd16a60db464d8cb3019e5a4435d932e81bb1274053834d04da32ca05ec49d014e02f41a68bfd250e5b3a05ec055188a26541ad80550476127426180a7175e503c1a9811d1e8e04cc7a4406786b6238a02ac49d014e2bac9fe8833233e01545a9806719664634622899506ea2ebc08e8bfd06e201949244067814e12745758c9b019e598202ac0a7093a2bac32487d900aa326c1ea966080ab029c5758649093a1f649fe883322ce26545fe92591965014602a817104aa4bec11183c50c9a1acc1e0838f00a2153c2fe8e8d0d2a019c52c80bc80cf01ec027405180a2019c05f9644817b09540eb854f1d1a224c0b284b7096a02f41ca838d014101560b8825525f6088c1e2864d0d6606aca618309071e075c10b805102b2049c0d7964504ea09943cb8c1d00aa135c01f80dd1fc901560eb864d0de6015423b847b116106be1c7825525f6088c10b81dd0a1613740d58051024e08a40eb830926c6530c08b817103860f1432686b3035e05fc379823b00aa24cc625846d236213f44db8607047e23c41e186c9046d08fe1c0849e846f13f437980a70d3e0b54198882d11e226245df41af871e095497d8223042e0774285844d03560144093815903ae0c2420d8171078a08dc444803f01ba06ba11bc46d08ea132c30341af89ae3f94131837b083a34fa0d5c5ff25f505c60b886f309620f1435986c52a7a2c244148139043e530c16e881508f601520b8c4b1078a095435986c50a8e54f4184933d29862cc41438e3b0b020e3c0bf821708fa47dc67640cb961215ea053ccc5152e05c462c80cb19624dec65180a702de303c1b881aa82e332c40658ca302e2303a0d5c323129a1fb43ab8c7f12d606ac6358131035e04cc52b41af934e029a065ccb10196163466240cb814e165c06541ad937215fa065c1af16be331405384b9043a1a4c8b9816709fa0dc48d38cb110961d5c0d680cb0a96123c27141af814e45cc0b38cc50972087465f86b727ba212c3ab884910120dcc34984fd12e232c41e881ad019612140a8c48f03cd029e6078cc506e232542ca8bbd05ae054465f8693127a211c42587870eae49d445a81e516be06bc62c80a7152d06be1b88595026a0dd44f881af02ce032c930838b0555054664a8bbd055231fc16b83710b2a04d4360815116be4f741508849108e211442584a90ede1e1c3ca8757194649d46588a972a4608dc62c81af0a062bec5e682b5052a192c63542378b2a1b049ee88450f2a0dc4a918c5906b608fa0a8c6c3192a2ef41548c7f0cca054413586f10e920ac4ae88af30bd632e49db82e10f664f8c57d823705920ab4157837b18bd0b862ca85f085632ef416b83710b2a079493a87870be10aa616b83710b2a1bac09a86c1094a1ab49d282a1197e2d7cb8682a903ca49d43c287872dd2211c306970085531b0c3608af30bd232e41e888250fa90a8616b85950dd604d436093dd108e1e1c3eb8a87116a143465c89c7197d09ae6518c95152e05bc372423f8b7e059c037813308a908f682d8ebb034e418a11cd1bd18510836af595e505d2578a0ccc4411c8106468278465204e265c1068ea280c345547bd405f871a01840a981b101ce0e0c02f819922863bdc0cd901c80c30e0c1c6805f032201842b391ed14e506461c6805f008606420c2d11d1ea2061480b4061807e127442f89a30acd017e84b857b05ce00fc02f86870d2a1a3c461857f083e00b4337839500c203b405083490201018684b857b05ce017c34386950d1e230c2bf841f005a19bc92b839500c2513411f80a1847a3aa2030c05f0d0e1a543479097118615ec2bf841f014200b4337925704d608e4328806084d7115c209878b0909018620f866f24ae0e5422e83cb00c208e6173823e81430b9c34a868f0d0e230c20f839501ce1ee411c80a11f2e08fe08f810084730b9c34a868f0d0e230c328811f06ba08561c1810081431a3c34a86870c6a0284266823e8407017c2bd84c1212e0dec0a0825c83771ee40dd80530f2501a663080692986027e1bd825c80d3014ca618c610375014ea618c6100d209741c0826b18c2)) (q (ReplayFast.packedGroup 6 0x3eac0c586c90daa05b45fb9237045908a62b98f5d0d0601020f6c3811eba1574378804f19aa45ccb4f89cc83b3060c623412da1fe1bc402d812d0ade59fc1f887b90eb6080c3c941cb86f60f1a0a6c05b11962274a6187b90f25038e02d8183029a0d740e580e304920e2c0ec904883970e340a6c1210306016c0d681ed072a2f540a6805b030606b40f68bd5072a048487a82170726441c1c181cb223d085e12485db03b626b20a6c1ed07060e4c2b0804f223a441487988bb029a20f4124875103b658f40c741eda0c6158483041d9870e0dec82b90710397053402740e380b6060c0d6838b03960d741248561009e0e1c1bd88bb20aa41bc41e80e30e2a053c2cf41cb871a411c2b090488353016c0c1835d04920762071c2110c7622ec4bb8833107a038c24a87550ea206a40c681cb21a507661c3838d06f6013c7f18fe7029b18ec45d821112ee20cc41e80e3092a1d5438a87510352167c0c690d3029a072e01b836d29b906a60248047035106b60c180dd035a2de43538c410b1a1be4419916727c22f220d6c05b01ba06b411a9361251a20fc45d804e835b0d8c0c1805b106203745fc418380b6060c0d686a703960b641ec967c83973124a1293e1179506b65bd974b1765060e22c80dd00b6060c0d68b7b174a2ecc0b6836b2d062eb435b865d248a4f24a7141ad81ba06b461c8c9f130a2fca0d6c18308b2016c9c681ad106631248b3968314860f6492241ad82da4e34419919f2d9e0c74600418388b2016c21b938d1066467c0d68183185d06b69c68833233e165462496cf1801060eb678be681bb016c0b781830b260374ab187f70fda4f8441e938d16c9060e02d816f058a013c31d8183035a2ecc16c93331066467c1ec9360835b161c11788ba830718ec162816f125a31244988b831d9a1f9c2c383210d4e20ec41e822d030625dc616840325621d4429a8495092e30dc0c684b1022e04647468c512a7a4fdc1d481cb04b5016e02d804e81b3085c8fb405b8452076454d86f1093a016c0aa82d9007e163432c87c113da165c8b99183084a059c09c80d90a0e21c40f681ac83b3055402d8229068e18ec353803f05b245cc0b381d925e908a624e815500b608a41a3867b1d9a20cc92d919f122629f2114c05b093a29ec0708a9a844b141c15c89ec843712e48cb92f884271184014407380e61b0c9d885fb19cd082e2898598840b0e7cab5825283e72ab44d782a4837f06fc01441e9962a2c5c6558b0a83ab013c0ea81e90b1a2d520f4c5070e2e20cc8b3858d0c462c7a0eac04f16c618ec0ea86c503d22d3458b91730a0e059c1a99333107a1d440c6811d16861d2419581ae83d3161c5ab41d5881a2d2c2c58b5681930b7406441c585aa1a24455962f12f506ae19d86290c421bcc7fe90e9207e065c0cd815b13f23a3a099c24b2dfe51fa093d16b0a3d009e09f814100f6009a091d193063d0426112821a81c30dac1cc40678de6019a067c1a5287500b6378802c818b216c48b40b588520b4a053cf97041501561c185ac80a317545e8404f80aa042402880c51066496c0538a9902de20f43a8871510721dfc41d92b1139e272c2a9804f1966033c2d092af082e15642ab818d031e167c1fc80e1093602d420c86750cfa12bc0a687c70ebe1ce438689490246071417741098212049a098c5472c3d049e0288a988213029c1a98051177d03760b785932741014608480dd09fa01542c980a727c2211490d8713149e4dcc0288a8a821313f435d837100aa164c9cf80a681bb13f435d837100aa164c02793b5014d031605392c127ea02d60278c8118da014465d405589fa013c0938055096604c405a8d0d026643fa05ac0b5026201540ea80c50d6212cc0bb895b03560cb4193835b07161b0c34884fd01ba4944378838d139a1b2c69e810906c20b048db807b0b9e2dbc18181e908e210ec4b041e984d24284837904721260dc41b6821313960b0a0eac13103560d6c1a0805509fa037418b8995014e15dc0998adb071a1bec419916727c2325c2458cb2835706ac1c181ab06be04c405a86c30f1201541ab8577026601540988317132a1a449a786c320c604c402a8317132a037427e80a7045207543819247108e19dc353878716264eec5cf41ab826202d427e8055062e26540f481ab02660d5a0f4c0b50d2204c49e894b50d62015419b82450c42566c0f0934f062e265406e84fd072a02b4b6f85db11b204cc4d681bf127d02d602a813102f21ac42598317132a1bc406e84fd06361d2448f83350662007c05a8395015a495c5ea89d52cea13cc1da88d9051e0ef417681331d16180c4d6893f0cca06fa05ac13100aa1d2419884b30d62247c27e8317132a02d409981aba0c608a41b89070816b04c402a8749066212cc358891f09fa037492886f111b2139c0d58a6d026a02d20d5cf910f721732098c05501ba13f40538131132a316c9f088450e2600fc9c68b7e826313f420e80dd014e04c464b8cb3007e1044b68413189fa037405389bb007d015664d8055014d037606e8c9b014e037402acba714f20d4c27e8ca52902483402a40dd89fa013c06e8127914a3204a4088450e26013c0538a5f271a2e5206ec4fd0b2e037420e96830f1245cc98286f10d8a1ac43a48547134e1dc41da888d05aa04c493f83d10bd62584182854b1386) (q (ReplayFast.packedGroup 6 0x540a68076800f012c2c080770022001ca6180930f723a5a049c5810d161a546ab801b0a5e11f467640078b0201dc02d804b00220dec00385991682010c04c40078b0201dc025835d04f6099c378811b002201dc1bd804b0de21ee402d8015009e024c3a3887d02ae19fc1c3825f03660d74137849904ea36bc1248b490132001c261923701ba011c06c81911fcd03767618e9f092205b411640d9808e066c06d83f91fd9026676385e120dd001e03b835d009609bc00886f10f722d241bd805b002a013c049874709320e1c12f821110fa055c124827b04ea099c2bf8453000e03740b680990c761bec419916710ae520463c89971705026602d809901b1037603b8011002a06a47f38099979e5d82049c05b03b2060c5d889111969001e3a38d7321a6011c00381331d65012e008805b01321e4c1ae804b07160dec049404b802200540258581025a06b404fcc9d196a161c6534099a986004400a80990022530c00a804b0b02027c46540999d2e33a2049c92f16b631e2034c57b2a7a1662025c07706ba004402d804b0c3a1894318868b0d2a1bc40498d6508e6355c23e838b0af615f400d852f0502013cb2294c3077e0f1421c91ef0446118a025c01100b6012c03486f6809701dc1ae801100b60e1c1c5837b009e010c025857f0af611cc6ed847d054e21c413b859701aa01ec612812f23f6240449784391eaa257c56a8e0503821b2436a83f925b223d4850404b813211cc02d8077071600448fd8387120208441bd892f009e0d7412484391eaa376c36f86c912be06cc1fc86a102a2012c9748f13021a1d2420340998986016c03b804306f60e2c1c3835d04920044a61942f08e613a47868f0921d61c9c7888ddb01ba38e404c40dd88fa428204cc3f904224bbca6e93f706da4ffa03bc0770022005406e94c319d20e041bf835f00b63f946a8904d207e05b43dc8e411c6a50bc01a80df0132013c080861b18ba1964271848f0922335411686c90daa48dc5fb4101809e3dfc0a380490c7625dc2ee8495088a4b642238135186d037603b835f0022005402d8f5d0f2602647f28d5120c63c6402787b919d2036431d89770bba123c0f6844481b305b430d8b8118ba047432c84e3185612442bb822c813301dc1af805b03b2060c5d89523251a213465a96f7009d01de008801500b63944a618793053e3f946a8819b0f723aea008c38300ee00541c680112016372c02d911f0202066ca6180991dd5004600a8011033a069c1c19002802301dc00a801102a60852008c01501b2004475240d9802a016c0cf838301fe3b9c6dc94c30f7223a204cc7b9163101de00a8bd524ae02641c6838301b201dc49384730205036600a86f11a7636e48f28af880ef005402d838d07260264027807707060e5406e80d9298631844ec86c905c9037600a838d0726026402780770706495c5ea839501da1ee42d992bb0286320c76b911101c236a43388e0b07f208444ab81c123ca4bbc869803913a61e0c49640d9981a3134581877d084623a41fc814f12ae07048f292ef11b6275c115893081330e3402d925717aa0e5400a80d925e6249c239815907065abc6d48099118e06840cb8ea481b30e0c00a805b009e01dc1ca839301b2039c63081b12576050c3cc80dd189a1df447483f9118e012421182f725de2c0a0a8c0492065037607392bb0f7211f434586950a5e355a06cc01500b6013c03b839507260aac06c81b123ee4aec0a18c831dae44443388e0b01ba133c04c40e19f6640040ca8ee081330e54a6582970132567a06ec3f9051208243be84232976084461880dd1e5103661ca82ab052e016c1c98015009e01dc144807b01ae03b410494bb01b21b2436a89d9181a3134581877d08463ca41fc8ee91c5e204c6418c3101bb53743c8824b22d1036600a805b05ca530c7764077872a02b4670851501ce0e7200ac04f00b600540c5822902de047c5dd859300ee0d7cb7b884524724abc1178d3701b901de02d8015031605bc114811f08b21f9c69b8fe7045e21c41b4401580b6047c1ca845901b21bc400a9237045e124487f8581177619640f3835f00ee0da200ac05b0706116406c805f177619642c086f1072a047c03b836902a2005203bc3412d5e1ee4280401580b603648b98015084a0e0c92b95130de22f541ca8393023e0d041b481850afe1944070827d1f2e01dc22e89f9090e170c10240e1823e016ca8983410706116406c805f06d206142bf86511776260c42287130aba00546c28a050de22f541ca8393009a1ee422982e50c5e1b544e680e1089e07e426840e1a76e05248ef834281bb21c41bb40d988b2016c11480dd02de0e541c9811f06821f9c1178651177620640708c35046a1ac425885472dd608dc06c953d05c639ba11bc6c5111e350c4ec42359702016ca89857b121e30aa114c22913562ea2114c353068a30fa0b7c16d02de186c1a98b78831704b408f83410de2016c5dd865903163bbca6184590452138c248822f246e0a9c438812f00f603541bb816084530d0402d835f0a020da20c5c04f025a016c1a0842522e608a42ae818b16b22f843588d788317016c1a084591776047c378818b172e1244117887106d20eba117c22d069a0d145c5418b80b61bc43dc80a9025a045ca618161217a0d7c1c08491130643e4422866b0e9e) (ReplayFast.packedGroup 6 0xe040b386f30b021664b288b0903fe503cadc905500fe07a483082e91e41005605893d1296a1a24348869d05be00541ca839300ea5b7c11d925717aa3bfc78a80ed2cea21a4abc886f29321b9c28d847105b500569e882df016252d400a806b07220c4c0be80971e290056075801101620e5c16882cf27a21a2400a86910dce03ac16f823b0de603cc5fb91b70b9a15842be8c4b0eea13a401e40f38d3a1a440b2829b119e057c29795b90081005607580b108021bcc37194a7072e0b3c16881dd002a56e42e6401580b60834af18155019a0052078c9b70b325282075d3d105be1a7405884010de6530c928813b010e4c8c59980eb0a4652d477f80f102fa00cc2b083a70a3641bc09480cc81e352d499c823b02f2025c15994cf0c9e0a1428d953d0af63e4418540eba4a2530ca5a823d23ce03c40bc8097125203aa078c2df07be00ca075d323298640a447f815507863c6c174910e81c71bcc04340dd8f3a5b7460540db8d0a413a025d0290972012a04dd40f236e026c60e40d9a56e026c81440cf86be0a74a6195e6819b26245b9836d162d02c61ad8002814f14841f083ea80b7024c82d400980120d4c1a78aa280132a741aa8b14800f1584094400380120e0c004838d000e05fc00185810ac2016c066911c8147158469e888f0159016e001805b00122f54003817f0ac20e5409088cd023e028c0e784cf0b8e2812051c7b901ce029a001c009072a001c4668003023e028c055c8e11405028e001811f00120e54003805b02425abc5028bd508b22eec2c681f7051900b605880fd1f8a068477540038012001c3ce80090726001c1ca8bd50242233400196df223e02c43dc80e7014e076c12681491562163455c40038012001c1ca8bd502fe109409088cd18f20f6433380ab161e128c0bd81db000600b40d2858d1c3a08647c9402d80122f541ca80070242059c10b80e30d522b6200ac18901f100260038009002a05fc016809980d60e5a016c05b000e002400a8099005a2eec08f82c906d241c42c684588133016c00a8099000e05fc2b08009014602ec83782c918f1028e00a800702fe158408296f305fd0266003817f0ac2005400488cd00b60e5c8e48e651e761ee40b04093a9263dfa016c8cd047a5bcc93f87b9020a2a0200ac009000e04840bf88cd00b60e0400a85610ad600b47779047298646dca5389912a22013c04990850cd6424c0458009023e4182049c46b06320d5c71d402d800e05fc00a856b0ac20e0409088cd005a013c049817506ce2eac84c4093800e1f0c08888cd02fe15a42b08471010900b600387c3022223340bf80150ad215841c0804f005a571c042c9cd213100b600a804f07020024876802d002a001c466817f0ad615841c09099214e1dec1bb402d800e1f0c08888cd02fe15a44e64015800e2334016801501321f0a00ac02d0702002400395f5024205fc466805b019e021400a8f9111fe15940498bab0116028c00f89cc812700241bf838104fa047c45680930b1a30a455c40cf805a001c46696f30133044408989cc8127060c5d8408b9f2e09f464294fa810b00240038121298646dcaf58081023e5994151402d870200240038121119a016c027802d023e021404580931f2e09f47cf8055236e26440408c8503bd024e79d8dcf1b2257f2045c00702fe022c3e190ef214e044c21f856c811700b408f83810116002400395f5236e0414041807b01421282045c009005a016c47f84590b1a0b12042c02d023e013c1c08009000e0484466805b0f72014c7c88f971f3e015423791af01e2520c04284a2805b013c1c08009000e233402d802d2de61ee408981051f22124c07580f12aae15fc66887ba805b0024027800700b657aca618f3b00aa001c090805b001257aca61801502fe042c42a930b01464adc1bb80f312c100560bf88cd0d0e1a3c2b1851080130dec04c838b0012013c00a835d000e05fc466805b0126158c016904101165bcc93f811101f2037c1c38f8100923c6c232838b20820924827821107de0a248d780b9939a1522045c0150716002401690410132001c049835d049223346cd86a100223af42328e371e36011c0458387209e052c10883b30e3a40dc394810d017210b42bf8b0924a100b6016835d07165abc63c402d805a0d04066c00702ce038c5e78c1306c63172016c00724fe02641c58da30012005435096f3022205fc04985650ac6013c1ae88cd034a385c06f80cd0dae1b2c01640cd84923e2443d89cd1f1e19ac1fe8f87235e11bc14490a10b5502661c58009009e00541ae8249000e05fc46685610ad2411c1bd906f0132422c1c3905515aa1a84066909305162732066c66b07fa42142398ec7008e036a04cc17f0ac22334aaf86cb0b9a5bcc36b82f2812741bc8488077034a49fc7c54009800e00240bf856107160414b79801506ba0dec5ad8c7920dd002600381052a22130cb7991b7028601ec0418991294e4724a61804f002a57d40bf9305126a57942d8838b094213a46cd8dcf0522084401d83f501260dec04c81830011026643385b1019a166c441400993360024186409386f616ba03bc91920dd0046008944f20e1012e1fb90ef2da5005600388cd0f723cec054837b02c203e4008c883019e069c74440078022012c003801506f648443dc83c6802b004400a8d510022)))) (q (q (ReplayFast.packedGroup 6 0x1fc43b789ef2a660ae449c8257151e17ac0e19449093a5afc529408b811627bc0aa806300263b3441d92b1093a02f4539858b013629c205ec6670006022c1ba89ef0482055403180131d9a20cc92d80bd07ca29f405f86c501da059c19d88e507160e1c28781c52c3e0ab454786010bf645ba076cc3b255e298c52b8a52817f29f42cc8a710032059ca7b40bd8006022c0688667093a0dd44f7824102aa018c0098ecd107a1c5441d87f110124ac441c855300d6215c04d8a71017a2a541108a3509ca298c09281dd12ea194a05ec0030482055432b86bd12e62a3c3268a53146a5afc2488163056e167427d96170559026e00186f302aa1b1425c91732d06165c54a821b12e60f7c5478325129d022e0aa806300263b34419916710764ac404592290c46289c9f38cfd0bd6084a045c15500c63b344199167093a1634a4081f080272a6c24e8013290228ca009c01313da055442492b101162a349f189730bd6261a045c8490fe2022c0018a9b093a026c2f58b071342294204dc6af0006022c009806302aa026c00780bd072601ac1f29060817b2a6c51986bb269e0b5442396eb0a8e298445c81af14f5026e1c38b8681172a6c283808b10921dcc3f8809a8117492c51940139536127432c89ed00c6055453796f110921dbc3f8808b0a0e0894009825712725afc54681c30bd65124528408b80062a6c32c80bd00062a6c1c5849d14de5bc4423837504821e1c0aa8667055a079451982d706e249d2031c0030682018c04582330cb20164537849d2de221243b987f1013602f6930816714661d64537409b93da141c04d89b31465026e1a58a328117000c045804b2325022e00180670a0e196c031849d076208ec1a086f302aa0dfc1c0804b0b160064a34833d0b321a44212809b04fa022c75489ff0532070cb0f81810a6a02fc54d86a7017902fe03180590dfe124452840bd946a2a543fe8a8e815b3ae41748ddc8137000c031823b0682012c19e969f0d2200642cc809b07060dfc24e86f302aa1ee475c82e91bba503c5f0831b217a1244528805914a50286025806e80c71274001834102aa0284047955d00c618ec35380670a0e59440558a7d145202f453b40ab82aa523c41991671076202441c86a70d8a000c37980ad05ae492c54a85a50d7e54a445c8a8f14c61abc10f80aa815b28d451786b7085502ae2a384b1161220cc8b3883b10121b149258a9512e24b141e885eb166614ba031c00304920d04379831702aa2a6c1ac8a330f3e0b5c3d28a7b0b0a018c927864f19fa211c2dd8a930f0e141c4d98c3303d6155418085eb14c20c1c0988b08811f012c8b9406382aa2a340318003153628cc35d86590dd613e42a985852aba493c424884710121fc40478467095a0f4c08a80672ca1028624e834102aa08cc32c80a113da02ac1f28a7b0b0a02b454993e70bd617ec5468a330d5616e4424924e815b12740558a7b0b0a055435b927b081221244238a8d0ee61abc51985a514f6000c362815505ae5a6445c850714c20dd493080d1111e299c10f940523ee1732055c15500065a0c549858d0812075c54640a1846612740aa83510d4e523c419916701422794b418ccb13d1028621586bb005101660aa86a700b2127204dc04b003201bc2cc408d8662144202fc0bb236e3902028c37306e22c8a01fc37504c1006600c8002804f1a2428c4019815601440e5803f0032009cb4f824110ed00fe02f808d096202ac00c94c3007e09041ba833f078e02b4344851709e647fc333857d08a2112202fc051016200fc05083e500be023400c80bf0156072c1bd805f0f7202ac00c94c3013602b4237828281430e24046c0ab007e15ec0b98043014101460558019298600fc930808d00a215ec7ae80a194e64242046c0ab003200fc4db969f2652009c19e8041036e08ec1f24051815613fc1c0805f16120e6c055801900be530c01f868905be146417e80510afa0b8c1dc80a10f260232055c01900060e341c1815a80bf1bcc0014019800600644d3805e80331bcc01f80ed24c200641c080ab11621ee40dd800d07ca46d2055c0ed24c20e0c00cc4ff003202ac9cd40ed86f60e3412e405f807e017c2bd91b4807f03b41d1803e81db10942ba84b9118100fe21291a500be22c42ba84b90ae21bc401f8203037503ae0a28f80815b33d419f86290c6609041138482815702ac0014019803205a2055c07b027e039c05680f52e76109c1c6833906761a2434882df0c4218a431982470b6a00cc243839f02be49542bf409b805e002a025c6f30162012c03a809b0dc61b5c055839706ea0cc4a978087001a04ac10540ab81621bcc055409b809601d405886f3013602ae1c180aa8137012c03a80b101360dd499288412a5e01f40068f152aba111c2b080408137012c03a809d01624f441cb80c900d648ba03ac2c921e1012e03a801506620e0c05886f3009615a42b080870b2e0102043c6cb0dae1a7a025c07502ee0054198804f06fe0e0c1c08401016208ec379800d013601fc928813b010e012c3628891097214a403d81430daa049cabc8b2b168a36646fd8d1b169200dc69391f119b501fe6e795e70ac643bc6e889cd06f101d600a8331009e0e0c1c08401016208ec379803d047e00340be90290226579c4e6857b21de2c244db8fb0807b5574198837f0706) (q (ReplayFast.packedGroup 6 0x43dc47f83550c8100c600282c9071649841ca835f000e16ec9a782df00561a44a5a888705960074166869d019201b4013868907221b9c43f86f3086a003c87b823314fd009e0278395002211fc1c8838b056e1bcc2f580110dbe01046de83a7119e11bc0b2800f00a609e4594869b1801001e002838b269e1a44344835f24c20e441ca82410de6008401386e7000e33d401583df019100ae04b809d00c5001e93092b704820084a61934f05920e543798523000e0324052809d001e02ec62591c4800f4d3c34e8007005616ec30f85bd074d00ae16486530b75001e0159261256e020ca6182cb05924d3c9a28689072a090437994af07f64b4c33288d7088636f47c8800e800b001c1c680048037347c7b68f12800b001c00280b104820d7c3798667198611f4239882708f2034c0da801b0b32013c019803100e20cfca1780c921020164b0f4033879e09043798033067e27344a0808e8067003c058832b2b76032402c843880630014003835f003616641e7894106561bcc6618473010a013a00dc5971fee006c0504021a4a25002002c007001e02c41a0801d06be00640b38387000a0044a2d866700f252ec010802d86be368c82b8e431f1a40b417b824f005100861af80db034a01847bb8029135e4e34175805c800b330ca6180070162006495b807b0b9e09041af95c12976020404192510216481c00e8033070e003c11892df00de08740fd803106be01bc10e832b0de62c240b383410482215c31b86fb107a1d440c68e47107620247028ad50de615fc399804f000a476c6b98ddb19b600b401080670f023b3a033c8f323e100b60168bed114900ce00c835f0066494403b84f7046100ce1f39090800f001c1af94b524c209040198097013a018c5ea8c548067019c9a782df0d2252d49308241006605f4867809901ba2f5492b843d0cce16ec44380a7017e01666de80b4800f0d7c9a782df0d3a1a44a5a9261003a0904379866701a2330c23e8479161e01e401986dd074e0ea404a839700960374b6f8bd519c248bc8b780bf0a5e158400380730bd634a402c8b9d026a024204ac66702120c5407b80be805b2ecc1b88b6a803b0074016835f0142026c04a925101e1026e04d802d06be0074050809f012a1664055800f23920e1c47f40ab86be00b400e80a1013a012c04f80bd0b323fdc0be8105212215f42bd88a903c24b3a04dc02d06be0074050804b0b9e090403e82cd01ca3fdc62a4095801e0d7c016801d014202f4033922f01560d3c04a80c10716026c05940c1a69e073411e40b3805a007404f835f01420254379813911fe424419580ca812b02f403380ab069e00741af802d014248bc7fb82410de6199c00d934f0b760b7c00f861f280a2c3c04994c3027635d405d8c4b090d006e33386c50716006c6618b0f046211f404a40a184821bcc00c91932e76498419f800f0b320e2c34486910d3a0b7c3338cc300da229c0e3801b00f21ee4069847d16ba2cec0fa8dbd0eb50076016824106be1bcc0078067015600741e7804f018201c4b9d9261067e157c1c582df22e6050443e8f090cce215c3dc80d308fa11cc03c803321d652ec1d3866b014236f42288e4506e202ca060c06b06be00741e78067001e00b40bc856101821a24348832b01920e5c87b805f017606642a7831925262cea060c01d0b2e4d3c1c586f306be00741e789cd009e021c0358067015600b492883610cce034466180790b9e11cc23e94bb0606336c13480c101420dc448d891723e502861e48060803b02f4007806701560d3c01680a10716330c01680bd001e019c055834f00d602841c580190656013c0bb86f30f72039c25c86c5164a04e4287821b1a0627346eb846f027602040f18e3d19b600746fd40e7805a02f4007806701560d3c05084bd0716013c00c806704820d7c333842510ae01e4a5d80e70ac64242073c32b0de627342b68fb1065600140118d970ca61a042e540bf8066588c0fd40a1a69e06bc25e9062805b02f4120835f072a0374050800f00ce02ac1a780bf00322f540bb838d269e52d4016869d042e215407384bd19c239d205fc0a1017a0e341c98067269e4984b6f8bd5268a001a05ecbc106e22dc2055c02906e22bfa050c395071a4d3c93082df02fa0274661409ba8b6330a047c4732131022e4e6843880df1a7426084bf0ac60df2031c00f0022530c1e6405180a22d8c1b68c1280b30b1c037400f801e013a009c6630d8652c2007c00f0a0e000c0338012801f0554031808b1d9a20e43c388330d4e18ec3748013000612741ad800f0cb60a240478059076228d40b882d714c6160c53e80a1078615dc93a88b514a6079454a851d0bd62692047c15501161a9c31d8013000612741ad828900c6023caae9651015629f41b78a288117018c0098003093a0d6c007828904761bcc0aa8a9b14660b5c92586bb108e022c53d955d11722984358809b14de1b1458496510962151c10f8a93186607ac2f58b332ebd026e92588452472211c37584a9260e2a1c5288a8d0ca246240e8408b80062a6c0098a332496211c3c3835b0476018c025833b07060e048b9800304760cf416f869128d2055451982d70de629bc0a088b519d22a4c3dc82988027022c283815500c6004c766883322ce026c9eb849c8137022c283865b02aa018c0098ecd1076) (ReplayFast.packedGroup 6 0x11f43dc80131e2e19a457787050bba21245768773016d009e2b0802b00160e04930800f0de2123c0138ce919aa1ee436a86c917ee3bba013c00f00561bc424780270f723bbcae7866b1bf21b543648bf68057003ca5e8141027e399c3c9402780d6003c37890f90cd63eac36a86c900122fdc11982b9015a13240f98ab6804b02c432880110ac2006c0078577083e1bc443882a7004a1e4c229800304761d0419e847b07f5009605886f129861cbc1bb8099040221f2008c025004e00642b1801b0de2123c0158019001e0ddc9288c7900221ee4b79804f0222041405c402b804e006c24780190aee5444014c563001e1bc4005804f24a20e0419889cd00aa54bc03f40278032158c00d8577004a000c00c800f0de2123ca8880290f72009a014c01900521b5c0718b251e5a0042014c6f1003205dc025800f091e576c013936d0b9d009e027800b00aa0cc44e64025800600861ba800a8037006c001401d83a60e1200dc3830017002c1c694b50002012c2ed804f00360e4c5ea8395000a5b7c0ed824d029200a45588ab7157216340f980a3127d006e005800f07262f541ca8001000a3fdc025838d009e176cb6f81db049a052455b8ab90b822aba005c00b00020074058801a803b003c00286f3072e02643b291c902fa025c4da401b809e003c00080050de60cb4195801b256e530c928810b00f61b1458485cf20de00c42bd84b9043627342a4800788da001a00dc00106560d04379801b002200c4269401b80020cac196800b000a1bcc04e87b9003646dca88807b0286135499295c1139a11947c08e3720820a24a5d9073009200d406f8b690b55006e37987b900020cac007800b000a410414e803101f200d406f84651f023c6c02480eb070e413c10892d912aa01143c794bb132e0c42005c38b00020014005804b001e2bc487b89a88017002c1c58001000a012c9a782cb0d121a4412086f3001e43dc4da806329864724a5391b70b9a1b9c04185612176312c0788933242e476a005c38b0002001404e807501d243c49a786890d220b7c00790f702fa26d40d791c9294e544403286e700820094a2c8432800300143798019000201c42cc906f001e1b144ec8043084e013439e4001809e003c8c980050de600041ca838b24c20ce414f8af10d2213aa000c019000a002cb9d91930de6006c19d833f070e0e3416f904f08ca4104108801d20d6125c335849120e61b7c5d5906d204e053c01394c3004235d478d84f920d2000412540278072003c7f3816b10fa3e043dc83ed1c6e1ca4a79401d8032003c21780268037003c002801923261bcc314801d003609cc013c47318ee24ba00ec2470482003c8c980050de6567c5ea8b7d071a061c8af833902b61a243488da913aa14cc004401b800a1bcc820906b0cd641cc36a86c90dc20e5c19489cd011201bc2cc40078046112c1dd4005805600141af86f3004e0d04058838b001e00bc02881bf019a1924999883b107a1dbc38a8751009e0074b9d80190b0216849378007003602a4a978737031e09640c9887d09323a6c0cd811d1a2219ac22984571a8225ecb158069139a009459f401b809e0014013802f00a2003c05881bf0c920334999883d0e2a00ac00e80190b02168424b84950b3e14d41af973b0ea20e2c1a0802d05be0e1c00c800f2c3e440c99c801b022e530c0c6819700c1006e72381a312022b548fd8151003635d48aa402d800a009c017800f00a21bcc015801d01f6013c05881bf0c920334999883d0e2a00642c0926f000e168424b8495091e167c29a838b06be0cfc1238017005a035403e807b08fa457c0dc8def03460e1c019890115aa006a019c4e9025d00b61af887d29863444045401d800a009c028802f009e02c40df8649019a003c999883d0ea21c541c5834100561bcc0b3832b117a458c0548007003a16042d0848f005a00c426990991a222732018d5b90ac2101a016c09d264a11e4240807d149a40acadc84d512810076013800f000a0334017834100a202c40df8649266620f43a88167031a046445e80af015200d45f6832b009e1c541c5802b06be1bcc00e88411b460aec15c838703aa00b402b8f8d20ae16845a28e5b1b6d00761af801107fe4944584801c804f0d7c002802b002a464c19c82df06be01440df80cd06a2394409d9321004d00561af94b50056001400a952f264a43c4028807d051e06fc06681db06a230a200ac02b000a0d7c01892b726460e5c00a8af080630014028802b0126012c0df8355001d00ae0028051071a0d7c0ad802f296a0e4c1ca86f3001e2f540fb80cd271a0d4c41e82790e2a00ac8c98339067603fc09181ab009e06fc16f86210c52091c2d082bd057652cc15c89f92b3e12548b488bf21a60382015c051019a4e3441e875106a60d7c0ad94b502ce280c025818d037e076c2ed8de50342337a013caf1072d007658e8ade800f33cc5ec400586be00141ca82c907164d3c93086890d221a74003801d004e003ca55856121ee017c0cc80c90176057427685e7077a2edc0204027803a001c002838b269e1a74348868906be52d41c882cd059609042cc888b2dd614bc333847d0391007600282c900620dc401486f307164d3c344869106be007416582cd24c21a740038395005603242dd94b505be01b4443802707221b9c43f8435001e))) (q (ReplayFast.packedGroup 5 0x6c00286f300021a4436286c30d961b249a794bd06c2001c040807b03fa002c00e8381067a00fc00a823b26d633a46f6860b1d72366c69880091cda0ff417d80c525b1007600d80050d8a1a449a786c3000e02040fe807b0d96010400094bd06c21b24379803100964c9457885cf2bd637b4afe8d9b0b6257846e783fd006a094401385ab06a62b9417a4007800246dc00d86c50d960104348934f0d921b0c19c9469067a00641c08621047616040038598802b43e43dc8f16801b3f5482e40078036000401980c72c563c5c0f080090472001a004cff51e3e4192003c97915d22bdc3359720800b00041bf81068003006c00680050afe00047c895990096000a002c001002a001c0148003004a0084002804b00120e14119865b03a6079a00ac029002a010425c8015008200a420f85970ad900567c880290de21ee400094392bce15a401486f1005e002c001400d800200a437886b1096600342bb8f9109e213d404b83b9003e021a006c0010052001c00a802b0ac20034712957f1c4a03646e8400d800200a4015856121de23fc00386b1002a00b4006801d000d00360068002805b5c0c7128beb0dfa13ba015c02b00010056000801500573e44a1b80ef00521ac427884b30de200bc04c4015805212cc00086f10056273400a80990662000a015c001005600561c08421002a000a015c0290002123c035809900aa50dcabf80d7209637ec6a08cdb1b3200dc0a5804706221e3c934907d09be423a000cf5d005200042bf8025048500063c98f5d00521bc400386b1096648dc6bc957f172e000ca34800124c20e040de866b12ce0dfc01589cd09de0cbc205851b005a09fc876864f074100b60048385057212444568aaa80571e4c2a6854f0dbe442c26c89668053006c01c86f3005200840058333005615ec7c8802d0f7200f2015c0390052002c19883810de61ac45848599136e00b45c883e9205e3ec436d82e2800f001c00d802b001600e60bf80288057000c3798029066200ac016857b161226dc9288b910f7257aa016c0030de63e443dc802c805700a40189060805300647ae879316821662003c6f1000e006c01487930f7233a4b4f802b263e000a014c0390036001c2b092512bd6000c01091af005100e600d80070de23d747c8804124a21ee4af5805b0ad200be7ae80870dae1b2c04640078036460c8b986c50ac2086c00185610de2002c0bb833110b2008c012800720b900b606790292bcd009e26d95fc804b004402740138026000a008c0030022004e1bd800a8023000c005838100221584a34800524c2009400d85770b2e009c1c285970056160400786f119d2) (q (ReplayFast.packedGroup 3 0x34274813c8013002c1c080210002530c00380050de6006c004868906620b7419789630dce16d400c801517ee4ce41b080411896020426184e9001a1ee423e8e331a623c546ed88b719fe08449a2899d23e64fdc09a8e6d03dd0036674860b1d722d246f690bd259a081c087803b07e61e3c8f9871b06220bec3bc834f05ea0afa004c007003600143798001026e0104004800d139a0eb4a88400d89ba41d2004c0070036000437981370082008ca61800506c2002c1c09469067a006411d8b110b3227344a780111052031c0f0800d010238cc6988009041e11cc792853b07fa33a46f6860b1b3626749508e6c800f) (ReplayFast.packedGroup 2 0x3c027801300061bcc000800900162c24a8886f30002001c004800b1612207403d8083026e530c00d8005067a0064061872f26d6218436a8e41040a11ac00b802280170024005838100420004a618007000a1bcc00d86890d3a0cc416e89630dce2cec00c801517ee4ce41b0846b08fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35979 : (runProg 6 (evenMask 217) (s35979,get4 s35979 0) p35979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h16 h46 h64 h78 h79 h90 h91 h96 h103 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s35979 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,Z7343,(R u1 Z7 1)⟩,⟨Z970,(R Z4778 u78 78),Z970,Z970⟩,⟨(R u68 Z1851 68),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2707 124),Z6728,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4041 u78 78) u126 126),(R Z7472 u16 16),(R u68 Z171 68)⟩,⟨Z1125,(R (R Z4884 u78 78) u112 112),Z1125,Z1125⟩,⟨(R u103 Z2023 103),(R (R Z5785 u120 120) u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2930 121),Z6888,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u91 91),(R Z7682 u46 46),(R u1 Z398 1)⟩,⟨Z1363,(R (R Z5193 u90 90) u91 91),Z1363,Z1363⟩,⟨Z2196,Z6122,Z2196,Z2196⟩,⟨(R Z3233 u64 64),Z7044,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4626,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5338 u90 90) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2401,Z6409,Z2401,Z2401⟩,⟨Z3568,(R Z7193 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7399 u16 16),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R (R Z4799 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z5530 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R Z6760 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4158,Z7510,(R u65 Z214 65)⟩,⟨Z1165,Z5059,Z1165,Z1165⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5824 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z2946,Z6919,Z2946,Z2946⟩⟩,⟨⟨Z462,Z4374,Z7739,Z462⟩,⟨Z1472,(R (R Z5218 u91 91) u120 120),Z1472,Z1472⟩,⟨Z2232,Z6200,Z2232,Z2232⟩,⟨Z3357,(R (R Z7078 u16 16) u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4672 u112 112) u127 127),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1692 65),(R (R Z5388 u90 90) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6482,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3603,Z7220,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3880,(R Z7425 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4820 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,(R Z5565 u127 127),Z1955,Z1955⟩,⟨(R u53 Z2758 53),(R (R Z6789 u16 16) u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4198,Z7569,(R Z275 u78 78)⟩,⟨Z1205,(R Z5093 u91 91),Z1205,Z1205⟩,⟨(R u121 Z2128 121),(R (R Z5865 u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),(R Z6939 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4496,Z7788,(R (R Z545 u79 79) u91 91)⟩,⟨Z1500,(R Z5273 u120 120),Z1500,Z1500⟩,⟨(R Z2266 u60 60),Z6262,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3422,Z7128,Z3422,Z3422⟩⟩,⟨⟨Z859,(R Z4708 u127 127),Z859,Z859⟩,⟨Z1750,(R (R (R Z5417 u90 90) u126 126) u127 127),Z1750,Z1750⟩,⟨Z2600,Z6545,Z2600,Z2600⟩,⟨Z3674,Z7252,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3994 u78 78),(R (R Z7449 u16 16) u46 46),(R u4 Z153 4)⟩,⟨Z1105,(R (R Z4866 u78 78) u126 126),Z1105,Z1105⟩,⟨Z1975,(R Z5678 u126 126),Z1975,Z1975⟩,⟨(R u53 Z2821 53),Z6830,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4256 u90 90) u91 91),Z7620,(R u4 Z347 4)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5159,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2174,Z5998,Z2174,Z2174⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6982,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4587 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,(R (R Z5309 u120 120) u127 127),Z1564,Z1564⟩,⟨Z2325,(R (R Z6336 u16 16) u46 46),Z2325,Z2325⟩,⟨Z3493,(R Z7167 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R Z915 u90 90),(R Z4758 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u103 Z1803 103),(R (R Z5469 u91 91) u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2659,Z6634,Z2659,Z2659⟩,⟨Z3729,(R Z7295 u16 16),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R Z7358 u46 46),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R (R Z5498 u91 91) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),Z6737,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z175,(R (R Z4046 u78 78) u127 127),(R Z7477 u16 16),Z175⟩,⟨Z1129,(R Z4889 u78 78),Z1129,Z1129⟩,⟨(R u103 Z2027 103),(R (R Z5798 u112 112) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2934 121),(R Z6902 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4344 u91 91) u112 112),Z7695,(R u65 Z422 65)⟩,⟨Z1397,(R Z5199 u90 90),Z1397,Z1397⟩,⟨Z2212,Z6138,Z2212,Z2212⟩,⟨Z3317,Z7057,Z3317,Z3317⟩⟩,⟨⟨Z669,(R Z4642 u126 126),Z669,Z669⟩,⟨(R u96 Z1646 96),(R (R Z5359 u90 90) u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2407,Z6422,Z2407,Z2407⟩,⟨Z3579,(R Z7197 u16 16),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R Z7405 u16 16),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R (R Z4805 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R Z5547 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6770,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,Z4169,(R Z7518 u46 46),Z228⟩,⟨Z1172,(R Z5074 u90 90),Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R (R Z5839 u112 112) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),Z6926,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4406 u120 120),Z7751,(R (R Z487 u78 78) u90 90)⟩,⟨Z1478,Z5225,Z1478,Z1478⟩,⟨Z2236,Z6214,Z2236,Z2236⟩,⟨Z3375,Z7085,Z3375,Z3375⟩⟩,⟨⟨(R (R u15 Z727 15) u16 16),(R Z4679 u120 120),(R (R u15 Z727 15) u16 16),(R (R u15 Z727 15) u16 16)⟩,⟨Z1712,(R (R Z5395 u90 90) u126 126),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6502,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3632,Z7225,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R Z7431 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R (R Z4825 u78 78) u127 127),Z1076,Z1076⟩,⟨Z1963,(R (R Z5571 u112 112) u127 127),Z1963,Z1963⟩,⟨(R u53 Z2762 53),Z6797,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4222,Z7578,(R Z280 u78 78)⟩,⟨(R u96 Z1210 96),(R Z5097 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2151,Z5923,Z2151,Z2151⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6943 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4506 u126 126),Z7803,(R u4 Z555 4)⟩,⟨Z1508,(R Z5281 u120 120),Z1508,Z1508⟩,⟨(R u124 Z2276 124),(R Z6302 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3430,Z7134,Z3430,Z3430⟩⟩,⟨⟨Z875,(R (R Z4716 u120 120) u126 126),Z875,Z875⟩,⟨Z1761,(R Z5423 u91 91),Z1761,Z1761⟩,⟨Z2609,Z6557,Z2609,Z2609⟩,⟨Z3692,Z7259,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4012 u78 78),(R Z7454 u16 16),(R u4 Z158 4)⟩,⟨Z1113,(R Z4870 u78 78),Z1113,Z1113⟩,⟨(R u103 Z2007 103),(R (R Z5689 u112 112) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2869,(R Z6844 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4286 u90 90) u112 112),Z7643,(R u68 Z366 68)⟩,⟨Z1300,(R Z5173 u112 112),Z1300,Z1300⟩,⟨Z2180,Z6018,Z2180,Z2180⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6995,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z600 15),(R Z4596 u112 112),(R u15 Z600 15),(R u15 Z600 15)⟩,⟨Z1568,(R (R Z5319 u90 90) u91 91),Z1568,Z1568⟩,⟨Z2334,Z6350,Z2334,Z2334⟩,⟨Z3500,Z7178,Z3500,Z3500⟩⟩,⟨⟨Z928,(R Z4763 u78 78),Z928,Z928⟩,⟨Z1818,(R Z5475 u91 91),Z1818,Z1818⟩,⟨Z2665,(R Z6658 u46 46),Z2665,Z2665⟩,⟨Z3735,(R Z7299 u16 16),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3797,Z7363,(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R Z4790 u78 78) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6742,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4127 u90 90),(R (R Z7483 u16 16) u46 46),(R u1 Z182 1)⟩,⟨Z1136,(R (R Z4894 u78 78) u120 120),Z1136,Z1136⟩,⟨Z2044,(R Z5806 u127 127),Z2044,Z2044⟩,⟨(R u121 Z2938 121),Z6908,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4354 u91 91) u120 120),Z7709,(R u65 Z430 65)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5203 u90 90),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2220,Z6162,Z2220,Z2220⟩,⟨Z3327,(R Z7068 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z677 u46 46),(R Z4656 u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5375 u90 90) u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u15 Z2414 15),Z6454,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3586,Z7204,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R Z7411 u16 16),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,Z5553,Z1937,Z1937⟩,⟨(R u117 Z2750 117),(R Z6781 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z243,(R Z4175 u120 120),(R Z7527 u46 46),Z243⟩,⟨Z1179,(R (R Z5081 u90 90) u112 112),Z1179,Z1179⟩,⟨(R u121 Z2112 121),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6930,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z493,(R Z4419 u127 127),Z7760,Z493⟩,⟨Z1485,Z5229,Z1485,Z1485⟩,⟨Z2240,Z6224,Z2240,Z2240⟩,⟨Z3382,Z7098,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4690 u127 127),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1736,(R (R (R Z5401 u90 90) u112 112) u126 126),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6522,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3639,Z7235,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3982 u78 78),(R Z7438 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R (R Z4847 u78 78) u126 126),Z1090,Z1090⟩,⟨Z1967,(R Z5576 u127 127),Z1967,Z1967⟩,⟨(R u117 Z2789 117),Z6803,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4233,Z7585,(R u103 Z317 103)⟩,⟨(R u96 Z1222 96),Z5106,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2159 u46 46),Z5966,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3087 124),Z6962,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4562 u112 112),Z7818,(R u68 Z574 68)⟩,⟨Z1518,(R Z5293 u112 112),Z1518,Z1518⟩,⟨(R Z2290 u112 112),(R Z6312 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3456,(R Z7141 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z887,(R (R Z4720 u120 120) u127 127),Z887,Z887⟩,⟨Z1765,(R (R Z5430 u91 91) u127 127),Z1765,Z1765⟩,⟨Z2623,Z6570,Z2623,Z2623⟩,⟨Z3713,Z7263,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4023 u78 78) u112 112),(R Z7458 u16 16),(R u68 Z163 68)⟩,⟨Z1117,(R (R Z4875 u78 78) u127 127),Z1117,Z1117⟩,⟨(R u103 Z2011 103),(R Z5764 u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2883 u64 64),Z6851,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4294 u90 90),Z7647,(R u68 Z373 68)⟩,⟨Z1313,(R Z5179 u120 120),Z1313,Z1313⟩,⟨Z2185,Z6061,Z2185,Z2185⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7005 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z609,Z4604,Z609,Z609⟩,⟨(R u15 Z1572 15),(R (R (R Z5325 u90 90) u91 91) u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2345,Z6362,Z2345,Z2345⟩,⟨Z3534,(R Z7184 u46 46),Z3534,Z3534⟩⟩,⟨⟨Z941,(R (R Z4768 u78 78) u90 90),Z941,Z941⟩,⟨(R u4 Z1828 4),(R (R Z5480 u91 91) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,(R Z6694 u46 46),Z2672,Z2672⟩,⟨Z3756,(R (R Z7303 u16 16) u46 46),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7367,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R Z4794 u78 78) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),(R Z5525 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),Z6750,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4142,Z7502,(R u65 Z207 65)⟩,⟨Z1151,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1151,Z1151⟩,⟨(R Z2052 u39 39),(R (R Z5816 u126 126) u127 127),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2942 121),(R Z6913 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z452,(R (R Z4362 u91 91) u126 126),Z7733,Z452⟩,⟨Z1450,(R Z5208 u91 91),Z1450,Z1450⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨Z3351,(R Z7072 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4666 u112 112) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1659,(R (R Z5381 u90 90) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6466,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3594,Z7215,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R Z7416 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4816 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1950 u46 46),(R Z5559 u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2754 53),(R Z6785 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z251,(R Z4190 u90 90),Z7536,Z251⟩,⟨Z1186,(R (R Z5087 u90 90) u127 127),Z1186,Z1186⟩,⟨(R u121 Z2121 121),(R (R Z5858 u120 120) u126 126),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),(R Z6935 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z523,Z4482,Z7770,Z523⟩,⟨Z1496,(R Z5234 u127 127),Z1496,Z1496⟩,⟨Z2249,Z6253,Z2249,Z2249⟩,⟨Z3415,Z7115,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),(R Z4702 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5408 u90 90) u120 120),Z1743,Z1743⟩,⟨Z2582,Z6536,Z2582,Z2582⟩,⟨Z3645,Z7245,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3988 u78 78) u90 90),(R Z7442 u16 16),(R u4 Z144 4)⟩,⟨Z1100,(R (R Z4861 u78 78) u112 112),Z1100,Z1100⟩,⟨Z1971,(R (R Z5582 u120 120) u126 126),Z1971,Z1971⟩,⟨(R u53 Z2808 53),Z6821,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4250 u127 127),Z7595,(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R Z5114 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z5982,Z2164,Z2164⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6973,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4576 u120 120),Z7835,(R u68 Z583 68)⟩,⟨(R Z1524 u32 32),(R Z5302 u127 127),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R Z2319 u46 46),(R Z6322 u16 16),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3467,Z7149,Z3467,Z3467⟩⟩,⟨⟨Z903,(R (R Z4752 u78 78) u90 90),Z903,Z903⟩,⟨(R Z1790 u39 39),(R (R Z5453 u91 91) u127 127),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2646,Z6606,Z2646,Z2646⟩,⟨Z3722,Z7280,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4032 u78 78),(R Z7463 u16 16),(R u68 Z167 68)⟩,⟨Z1121,(R (R Z4879 u78 78) u120 120),Z1121,Z1121⟩,⟨(R u103 Z2018 103),(R (R Z5772 u112 112) u126 126),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2921 57),Z6860,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z384,(R (R Z4306 u90 90) u126 126),(R Z7656 u46 46),Z384⟩,⟨Z1348,(R Z5186 u127 127),Z1348,Z1348⟩,⟨Z2189,(R Z6088 u46 46),Z2189,Z2189⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7038 u16 16),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z645,(R Z4616 u126 126),Z645,Z645⟩,⟨(R u96 Z1635 96),(R Z5332 u90 90),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z6386 u46 46),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3550,(R Z7189 u16 16),Z3550,Z3550⟩⟩,⟨⟨Z966,(R Z4774 u78 78),Z966,Z966⟩,⟨(R u4 Z1836 4),(R (R Z5487 u91 91) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2692 u60 60),Z6719,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3763,Z7311,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3783,Z7353,(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R (R Z4780 u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5494 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2715 u120 120),(R Z6733 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4042 u78 78) u126 126),(R Z7474 u16 16),(R u68 Z172 68)⟩,⟨Z1126,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1126,Z1126⟩,⟨(R u103 Z2024 103),(R (R Z5788 u126 126) u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2931 121),Z6892,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4330 u91 91),Z7688,(R u65 Z415 65)⟩,⟨Z1364,(R Z5194 u90 90),Z1364,Z1364⟩,⟨Z2198,Z6126,Z2198,Z2198⟩,⟨(R Z3234 u64 64),(R Z7049 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z657,Z4629,Z657,Z657⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5339 u90 90) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2402,Z6410,Z2402,Z2402⟩,⟨Z3570,(R Z7194 u16 16),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R Z7400 u16 16),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R (R Z4801 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5531 u127 127),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2742 117),Z6761,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4162 u112 112),Z7512,(R u65 Z218 65)⟩,⟨Z1166,(R Z5071 u126 126),Z1166,Z1166⟩,⟨Z2083,(R (R Z5833 u120 120) u126 126),Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z6920,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z464,Z4382,Z7745,Z464⟩,⟨Z1473,(R (R Z5220 u91 91) u126 126),Z1473,Z1473⟩,⟨Z2233,Z6202,Z2233,Z2233⟩,⟨Z3359,(R Z7079 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z723 15),Z4673,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1694 65),(R (R Z5389 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6486,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,Z7221,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R Z7428 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4821 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,(R Z5567 u112 112),Z1957,Z1957⟩,⟨(R u53 Z2759 53),(R Z6790 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4206,(R Z7574 u46 46),(R Z276 u78 78)⟩,⟨(R Z1207 u32 32),(R Z5094 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2136,(R (R Z5868 u126 126) u127 127),Z2136,Z2136⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6940 u16 16),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z546,(R Z4498 u120 120),(R Z7791 u46 46),Z546⟩,⟨Z1505,(R Z5276 u127 127),Z1505,Z1505⟩,⟨(R Z2267 u60 60),(R Z6280 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3424,Z7131,Z3424,Z3424⟩⟩,⟨⟨Z864,(R (R Z4713 u120 120) u126 126),Z864,Z864⟩,⟨Z1752,(R Z5419 u91 91),Z1752,Z1752⟩,⟨Z2602,Z6549,Z2602,Z2602⟩,⟨Z3675,(R Z7253 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3996 u78 78),(R Z7450 u16 16),(R u4 Z154 4)⟩,⟨Z1107,(R (R Z4867 u78 78) u127 127),Z1107,Z1107⟩,⟨Z1976,(R Z5679 u127 127),Z1976,Z1976⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6839,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4258 u90 90),Z7633,(R u4 Z353 4)⟩,⟨Z1289,(R Z5161 u120 120),Z1289,Z1289⟩,⟨Z2175,Z6002,Z2175,Z2175⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6983,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4590,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1565 15),(R (R Z5312 u126 126) u127 127),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2328,(R Z6338 u16 16),Z2328,Z2328⟩,⟨Z3495,Z7170,Z3495,Z3495⟩⟩,⟨⟨(R Z916 u90 90),(R Z4759 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1805,(R (R Z5471 u91 91) u126 126),Z1805,Z1805⟩,⟨Z2660,(R Z6638 u46 46),Z2660,Z2660⟩,⟨Z3730,(R Z7296 u16 16),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,Z7359,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z4785 u78 78) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R (R Z5499 u91 91) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6738,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4048 u78 78) u127 127),(R (R Z7479 u16 16) u46 46),(R u1 Z176 1)⟩,⟨Z1130,(R (R Z4890 u78 78) u120 120),Z1130,Z1130⟩,⟨(R u103 Z2028 103),(R (R Z5800 u112 112) u126 126),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2935 121),Z6904,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4346 u91 91),Z7699,(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),(R Z5200 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2214,Z6142,Z2214,Z2214⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4650 u112 112),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5361 u90 90) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u15 Z2408 15),Z6442,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3581,(R (R Z7198 u16 16) u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R (R Z7407 u16 16) u46 46),(R u65 Z30 65)⟩,⟨Z1018,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1018,Z1018⟩,⟨(R u117 Z1917 117),(R Z5549 u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),(R Z6775 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z230,Z4170,Z7520,Z230⟩,⟨Z1176,(R Z5076 u90 90),Z1176,Z1176⟩,⟨(R u57 Z2097 57),(R (R Z5843 u112 112) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2955 57),Z6927,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4414 u126 126),(R Z7755 u46 46),(R Z490 u90 90)⟩,⟨Z1479,Z5226,Z1479,Z1479⟩,⟨Z2237,(R Z6218 u46 46),Z2237,Z2237⟩,⟨Z3376,Z7086,Z3376,Z3376⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z4680 u120 120),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1729,(R (R Z5397 u90 90) u112 112),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6506,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3633,Z7228,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R Z7432 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R Z4840 u78 78),Z1082,Z1082⟩,⟨Z1964,Z5572,Z1964,Z1964⟩,⟨(R u53 Z2763 53),Z6798,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,(R Z4226 u112 112),Z7579,Z281⟩,⟨(R u96 Z1213 96),(R (R Z5098 u91 91) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2152,Z5954,Z2152,Z2152⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6944 u16 16),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4508 u126 126),Z7806,(R u4 Z560 4)⟩,⟨Z1509,(R Z5284 u127 127),Z1509,Z1509⟩,⟨(R u124 Z2278 124),(R Z6306 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3441,Z7135,Z3441,Z3441⟩⟩,⟨⟨Z879,(R (R Z4717 u120 120) u127 127),Z879,Z879⟩,⟨Z1762,(R (R Z5424 u91 91) u112 112),Z1762,Z1762⟩,⟨Z2610,Z6560,Z2610,Z2610⟩,⟨Z3696,Z7260,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4013 u78 78),(R Z7455 u16 16),(R u68 Z160 68)⟩,⟨Z1114,(R Z4871 u78 78),Z1114,Z1114⟩,⟨(R u103 Z2008 103),(R (R Z5703 u120 120) u126 126),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2878,Z6845,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),(R Z4290 u90 90),Z7644,(R u68 Z367 68)⟩,⟨Z1302,(R (R Z5174 u112 112) u120 120),Z1302,Z1302⟩,⟨Z2181,(R Z6042 u16 16),Z2181,Z2181⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6998,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z601 15),Z4598,(R u15 Z601 15),(R u15 Z601 15)⟩,⟨(R u15 Z1569 15),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2336,Z6354,Z2336,Z2336⟩,⟨Z3503,Z7179,Z3503,Z3503⟩⟩,⟨⟨Z935,(R (R Z4764 u78 78) u120 120),Z935,Z935⟩,⟨(R u4 Z1822 4),(R Z5476 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z6666,Z2666,Z2666⟩,⟨Z3737,(R Z7300 u16 16),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,Z7364,(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R (R Z4791 u78 78) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1877 53),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2731 53),(R Z6744 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4129 u91 91),(R (R Z7484 u16 16) u46 46),(R u1 Z186 1)⟩,⟨Z1137,(R (R Z4896 u78 78) u126 126),Z1137,Z1137⟩,⟨Z2045,(R Z5810 u127 127),Z2045,Z2045⟩,⟨(R u121 Z2939 121),Z6910,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4355 u91 91) u120 120),Z7720,(R u65 Z431 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z5204 u90 90) u120 120),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2221,(R Z6174 u16 16),Z2221,Z2221⟩,⟨Z3331,(R Z7069 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4657 u112 112) u120 120),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5376 u90 90),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u15 Z2417 15),Z6455,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3589,Z7205,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7412 u16 16),(R u65 Z34 65)⟩,⟨(R u53 Z1033 53),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1945 u46 46),Z5554,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),(R Z6782 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z248,(R Z4182 u126 126),Z7528,Z248⟩,⟨Z1180,(R Z5082 u90 90),Z1180,Z1180⟩,⟨(R u121 Z2115 121),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2980 121),(R Z6932 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4474,(R Z7763 u46 46),(R u15 Z499 15)⟩,⟨Z1487,Z5230,Z1487,Z1487⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,⟨Z3385,Z7108,Z3385,Z3385⟩⟩,⟨⟨Z811,(R Z4692 u127 127),Z811,Z811⟩,⟨Z1738,(R (R (R Z5402 u90 90) u112 112) u127 127),Z1738,Z1738⟩,⟨Z2560,Z6526,Z2560,Z2560⟩,⟨Z3641,Z7238,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3984 u78 78),(R Z7439 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R (R Z4848 u78 78) u127 127),Z1093,Z1093⟩,⟨Z1968,(R Z5577 u120 120),Z1968,Z1968⟩,⟨(R (R Z2805 u120 120) u126 126),Z6809,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4238 u120 120),Z7586,(R u103 Z323 103)⟩,⟨(R Z1231 u120 120),(R Z5108 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2161 u46 46),(R Z5970 u16 16),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3088 124),(R Z6967 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4566,Z7821,(R u68 Z577 68)⟩,⟨Z1519,(R (R Z5294 u112 112) u120 120),Z1519,Z1519⟩,⟨Z2295,(R Z6314 u16 16),Z2295,Z2295⟩,⟨Z3458,Z7142,Z3458,Z3458⟩⟩,⟨⟨Z888,(R (R Z4729 u126 126) u127 127),Z888,Z888⟩,⟨(R Z1787 u39 39),(R Z5445 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2634,(R Z6588 u46 46),Z2634,Z2634⟩,⟨Z3716,Z7269,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4024 u78 78) u112 112),(R Z7459 u16 16),(R u68 Z164 68)⟩,⟨Z1118,(R (R Z4876 u78 78) u112 112),Z1118,Z1118⟩,⟨(R u103 Z2012 103),(R Z5766 u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2914 57),(R Z6852 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4295 u90 90),(R Z7648 u46 46),(R u68 Z377 68)⟩,⟨Z1344,(R Z5181 u126 126),Z1344,Z1344⟩,⟨Z2186,Z6070,Z2186,Z2186⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7006,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4606 u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1573 15),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2346,Z6366,Z2346,Z2346⟩,⟨Z3540,Z7185,Z3540,Z3540⟩⟩,⟨⟨Z950,(R (R Z4769 u78 78) u91 91),Z950,Z950⟩,⟨(R u4 Z1831 4),(R (R Z5481 u91 91) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,(R Z6716 u16 16),Z2678,Z2678⟩,⟨Z3758,(R Z7304 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,Z7368,(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4795 u78 78) u90 90) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5526,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2738 117),Z6751,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4143,Z7503,(R u65 Z208 65)⟩,⟨Z1158,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1158,Z1158⟩,⟨(R Z2053 u39 39),(R (R Z5819 u112 112) u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2943 121),Z6914,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z453,(R (R Z4363 u91 91) u126 126),Z7735,Z453⟩,⟨Z1469,(R Z5210 u91 91),Z1469,Z1469⟩,⟨Z2226,Z6186,Z2226,Z2226⟩,⟨Z3352,(R Z7073 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4667 u112 112) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u1 Z1663 1),(R (R Z5383 u90 90) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6470,Z2459,Z2459⟩,⟨Z3595,Z7216,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R (R Z7419 u16 16) u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4817 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,Z5561,Z1951,Z1951⟩,⟨(R u53 Z2755 53),(R Z6786 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z254,(R Z4192 u90 90),(R Z7561 u46 46),Z254⟩,⟨Z1195,(R Z5088 u91 91),Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R (R Z5859 u120 120) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R Z6936 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4486 u112 112),Z7773,(R (R Z540 u79 79) u91 91)⟩,⟨Z1497,(R Z5257 u127 127),Z1497,Z1497⟩,⟨(R Z2263 u60 60),Z6256,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3417,Z7118,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R Z4704 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R Z5411 u90 90) u127 127),Z1744,Z1744⟩,⟨Z2585,Z6537,Z2585,Z2585⟩,⟨Z3647,Z7248,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3989 u78 78) u91 91),(R Z7444 u16 16),(R u4 Z145 4)⟩,⟨Z1101,(R Z4862 u78 78),Z1101,Z1101⟩,⟨Z1972,(R (R Z5583 u120 120) u127 127),Z1972,Z1972⟩,⟨(R u53 Z2810 53),(R Z6825 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4251 u127 127),Z7599,(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R Z5134 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,Z5986,Z2166,Z2166⟩,⟨(R u124 Z3092 124),Z6976,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4582 u126 126),(R Z7837 u46 46),(R u68 Z586 68)⟩,⟨(R u96 Z1528 96),(R Z5303 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2321,(R Z6326 u16 16),Z2321,Z2321⟩,⟨Z3488,(R Z7159 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4753 u78 78) u91 91),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u103 Z1792 103),(R Z5464 u91 91),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2647,Z6610,Z2647,Z2647⟩,⟨Z3725,(R Z7287 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4034 u78 78) u120 120),(R Z7465 u16 16),(R u68 Z168 68)⟩,⟨Z1122,(R (R Z4881 u78 78) u126 126),Z1122,Z1122⟩,⟨(R u103 Z2020 103),(R (R Z5773 u112 112) u127 127),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z2922 57),Z6861,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z387,(R (R Z4310 u90 90) u127 127),Z7657,Z387⟩,⟨Z1349,(R (R Z5188 u120 120) u126 126),Z1349,Z1349⟩,⟨Z2191,Z6094,Z2191,Z2191⟩,⟨(R (R Z3182 u46 46) u64 64),Z7040,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4618 u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5333 u90 90) u112 112),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6390,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3551,(R Z7190 u16 16),Z3551,Z3551⟩⟩,⟨⟨(R Z967 u91 91),(R Z4775 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5488 u91 91) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2694 124),Z6721,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3775,Z7323,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,Z7356,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R (R Z4782 u78 78) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z5495 u91 91) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z6734,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4043 u78 78) u126 126),(R (R Z7475 u16 16) u46 46),(R u68 Z173 68)⟩,⟨Z1127,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1127,Z1127⟩,⟨(R u103 Z2025 103),(R Z5789 u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2932 121),(R Z6897 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4334 u91 91),(R Z7693 u46 46),(R u65 Z418 65)⟩,⟨Z1367,(R Z5196 u90 90),Z1367,Z1367⟩,⟨Z2207,Z6129,Z2207,Z2207⟩,⟨(R Z3235 u64 64),Z7050,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z658,Z4630,Z658,Z658⟩,⟨(R u96 Z1644 96),(R Z5353 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2404,Z6414,Z2404,Z2404⟩,⟨Z3574,(R Z7195 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R Z7401 u16 16),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R (R Z4803 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5545,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2743 117),(R Z6764 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4166,Z7513,(R u65 Z219 65)⟩,⟨Z1167,(R Z5072 u127 127),Z1167,Z1167⟩,⟨(R u57 Z2086 57),(R (R Z5834 u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z6922,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z466,(R Z4394 u112 112),Z7746,Z466⟩,⟨Z1475,(R (R Z5221 u91 91) u127 127),Z1475,Z1475⟩,⟨Z2234,Z6206,Z2234,Z2234⟩,⟨Z3372,(R Z7080 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z724 15),Z4676,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1700 65),(R (R Z5390 u90 90) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6493,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3620,(R Z7223 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7429 u16 16),Z88⟩,⟨(R u117 Z1067 117),(R (R Z4822 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,(R (R Z5568 u112 112) u120 120),Z1961,Z1961⟩,⟨(R u53 Z2760 53),(R Z6791 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z277,Z4214,Z7575,Z277⟩,⟨(R Z1208 u32 32),(R (R Z5095 u91 91) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2140,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2140,Z2140⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6941 u16 16),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4499 u120 120),Z7794,(R u4 Z548 4)⟩,⟨Z1506,Z5277,Z1506,Z1506⟩,⟨(R Z2268 u60 60),(R Z6294 u16 16),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3427,Z7132,Z3427,Z3427⟩⟩,⟨⟨Z866,(R (R Z4714 u120 120) u126 126),Z866,Z866⟩,⟨Z1755,(R Z5421 u91 91),Z1755,Z1755⟩,⟨Z2607,(R Z6553 u46 46),Z2607,Z2607⟩,⟨Z3690,Z7254,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4004 u78 78),(R Z7451 u16 16),(R u4 Z156 4)⟩,⟨Z1108,(R Z4868 u78 78),Z1108,Z1108⟩,⟨(R u103 Z2004 103),(R Z5683 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2845 117),Z6842,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4266 u90 90),Z7640,(R u68 Z361 68)⟩,⟨Z1296,(R Z5163 u126 126),Z1296,Z1296⟩,⟨Z2177,Z6006,Z2177,Z2177⟩,⟨(R u124 Z3098 124),Z6989,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z595,(R Z4593 u112 112),Z595,Z595⟩,⟨Z1566,(R (R Z5313 u90 90) u91 91),Z1566,Z1566⟩,⟨Z2330,(R Z6340 u16 16),Z2330,Z2330⟩,⟨Z3496,(R Z7173 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z917,(R Z4760 u78 78),Z917,Z917⟩,⟨(R u103 Z1808 103),(R (R Z5472 u91 91) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2661,Z6642,Z2661,Z2661⟩,⟨Z3732,(R Z7297 u16 16),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,Z7360,(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R Z4787 u78 78) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R Z5502 u91 91) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z6739,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4122,(R Z7480 u16 16),(R u1 Z180 1)⟩,⟨Z1134,(R (R Z4892 u78 78) u126 126),Z1134,Z1134⟩,⟨(R u103 Z2029 103),(R (R Z5801 u112 112) u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2936 121),Z6905,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4349 u91 91),(R Z7701 u46 46),(R u65 Z427 65)⟩,⟨(R Z1418 u60 60),(R (R Z5201 u90 90) u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2215,(R Z6154 u46 46),Z2215,Z2215⟩,⟨Z3321,Z7060,Z3321,Z3321⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4653 u112 112),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5373 u90 90),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u15 Z2411 15),Z6450,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3583,(R Z7199 u16 16),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7408 u16 16),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4807 u78 78) u91 91),Z1023,Z1023⟩,⟨Z1924,(R Z5550 u127 127),Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R Z6779 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z237,Z4171,Z7522,Z237⟩,⟨Z1177,(R Z5078 u90 90),Z1177,Z1177⟩,⟨(R u57 Z2100 57),(R (R Z5845 u112 112) u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2956 57),(R Z6928 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4417 u127 127),Z7756,(R (R Z491 u78 78) u90 90)⟩,⟨Z1481,Z5227,Z1481,Z1481⟩,⟨Z2238,(R Z6220 u46 46),Z2238,Z2238⟩,⟨Z3378,(R Z7091 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4686 u126 126),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨Z1734,(R (R Z5398 u90 90) u112 112),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6510,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,Z7229,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R Z7434 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R (R Z4842 u78 78) u112 112),Z1087,Z1087⟩,⟨Z1965,(R Z5573 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2785 117),Z6799,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4228 u112 112),Z7582,(R Z304 u39 39)⟩,⟨(R u96 Z1216 96),(R (R Z5100 u91 91) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2157 u46 46),Z5958,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6947,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4510 u127 127),Z7810,(R u4 Z561 4)⟩,⟨Z1510,(R Z5291 u127 127),Z1510,Z1510⟩,⟨(R u124 Z2282 124),(R Z6309 u16 16),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3451,Z7139,Z3451,Z3451⟩⟩,⟨⟨Z882,(R (R Z4718 u120 120) u127 127),Z882,Z882⟩,⟨Z1763,(R (R Z5427 u91 91) u120 120),Z1763,Z1763⟩,⟨Z2611,Z6561,Z2611,Z2611⟩,⟨Z3707,(R Z7261 u46 46),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4016 u78 78),(R Z7456 u16 16),(R u68 Z161 68)⟩,⟨Z1115,(R (R Z4872 u78 78) u120 120),Z1115,Z1115⟩,⟨(R u103 Z2009 103),(R (R Z5704 u120 120) u127 127),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2880 u64 64),Z6846,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4292 u90 90),Z7645,(R u68 Z371 68)⟩,⟨Z1305,(R (R Z5176 u112 112) u126 126),Z1305,Z1305⟩,⟨Z2183,(R Z6044 u16 16),Z2183,Z2183⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7003,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z602 15),Z4600,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u15 Z1570 15),(R (R Z5321 u90 90) u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2342,Z6358,Z2342,Z2342⟩,⟨Z3505,Z7182,Z3505,Z3505⟩⟩,⟨⟨Z938,(R (R Z4766 u78 78) u126 126),Z938,Z938⟩,⟨(R u4 Z1825 4),(R (R Z5477 u91 91) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z6678,Z2667,Z2667⟩,⟨Z3739,(R Z7301 u16 16),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,Z7365,(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),Z5522,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),Z6746,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4130 u91 91),(R Z7486 u16 16),(R u65 Z202 65)⟩,⟨Z1141,(R (R Z4897 u78 78) u127 127),Z1141,Z1141⟩,⟨Z2047,(R (R Z5812 u120 120) u126 126),Z2047,Z2047⟩,⟨(R u121 Z2940 121),Z6911,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R (R Z4356 u91 91) u120 120),Z7724,Z436⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z5206 u90 90) u126 126),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2222,(R Z6176 u16 16),Z2222,Z2222⟩,⟨Z3337,(R Z7070 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4658 u112 112) u120 120),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5378 u90 90) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u15 Z2420 15),Z6456,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3591,(R Z7211 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R Z7413 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1946 u46 46),(R Z5557 u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2752 117),(R Z6783 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z249,(R Z4186 u127 127),Z7533,Z249⟩,⟨Z1181,(R (R Z5084 u90 90) u120 120),Z1181,Z1181⟩,⟨(R u121 Z2117 121),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2999,(R Z6933 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z512 15),Z4478,(R Z7764 u46 46),(R u15 Z512 15)⟩,⟨Z1490,(R Z5231 u120 120),Z1490,Z1490⟩,⟨Z2242,(R Z6234 u16 16),Z2242,Z2242⟩,⟨Z3412,Z7109,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z4693 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R (R Z5404 u90 90) u120 120),Z1739,Z1739⟩,⟨Z2576,Z6533,Z2576,Z2576⟩,⟨Z3642,Z7242,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3986 u78 78) u90 90),(R (R Z7440 u16 16) u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,(R Z4859 u78 78),Z1095,Z1095⟩,⟨Z1969,(R Z5579 u126 126),Z1969,Z1969⟩,⟨Z2806,Z6819,Z2806,Z2806⟩⟩,⟨⟨(R Z328 u79 79),(R Z4240 u120 120),Z7588,(R Z328 u79 79)⟩,⟨Z1235,(R Z5111 u120 120),Z1235,Z1235⟩,⟨(R Z2162 u46 46),Z5974,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6968,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4572,Z7825,(R u68 Z580 68)⟩,⟨Z1520,(R (R Z5296 u112 112) u126 126),Z1520,Z1520⟩,⟨(R Z2316 u46 46),(R Z6316 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3460,Z7146,Z3460,Z3460⟩⟩,⟨⟨Z891,(R (R Z4730 u126 126) u127 127),Z891,Z891⟩,⟨(R Z1788 u39 39),(R (R Z5450 u91 91) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2635,Z6594,Z2635,Z2635⟩,⟨Z3718,Z7275,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4028 u78 78),(R Z7461 u16 16),(R u68 Z165 68)⟩,⟨Z1119,(R Z4877 u78 78),Z1119,Z1119⟩,⟨(R u103 Z2013 103),(R Z5767 u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2917 57),Z6853,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4296 u90 90),Z7649,(R u68 Z378 68)⟩,⟨Z1346,(R Z5182 u127 127),Z1346,Z1346⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R (R Z3179 u46 46) u64 64),Z7007,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z624,(R Z4608 u120 120),Z624,Z624⟩,⟨(R u96 Z1581 96),(R Z5328 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2347,Z6370,Z2347,Z2347⟩,⟨Z3546,Z7186,Z3546,Z3546⟩⟩,⟨⟨Z956,(R Z4770 u78 78),Z956,Z956⟩,⟨(R u4 Z1833 4),(R Z5482 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2689,Z6717,Z2689,Z2689⟩,⟨Z3759,(R Z7305 u16 16),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R Z7392 u46 46),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4797 u78 78) u90 90) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z5527,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z6754,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4150,(R Z7508 u46 46),(R u65 Z212 65)⟩,⟨Z1161,(R Z5057 u90 90),Z1161,Z1161⟩,⟨(R u103 Z2057 103),(R (R Z5821 u112 112) u126 126),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2944 121),Z6915,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z459,(R (R Z4366 u91 91) u127 127),(R Z7737 u46 46),Z459⟩,⟨Z1470,(R Z5212 u91 91),Z1470,Z1470⟩,⟨Z2228,Z6193,Z2228,Z2228⟩,⟨Z3353,(R Z7076 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4668 u112 112) u126 126),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1680,(R Z5384 u90 90),Z1680,Z1680⟩,⟨(R (R Z2475 u46 46) u64 64),Z6474,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3596,Z7217,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R Z7423 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4818 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,(R Z5562 u120 120),Z1952,Z1952⟩,⟨(R u53 Z2756 53),(R Z6787 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z264,(R Z4194 u91 91),Z7567,Z264⟩,⟨Z1198,(R Z5090 u91 91),Z1198,Z1198⟩,⟨(R u121 Z2125 121),(R (R Z5862 u126 126) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z6937 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4493,Z7784,(R Z543 u91 91)⟩,⟨Z1498,Z5268,Z1498,Z1498⟩,⟨Z2264,Z6258,Z2264,Z2264⟩,⟨Z3418,Z7119,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z849 65),(R Z4705 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R (R (R Z5413 u90 90) u120 120) u126 126),Z1746,Z1746⟩,⟨Z2598,Z6538,Z2598,Z2598⟩,⟨Z3649,Z7250,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3990 u78 78) u91 91),(R Z7447 u16 16),(R u4 Z147 4)⟩,⟨Z1102,(R Z4863 u78 78),Z1102,Z1102⟩,⟨Z1973,(R (R Z5586 u126 126) u127 127),Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z6826,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4252 u127 127),(R Z7601 u46 46),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z5153 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2169,Z5989,Z2169,Z2169⟩,⟨(R u124 Z3093 124),(R Z6978 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4584 u126 126),(R Z7849 u46 46),(R u68 Z587 68)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5306 u127 127),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨Z2322,(R Z6330 u16 16),Z2322,Z2322⟩,⟨Z3489,Z7160,Z3489,Z3489⟩⟩,⟨⟨Z913,(R Z4754 u78 78),Z913,Z913⟩,⟨(R u103 Z1796 103),(R Z5465 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2648,(R Z6614 u46 46),Z2648,Z2648⟩,⟨Z3726,Z7290,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4035 u78 78) u120 120),(R Z7466 u16 16),(R u68 Z169 68)⟩,⟨Z1123,(R (R Z4882 u78 78) u127 127),Z1123,Z1123⟩,⟨(R u103 Z2021 103),(R Z5778 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2928 57),(R Z6878 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4311 u90 90) u127 127),Z7662,(R u1 Z389 1)⟩,⟨Z1351,(R (R Z5189 u120 120) u127 127),Z1351,Z1351⟩,⟨Z2193,(R Z6110 u16 16),Z2193,Z2193⟩,⟨(R Z3183 u46 46),Z7042,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4620 u127 127),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R Z5335 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6394,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3563,(R Z7191 u16 16),Z3563,Z3563⟩⟩,⟨⟨(R Z968 u91 91),(R Z4776 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2701 124),Z6722,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3776,Z7333,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3787,Z7357,(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R (R Z4783 u78 78) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R (R Z5497 u91 91) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),Z6736,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4044 u78 78) u126 126),(R Z7476 u16 16),(R u68 Z174 68)⟩,⟨Z1128,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1128,Z1128⟩,⟨(R u103 Z2026 103),(R Z5795 u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2933 121),Z6901,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4342 u91 91) u112 112),Z7694,(R u65 Z421 65)⟩,⟨Z1394,(R Z5198 u90 90),Z1394,Z1394⟩,⟨Z2210,Z6130,Z2210,Z2210⟩,⟨Z3237,(R Z7053 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z660,(R Z4634 u120 120),Z660,Z660⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5354 u90 90),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u15 Z2405 15),Z6418,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3575,(R Z7196 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R Z7402 u16 16),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R (R Z4804 u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5546,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2744 117),Z6768,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,Z4167,Z7517,Z225⟩,⟨Z1169,(R (R Z5073 u90 90) u91 91),Z1169,Z1169⟩,⟨(R u57 Z2089 57),(R (R Z5837 u126 126) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),Z6923,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z470,Z4398,Z7749,Z470⟩,⟨Z1476,Z5223,Z1476,Z1476⟩,⟨Z2235,Z6210,Z2235,Z2235⟩,⟨Z3373,Z7083,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z725 15),(R Z4678 u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1706,(R (R Z5393 u90 90) u120 120),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6494,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3625,Z7224,Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R (R Z7430 u16 16) u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4824 u78 78) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,(R (R Z5570 u112 112) u126 126),Z1962,Z1962⟩,⟨(R u53 Z2761 53),Z6796,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4218,Z7576,(R Z279 u78 78)⟩,⟨Z1209,(R Z5096 u91 91),Z1209,Z1209⟩,⟨Z2145,Z5914,Z2145,Z2145⟩,⟨(R u121 Z3039 121),(R (R Z6942 u16 16) u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4500 u120 120),Z7797,(R u4 Z554 4)⟩,⟨Z1507,(R Z5278 u112 112),Z1507,Z1507⟩,⟨(R u124 Z2271 124),(R Z6298 u16 16),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3428,(R Z7133 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z869,(R (R Z4715 u120 120) u126 126),Z869,Z869⟩,⟨Z1760,(R Z5422 u91 91),Z1760,Z1760⟩,⟨Z2608,(R Z6554 u46 46),Z2608,Z2608⟩,⟨Z3691,Z7255,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4010 u78 78),(R Z7453 u16 16),(R u4 Z157 4)⟩,⟨Z1110,(R (R Z4869 u78 78) u112 112),Z1110,Z1110⟩,⟨(R u103 Z2005 103),(R Z5686 u127 127),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6843,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4274 u90 90),Z7641,(R u68 Z365 68)⟩,⟨Z1299,(R Z5164 u127 127),Z1299,Z1299⟩,⟨Z2178,Z6010,Z2178,Z2178⟩,⟨(R u124 Z3102 124),Z6992,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z599,(R Z4594 u112 112),Z599,Z599⟩,⟨(R u15 Z1567 15),(R (R Z5317 u90 90) u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2332,(R Z6342 u16 16),Z2332,Z2332⟩,⟨Z3498,Z7176,Z3498,Z3498⟩⟩,⟨⟨Z922,(R (R Z4761 u78 78) u112 112),Z922,Z922⟩,⟨Z1815,(R (R Z5474 u91 91) u112 112),Z1815,Z1815⟩,⟨Z2663,Z6654,Z2663,Z2663⟩,⟨Z3733,(R Z7298 u16 16),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,Z7362,(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R Z4789 u78 78) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),Z6740,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4126 u90 90),(R Z7481 u16 16),(R u1 Z181 1)⟩,⟨Z1135,(R (R Z4893 u78 78) u127 127),Z1135,Z1135⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,⟨(R u121 Z2937 121),Z6907,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4350 u91 91),Z7702,(R u65 Z428 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5202 u90 90),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2216,Z6158,Z2216,Z2216⟩,⟨Z3323,(R Z7064 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4654 u112 112),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u96 Z1649 96),(R Z5374 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2413,Z6453,Z2413,Z2413⟩,⟨Z3585,(R Z7200 u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7409 u16 16),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R Z4808 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1928,(R Z5552 u112 112),Z1928,Z1928⟩,⟨(R u117 Z2749 117),(R Z6780 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z242,(R Z4174 u120 120),Z7525,Z242⟩,⟨Z1178,(R Z5080 u90 90),Z1178,Z1178⟩,⟨(R u57 Z2102 57),(R (R Z5846 u112 112) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6929,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4418 u127 127),Z7757,(R (R Z492 u78 78) u90 90)⟩,⟨Z1484,(R Z5228 u112 112),Z1484,Z1484⟩,⟨Z2239,Z6222,Z2239,Z2239⟩,⟨Z3380,Z7096,Z3380,Z3380⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z4688 u126 126),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨Z1735,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6518 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3637,(R Z7234 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3978 u78 78),(R Z7435 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R (R Z4845 u78 78) u120 120),Z1088,Z1088⟩,⟨Z1966,(R Z5575 u126 126),Z1966,Z1966⟩,⟨(R u117 Z2786 117),Z6800,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z310,Z4230,(R Z7584 u46 46),Z310⟩,⟨(R u96 Z1219 96),(R (R Z5101 u91 91) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2158 u46 46),Z5962,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3086 124),Z6949,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4556,(R Z7812 u46 46),(R u4 Z566 4)⟩,⟨Z1517,(R Z5292 u112 112),Z1517,Z1517⟩,⟨(R u124 Z2284 124),(R Z6310 u16 16),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3452,Z7140,Z3452,Z3452⟩⟩,⟨⟨Z885,(R (R Z4719 u120 120) u127 127),Z885,Z885⟩,⟨Z1764,(R (R Z5429 u91 91) u126 126),Z1764,Z1764⟩,⟨Z2613,Z6562,Z2613,Z2613⟩,⟨Z3710,Z7262,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4022 u78 78) u112 112),(R (R Z7457 u16 16) u46 46),(R u68 Z162 68)⟩,⟨Z1116,(R (R Z4874 u78 78) u126 126),Z1116,Z1116⟩,⟨(R u103 Z2010 103),(R Z5760 u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2881 u64 64),Z6850,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4293 u90 90),Z7646,(R u68 Z372 68)⟩,⟨Z1310,(R (R Z5177 u112 112) u127 127),Z1310,Z1310⟩,⟨Z2184,Z6054,Z2184,Z2184⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7004,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z603 15),Z4602,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1571,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1571,Z1571⟩,⟨Z2344,Z6361,Z2344,Z2344⟩,⟨Z3531,Z7183,Z3531,Z3531⟩⟩,⟨⟨Z940,(R (R Z4767 u78 78) u127 127),Z940,Z940⟩,⟨(R u4 Z1827 4),(R (R Z5479 u91 91) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,(R Z6690 u46 46),Z2669,Z2669⟩,⟨Z3741,(R Z7302 u16 16),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R Z7366 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z4793 u78 78) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),Z5524,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),(R Z6749 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4134,Z7501,(R u65 Z206 65)⟩,⟨Z1146,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1146,Z1146⟩,⟨Z2050,(R (R Z5813 u120 120) u127 127),Z2050,Z2050⟩,⟨(R u121 Z2941 121),Z6912,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,(R (R Z4361 u91 91) u126 126),(R Z7727 u46 46),Z440⟩,⟨Z1447,(R (R Z5207 u90 90) u127 127),Z1447,Z1447⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨Z3341,(R Z7071 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4660 u112 112) u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1653 96),(R (R Z5380 u90 90) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u103 Z2438 103),Z6462,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3593,Z7212,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R Z7414 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4814 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R Z5558 u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2753,(R Z6784 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z250,(R Z4187 u127 127),(R Z7535 u46 46),Z250⟩,⟨Z1182,(R (R Z5086 u90 90) u126 126),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5856 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3010 57),(R Z6934 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,Z4480,Z7766,Z517⟩,⟨Z1495,(R Z5233 u126 126),Z1495,Z1495⟩,⟨Z2243,(R Z6236 u16 16),Z2243,Z2243⟩,⟨Z3413,Z7110,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R Z4701 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R (R Z5407 u90 90) u127 127),Z1740,Z1740⟩,⟨Z2581,Z6534,Z2581,Z2581⟩,⟨Z3644,(R Z7244 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z3987 u78 78) u90 90),(R Z7441 u16 16),(R u4 Z143 4)⟩,⟨Z1098,(R Z4860 u78 78),Z1098,Z1098⟩,⟨Z1970,(R Z5580 u127 127),Z1970,Z1970⟩,⟨(R u53 Z2807 53),Z6820,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R Z4246 u126 126),Z7594,Z334⟩,⟨(R u57 Z1239 57),(R Z5113 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2163,Z5978,Z2163,Z2163⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6972,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4574 u120 120),(R Z7833 u46 46),(R u68 Z581 68)⟩,⟨(R Z1521 u32 32),(R (R Z5297 u112 112) u127 127),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2318 u46 46),(R Z6318 u16 16),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3465,(R Z7148 u46 46),Z3465,Z3465⟩⟩,⟨⟨Z897,(R (R Z4731 u126 126) u127 127),Z897,Z897⟩,⟨Z1789,(R (R Z5452 u91 91) u126 126),Z1789,Z1789⟩,⟨Z2639,Z6602,Z2639,Z2639⟩,⟨Z3719,(R Z7279 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4029 u78 78),(R Z7462 u16 16),(R u68 Z166 68)⟩,⟨Z1120,(R Z4878 u78 78),Z1120,Z1120⟩,⟨(R u103 Z2016 103),(R (R Z5770 u112 112) u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2918 57),Z6857,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4298 u90 90) u120 120),Z7650,(R u68 Z379 68)⟩,⟨Z1347,(R Z5185 u126 126),Z1347,Z1347⟩,⟨Z2188,(R Z6086 u46 46),Z2188,Z2188⟩,⟨(R Z3180 u64 64),(R Z7031 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z644,(R Z4614 u126 126),Z644,Z644⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5331 u90 90),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2379,Z6374,Z2379,Z2379⟩,⟨Z3547,(R Z7188 u16 16),Z3547,Z3547⟩⟩,⟨⟨(R Z964 u91 91),(R Z4772 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),(R (R Z5484 u91 91) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2690 u60 60),Z6718,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3762,Z7310,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R Z7398 u16 16),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4798 u78 78) u90 90) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),(R Z5528 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z6755,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4154,Z7509,(R u65 Z213 65)⟩,⟨Z1163,(R Z5058 u91 91),Z1163,Z1163⟩,⟨(R u103 Z2060 103),(R (R Z5822 u112 112) u127 127),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2945 121),(R Z6917 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z461,(R (R Z4368 u91 91) u127 127),Z7738,Z461⟩,⟨Z1471,(R (R Z5215 u91 91) u112 112),Z1471,Z1471⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨Z3355,(R Z7077 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4670 u112 112) u127 127),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1689 65),(R (R Z5386 u90 90) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6478 u46 46),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3601,Z7218,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3879,(R Z7424 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4819 u78 78) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,(R Z5564 u126 126),Z1954,Z1954⟩,⟨(R u53 Z2757 53),(R Z6788 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z270,(R Z4195 u91 91),Z7568,Z270⟩,⟨(R Z1203 u32 32),(R Z5092 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z5864 u120 120) u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),(R Z6938 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4494,Z7785,(R (R Z544 u79 79) u91 91)⟩,⟨Z1499,Z5271,Z1499,Z1499⟩,⟨(R Z2265 u60 60),Z6260,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3420,(R Z7124 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z851 65),(R Z4706 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,(R (R (R Z5414 u90 90) u120 120) u127 127),Z1749,Z1749⟩,⟨Z2599,Z6541,Z2599,Z2599⟩,⟨Z3651,Z7251,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3992 u78 78) u91 91),(R Z7448 u16 16),(R u4 Z152 4)⟩,⟨Z1103,(R (R Z4864 u78 78) u120 120),Z1103,Z1103⟩,⟨Z1974,(R Z5673 u112 112),Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z6829,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4254 u90 90) u91 91),Z7602,(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z5156 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2173,Z5994,Z2173,Z2173⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6979,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4586 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,(R (R Z5308 u120 120) u126 126),Z1553,Z1553⟩,⟨Z2323,(R (R Z6334 u16 16) u46 46),Z2323,Z2323⟩,⟨Z3491,Z7164,Z3491,Z3491⟩⟩,⟨⟨(R Z914 u90 90),(R Z4756 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u103 Z1802 103),(R (R Z5466 u91 91) u112 112),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2649,Z6622,Z2649,Z2649⟩,⟨Z3727,(R Z7294 u16 16),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4036 u78 78) u120 120),(R (R Z7470 u16 16) u46 46),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z4883 u78 78) u112 112),Z1124,Z1124⟩,⟨(R u103 Z2022 103),(R (R Z5784 u120 120) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z2929 57),(R Z6886 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u91 91),Z7664,(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5192 u126 126) u127 127),Z1358,Z1358⟩,⟨Z2194,Z6114,Z2194,Z2194⟩,⟨(R Z3232 u64 64),Z7043,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4622 u112 112),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5336 u90 90) u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6402,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3566,(R Z7192 u16 16),Z3566,Z3566⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4777 u78 78) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2706 124),(R Z6727 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3778,Z7334,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35979 ok35979)
