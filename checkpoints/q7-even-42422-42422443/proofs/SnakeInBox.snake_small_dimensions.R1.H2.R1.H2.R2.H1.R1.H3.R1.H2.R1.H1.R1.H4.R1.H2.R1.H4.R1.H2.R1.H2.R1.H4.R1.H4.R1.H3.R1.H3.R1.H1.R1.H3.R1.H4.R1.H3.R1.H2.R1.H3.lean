import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s33192 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 8560145024297365651492) (lf 90117)) (node (lf 10847144907794660253702) (lf 1135009369000722460) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758931139) (lf 9298239989218691383372) (lf 13758931139) (lf 13758931139)) (node (lf 892971) (lf 1153040261392826382) (lf 892971) (lf 892971))) (node (node (lf 2885787659) (lf 3539315) (lf 999900278654992440) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 1035922479140831276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 5903597691702104670220) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419363537) (lf 1153035863748902932) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3422740499) (lf 810743593928343557) (lf 3422740499) (lf 3422740499)) (node (lf 1080961229026328720) (lf 8855364992568851546158) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1769668) (lf 7674638245168773726220) (lf 1769668) (lf 1769668)) (node (lf 1153058410315186360) (lf 999881586957320214) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10478164982626875818004) (lf 1117005965339246597) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12416622761) (lf 7896125300132025040954) (lf 12416622761) (lf 12416622761)) (node (lf 14967054545) (lf 7010456380421731205134) (lf 14967054545) (lf 14967054545)) (node (lf 3293453) (lf 7969786161343779700768) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3260743) (lf 855775194840023078) (lf 1335431)) (node (lf 7046832169) (lf 1144026463994478620) (lf 7046832169) (lf 7046832169)) (node (lf 127007486173379) (lf 9298194958719975735382) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194637) (lf 846761402273316884) (lf 7584194637) (lf 7584194637))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 140751448539216) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169870) (lf 9371873825534146887724) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 7674512144379207122956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818463007429755056) (lf 8191048005539336503318) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237015) (lf 1116991671687872519) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 9372062977818008420398) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 855760901188861964) (lf 122610110881943) (lf 122610110881943)) (node (lf 140754468831420) (lf 1153009475872096282) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 6375563287) (lf 1144040758250029158) (lf 6375563287) (lf 6375563287)) (node (lf 855787295844221098) (lf 8855473085556978401338) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 811075) (lf 7969714093854136991758) (lf 811075) (lf 811075)) (node (lf 3391773) (lf 936852087324147744) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3211609) (lf 140750106263600) (lf 1105927)) (node (lf 3959808043) (lf 1117024657037197340) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 9372081032898448162936) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 8191075026037589147668) (lf 7584211047) (lf 7584211047))) (node (node (lf 927820697673220230) (lf 112159246352412) (lf 1044939574134669374) (lf 927820697673220230)) (node (lf 131404458745999) (lf 7527082325669036064814) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 675616916093714444) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 7010501420816051503126) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 112155286831109) (lf 5972893717) (lf 5972893717)) (node (lf 846777897163571348) (lf 8855355988668131672116) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1549304248486395928) (lf 1044912086343974924) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1153061708849987774) (lf 1153025968546758682) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4362346521) (lf 1035922479140667420) (lf 4362346521) (lf 4362346521)) (node (lf 69823350956091) (lf 1035941170838618176) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108608413863) (lf 792711605917188110) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 7969885240535582031904) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3309929) (lf 1153049059767681072) (lf 598057)) (node (lf 11068532857727317475340) (lf 7527082324569524437036) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679563) (lf 140749300326448) (lf 1679563) (lf 1679563)) (node (lf 16040911023) (lf 8560117993903508357140) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715087) (lf 139646432673797) (lf 1153040265150922822) (lf 10805715087)) (node (lf 62126769446957) (lf 918829986595995694) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540187664) (lf 7010483400919983849484) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023639) (lf 140750106050582) (lf 2023639) (lf 2023639))) (node (node (lf 3959660571) (lf 963882479503720524) (lf 3959660571) (lf 3959660571)) (node (lf 16577257623) (lf 9371981916323250487348) (lf 16577257623) (lf 16577257623)) (node (lf 191321264979996) (lf 6789077437138304417806) (lf 191321264979996) (lf 191321264979996)) (node (lf 3416479) (lf 7010501426313609642016) (lf 3416479) (lf 3416479))) (node (node (lf 10773096719422698307588) (lf 98960341893148) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35737953509409) (lf 1144046255204073536) (lf 35737953509409) (lf 35737953509409)) (node (lf 16712016103) (lf 1044938477173276686) (lf 16712016103) (lf 16712016103)) (node (lf 3260721) (lf 140748226527264) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 1044925280483508260) (lf 155655)) (node (lf 15503515811) (lf 117653516058652) (lf 15503515811) (lf 15503515811)) (node (lf 1646789) (lf 8855401038958056620110) (lf 1646789) (lf 1646789)) (node (lf 811051) (lf 1153049057485979662) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 3424633) (lf 882809993186279486) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 1144008871808335916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 7305550241306580729868) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856721) (lf 140747421220884) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403111059) (lf 1035923578652311557) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8855401021365870575662) (lf 3959857203) (lf 3959857203)) (node (lf 1605780) (lf 1153018271025725452) (lf 1605780) (lf 1605780)) (node (lf 1024123) (lf 6125039693076896153626) (lf 1024123) (lf 1024123))) (node (node (lf 2214813719) (lf 1035945568885194757) (lf 2214813719) (lf 2214813719)) (node (lf 1531963) (lf 9298077849736501100602) (lf 1531963) (lf 1531963)) (node (lf 14966988961) (lf 693632414114856974) (lf 14966988961) (lf 14966988961)) (node (lf 3195157) (lf 1153018272367902752) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3490125) (lf 7969822198936891752496) (lf 1335443)) (node (lf 12416524455) (lf 1117005965339246620) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 9372026971011221946454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 8191048004439824875540) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 3441023) (lf 17181409372) (lf 112711552868493)) (node (lf 105015240155307) (lf 9371909854331165917228) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300615) (lf 5682272791614206427148) (lf 114912858300615) (lf 114912858300615)) (node (lf 958515) (lf 6789122477532624715798) (lf 958515) (lf 958515))) (node (node (lf 10268893331) (lf 1144013269854748679) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741530132) (lf 8486340042399976734772) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122609976533143) (lf 882782498953134092) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 846773497304055834) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228046863) (lf 1135043453861691397) (lf 4228046863) (lf 4228046863)) (node (lf 855786745484361882) (lf 9150666026733141884986) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15637979301) (lf 1153009475066789902) (lf 15637979301) (lf 15637979301)) (node (lf 3522845) (lf 1044938478381236256) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3342681) (lf 8191210149419573297200) (lf 581639)) (node (lf 11611234443) (lf 1144050653250650140) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 855760901658624012) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 846766899831537684) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 117656804573212) (lf 7969930296323065118788) (lf 1187857)) (node (lf 8781505959783715651726) (lf 9150395804158429397038) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 5903651734897633214476) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 8560081966206000955414) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 117656804573248) (lf 10268893333) (lf 10268893333)) (node (lf 12416606359) (lf 8486430114392524308532) (lf 12416606359) (lf 12416606359)) (node (lf 1777865) (lf 5534689832924518449166) (lf 1777865) (lf 1777865)) (node (lf 141304358969585) (lf 936833391063072794) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1335331) (lf 1144008871808172060) (lf 1335331) (lf 1335331)) (node (lf 4228341807) (lf 1144027563506122816) (lf 4228341807) (lf 4228341807)) (node (lf 1071984270166769830) (lf 846777894545326094) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3309863) (lf 1153030366995988512) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3441003) (lf 1044938479991849016) (lf 1384583)) (node (lf 97318390292621) (lf 9297969755648862617644) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 107764756799556) (lf 1663115) (lf 1663115)) (node (lf 9372026984762097385646) (lf 103364025876500) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456909) (lf 837764097751072812) (lf 8560262142076933308496) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 1116988373153087534) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948559) (lf 720652912367501324) (lf 16174948559) (lf 16174948559)) (node (lf 66527500640313) (lf 855766398747000854) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 102264984453258) (lf 1080976069815566412) (lf 102264984453258) (lf 102264984453258)) (node (lf 1107986675349635222) (lf 9298276004821570879540) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8523604055) (lf 7305586271203111387150) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 6494001599448057430048) (lf 3547567) (lf 3547567))) (node (node (lf 11342749859) (lf 1035926877187244060) (lf 11342749859) (lf 11342749859)) (node (lf 1441187619047604256) (lf 7896134317226884448332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16712081641) (lf 7969849201842958352398) (lf 16712081641) (lf 16712081641)) (node (lf 3424565) (lf 846773497975144484) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 8560081975002093977638) (lf 548875)) (node (lf 2751782949) (lf 138546787123228) (lf 2751782949) (lf 2751782949)) (node (lf 47834057990211) (lf 9298194954321929224270) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941707) (lf 846759203250028564) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 3187075) (lf 999903583498125374) (lf 11476787339)) (node (lf 34637904994343) (lf 8855355984270085161004) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062962225558880396) (lf 1152999579327774732) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419314385) (lf 6493947550754970746902) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 29139004497941) (lf 1144009971924451374) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482931) (lf 8855473078959908634670) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 1153022669072302092) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711436586065756268) (lf 7010483408616565243930) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214780943) (lf 1135024762163740677) (lf 2214780943) (lf 2214780943)) (node (lf 94905178124557991190806554) (lf 9150512904345811009594) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248755873) (lf 6125039686479826386958) (lf 17248755873) (lf 17248755873)) (node (lf 3326229) (lf 7674674284960909033504) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3490127) (lf 855787295105073200) (lf 106501)) (node (lf 15637749925) (lf 1080981565829988380) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 9298240003512342544486) (lf 4899528773) (lf 4899528773)) (node (lf 16175177901) (lf 6493974571253223391252) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828891447050372) (lf 94567060045852) (lf 8191246185913173721150) (lf 918828891447050372)) (node (lf 131403519221927) (lf 9371981911925203976236) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 6493929530858903093260) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 7305631311597431685142) (lf 811059) (lf 811059))) (node (node (lf 963853893275631750) (lf 1080966172666970117) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 927840484519837748) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568621101206) (lf 1153030365653811212) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 141304358953183) (lf 1153022670011826202) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10551960966120767406094) (lf 1144052852877934716) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 139100905971885) (lf 927853678659469376) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 1153011674090078222) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 7674701306558673305632) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1630343) (lf 3342685) (lf 7674737344151785357360) (lf 1630343)) (node (lf 12550758539) (lf 783720897457799212) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 103364025933844) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 846773496901402644) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 131948911755269) (lf 8560262135479863541828) (lf 5435957263)) (node (lf 35737416622125) (lf 7527109347266800336942) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523156041) (lf 7969687071156861091852) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 7969822184643240591382) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 136347495432197) (lf 10805780629) (lf 10805780629)) (node (lf 12416508055) (lf 9371873829932193398836) (lf 12416508055) (lf 12416508055)) (node (lf 16711884953) (lf 846758103335731214) (lf 16711884953) (lf 16711884953)) (node (lf 17249050873) (lf 999883785980575770) (lf 17249050873) (lf 17249050873))) (node (node (lf 11476967587) (lf 918829986595848220) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 1135024762163740736) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243913) (lf 8191183109130111352846) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457325) (lf 8560226086891635212320) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3408241) (lf 855785090444673080) (lf 1646737)) (node (lf 103915728511141) (lf 7896044227642150830124) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 12617277532) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992464) (lf 7969849205141493235732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202705) (lf 963864884028997637) (lf 1153049062452035672) (lf 14027202705)) (node (lf 97318524526737) (lf 7896125293534955274286) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178579145) (lf 7305649320498383061004) (lf 132505178579145) (lf 132505178579145)) (node (lf 13872496542763149099064) (lf 7674737329858134196246) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15944730714125) (lf 1135019264605519877) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953542185) (lf 927843783054721082) (lf 35737953542185) (lf 35737953542185)) (node (lf 2089183) (lf 8191029986742780477454) (lf 2089183) (lf 2089183)) (node (lf 3227913) (lf 7969741125347505913888) (lf 3227913) (lf 3227913))) (node (node (lf 11611218085) (lf 1144013269854748700) (lf 11611218085) (lf 11611218085)) (node (lf 97322144410151951708749891) (lf 8486466156383682871372) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16712016041) (lf 1153025967741452302) (lf 16712016041) (lf 16712016041)) (node (lf 3309881) (lf 846777896021721124) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 8560118003799113007142) (lf 1138821)) (node (lf 3288670245) (lf 1035940071326973980) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 9372026966613175435342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 1153003977911222292) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 3416479) (lf 108864268369990) (lf 1155085)) (node (lf 25841409253391) (lf 7896134299634698403884) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 6493920523659648335884) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107210014896) (lf 7231817313704694988822) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182836931263069331460) (lf 1035926877187244039) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1532083) (lf 9150666020136072118318) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 999902480765272076) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224653501) (lf 7969714100451206758426) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6375612431) (lf 1117019159478976517) (lf 6375612431) (lf 6375612431)) (node (lf 103916399648923) (lf 8855401027962940342330) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752388292768) (lf 7010483402019495477262) (lf 140752388292768) (lf 140752388292768)) (node (lf 3293463) (lf 8560118000500578123808) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155205) (lf 3293521) (lf 972880885416919088) (lf 1155205)) (node (lf 1400875) (lf 1080990361923141660) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 9372081023002843512934) (lf 5436416069) (lf 5436416069)) (node (lf 16980484301) (lf 7305631310497920057364) (lf 16980484301) (lf 16980484301))) (node (node (lf 5301723147) (lf 98965106622492) (lf 1153035866567475262) (lf 5301723147)) (node (lf 105015105904807) (lf 9372062976718496792620) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 7231799293808627335180) (lf 113813078204559) (lf 113813078204559)) (node (lf 2015410) (lf 8191075027137100775446) (lf 2015410) (lf 2015410))) (node (node (lf 3825410071) (lf 1116994970222804999) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447573) (lf 1135006070465888308) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 972854491500707852) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304358756543) (lf 140750106083354) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10551960982613441822734) (lf 94562295316508) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 138551150149804) (lf 1117004865827602496) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798886) (lf 846773496498749454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 8560145022098342395936) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335889) (lf 3424615) (lf 1153035865627951152) (lf 335889)) (node (lf 26941055082509) (lf 9150368781461153497132) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 103365099675684) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 846777894947979284) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288604689) (lf 136348502523932) (lf 936857580318883910) (lf 3288604689)) (node (lf 35737416622097) (lf 8855274920576303972398) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843418185) (lf 6051252709085342334988) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783959) (lf 936852086653059094) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 139646432968711) (lf 14563942553) (lf 14563942553)) (node (lf 12013854871) (lf 9298122882434240004148) (lf 12013854871) (lf 12013854871)) (node (lf 14899822746) (lf 5682272792713718054926) (lf 14899822746) (lf 14899822746)) (node (lf 3162371) (lf 1153049058291286042) (lf 3162371) (lf 3162371))) (node (node (lf 801734203301724323) (lf 1080959575597105180) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 139650796044462) (lf 1135033558256894016) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642281) (lf 936852086116188174) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 8560262115688654241824) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7379454317793767374980) (lf 3506545) (lf 7674737348549831868472) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 9371783753541599313964) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132458639373) (lf 17180680284) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312604388730732592) (lf 1153025968144105492) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812111379) (lf 1116987273641295877) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 9298077843139431333934) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948553) (lf 747674510131773452) (lf 16174948553) (lf 16174948553)) (node (lf 136905775456441) (lf 7969930271034297679894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129505521685) (lf 963883579015348302) (lf 51129505521685) (lf 51129505521685)) (node (lf 66524816023577) (lf 1116994970222854202) (lf 66524816023577) (lf 66524816023577)) (node (lf 14967038159) (lf 6125012664882062114830) (lf 14967038159) (lf 14967038159)) (node (lf 3178765) (lf 846773497706709024) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 963872580610506780) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9371909871923351961676) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 7969930266636251168782) (lf 909421) (lf 909421)) (node (lf 3473723) (lf 140750106165284) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 1153025969217847332) (lf 155653)) (node (lf 11745435815) (lf 1144016568389681180) (lf 11745435815) (lf 11745435815)) (node (lf 13758931139) (lf 9372026965513663807564) (lf 13758931139) (lf 13758931139)) (node (lf 909411) (lf 999877188910809102) (lf 909411) (lf 909411))) (node (node (lf 5033271307) (lf 3252619) (lf 1044936275599786040) (lf 5033271307)) (node (lf 8707709976289488486564) (lf 1080958476085624876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 6493893502061884063756) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363505) (lf 972858889547218964) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 810743593928343559) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 9150512897748741242926) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14497120404) (lf 7969786150348663422988) (lf 14497120404) (lf 14497120404)) (node (lf 1153058410315055288) (lf 140747555438614) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10478164982626875817996) (lf 1135020364117164037) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12416622745) (lf 8486421110491804434490) (lf 12416622745) (lf 12416622745)) (node (lf 17248805081) (lf 7231817309306648477710) (lf 17248805081) (lf 17248805081)) (node (lf 3326221) (lf 792721501521838112) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3293511) (lf 846777896827027504) (lf 1204363)) (node (lf 7046897705) (lf 963883575726948380) (lf 7046897705) (lf 7046897705)) (node (lf 127008023109831) (lf 9371981935014948159574) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194605) (lf 7010456383720266088468) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 140751985410136) (lf 81000833945388945089052676)) (node (lf 91277957943850287122137102) (lf 8486466138791496826924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364581849158054887438) (lf 666609716838957068) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974965) (lf 1153006177068728342) (lf 974965) (lf 974965))) (node (node (lf 5838675991) (lf 1116991672695062580) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 9372080992216517935150) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 8191210129628363997196) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980476092) (lf 738675007458410522) (lf 16980476092) (lf 16980476092))) (node (node (lf 4228079631) (lf 1117024657909678192) (lf 4228079631) (lf 4228079631)) (node (lf 855787295844221082) (lf 9150620990736868098106) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 811043) (lf 720654011879129102) (lf 811043) (lf 811043)) (node (lf 3440925) (lf 972880884343177248) (lf 3440925) (lf 3440925)))) (node (node (node (lf 122887) (lf 3227993) (lf 7674701315354766327856) (lf 122887)) (node (lf 11745468587) (lf 1135039055815114780) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 675616916563476492) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 8560009907512451268628) (lf 8523751535) (lf 8523751535))) (node (node (lf 7600842263877932630150) (lf 113254932381701) (lf 140750239793214) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 7600869301964008489006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491791) (lf 8191029985643268849676) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523817079) (lf 846773497035620374) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 112159246352448) (lf 3825475609) (lf 3825475609)) (node (lf 828761849185206420) (lf 9150503893848021368884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777879) (lf 140746884349964) (lf 1777879) (lf 1777879)) (node (lf 1148553160883421374) (lf 882790195534528538) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4362346513) (lf 1080958476085461020) (lf 4362346513) (lf 4362346513)) (node (lf 4362592303) (lf 1080977167783411776) (lf 4362592303) (lf 4362592303)) (node (lf 131407143297191) (lf 8191147080333092323342) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326245) (lf 891800693324169248) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869320014184452) (lf 3342697) (lf 855787295641944120) (lf 79791760605869320014184452)) (node (lf 11068532859376786243596) (lf 8486313016404165951532) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13758980235) (lf 140749300523056) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 1153022669609173012) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456911) (lf 139646432673799) (lf 999907975236386886) (lf 11879456911)) (node (lf 62126769446953) (lf 927837185984954414) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716465226405969936) (lf 7305631306099873546252) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2039929) (lf 7305766419586253045782) (lf 2039929) (lf 2039929))) (node (node (lf 10404224881745549475850) (lf 1035940071326973957) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 855785096216887446) (lf 9150666023434607001652) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1826911) (lf 846759202847375374) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 7305649331493499338784) (lf 3449251) (lf 3449251))) (node (node (lf 10773132748219717271556) (lf 918833285130780700) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11806208975238511067168) (lf 1135043453861691456) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638257833) (lf 140750105985038) (lf 15638257833) (lf 15638257833)) (node (lf 3309873) (lf 1153043561135718432) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 6789194543922755797030) (lf 548871)) (node (lf 15503581351) (lf 126450682822684) (lf 15503581351) (lf 15503581351)) (node (lf 1679557) (lf 9150548944137946316878) (lf 1679557) (lf 1679557)) (node (lf 614443) (lf 5682272796012252938260) (lf 614443) (lf 614443))) (node (node (lf 11476770955) (lf 3449251) (lf 936853188714823742) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 7600977387255553949740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697860) (lf 7674485122781442850828) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057856689) (lf 1153049057888632852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013723795) (lf 1135002771930857477) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 9150548926545760272430) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 846777894411108364) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 6493974574551758274586) (lf 1040507) (lf 1040507))) (node (node (lf 2214813711) (lf 1080981565829988357) (lf 2214813711) (lf 2214813711)) (node (lf 11585104751532957909034) (lf 9371864826031473524794) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248805025) (lf 8191048001141289992206) (lf 17248805025) (lf 17248805025)) (node (lf 3227925) (lf 846777895753285664) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3408207) (lf 8191183127821809025072) (lf 1597587)) (node (lf 15637749927) (lf 1135020364117164060) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 9298276023513268551766) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1974509) (lf 1153006176934510612) (lf 1974509) (lf 1974509))) (node (node (lf 774698310208405636) (lf 3473791) (lf 140752388063326) (lf 774698310208405636)) (node (lf 97318524510351) (lf 8855473077860397006892) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 5903633720499123699724) (lf 114912858300559) (lf 114912858300559)) (node (lf 974947) (lf 846764700942467094) (lf 974947) (lf 974947))) (node (node (lf 118207768879251) (lf 918836583665713157) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363716796102272647188) (lf 8855274923874838855732) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804116066455) (lf 8191237151226128269324) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902398014) (lf 792718202986954778) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375530511) (lf 1135043454599921784) (lf 6375530511) (lf 6375530511)) (node (lf 103916399665325) (lf 9298239979323086733370) (lf 103916399665325) (lf 103916399665325)) (node (lf 15839592644) (lf 846766899428884494) (lf 15839592644) (lf 15839592644)) (node (lf 3359007) (lf 140750106132512) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3195229) (lf 8560145030894435418160) (lf 1171591)) (node (lf 11745452195) (lf 1144052852273938460) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 720654012348891150) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 7010501419716539875348) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 126450682527749) (lf 8191291225207982391364) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 9297969756748374245422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 6493947545257412608012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800663) (lf 1153018271696814102) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 126450682822661) (lf 10805780631) (lf 10805780631)) (node (lf 12819308711) (lf 8855364995867386429492) (lf 12819308711) (lf 12819308711)) (node (lf 2040025) (lf 5682263785514463297550) (lf 2040025) (lf 2040025)) (node (lf 17249067257) (lf 1153035864151556122) (lf 17249067257) (lf 17249067257))) (node (node (lf 2617548835) (lf 810743593928343580) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 1035945568885194816) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365720617126) (lf 7010591488410552565774) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326247) (lf 7969930276531855818784) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646727) (lf 3457387) (lf 140750106329144) (lf 1646727)) (node (lf 103915460059301) (lf 9371756731943835041836) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 108864268427334) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 999902481302142996) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 918828887084204037) (lf 999913472794525776) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 1135002771931004974) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14027448465) (lf 8191075021639542636556) (lf 14027448465) (lf 14027448465)) (node (lf 13872496543863466164312) (lf 8191210135125922136086) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888236565) (lf 1117004865827602437) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974287171734) (lf 9372062981116543303732) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8523604047) (lf 7674521152677973508110) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 6789149504627947126816) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499043) (lf 1080962874132037660) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441187618644951072) (lf 9150512914241415659596) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 16175145161) (lf 855762000700489742) (lf 16175145161) (lf 16175145161)) (node (lf 3178809) (lf 7010555471708161441828) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 1153018272770555942) (lf 286739)) (node (lf 3288670247) (lf 139646432968732) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 9371981930616901648462) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 7010438369321756573716) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 3219847) (lf 1044939579771912254) (lf 13624270987)) (node (lf 26941189316623) (lf 9150503889449974857772) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027648652) (lf 5534689831825006821388) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303419314353) (lf 6789095455934860443670) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 83417800140907063963435012) (lf 837768490630152197) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 9150620984139798331438) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 855787292689154060) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756252) (lf 7231844337501482516506) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 4228128791) (lf 1135024762902249558) (lf 4228128791) (lf 4228128791)) (node (lf 105016045559987) (lf 9298086856935755857978) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248690337) (lf 6493974567954688507918) (lf 17248690337) (lf 17248690337)) (node (lf 3162391) (lf 7969822190140798730272) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3211601) (lf 882808892869345328) (lf 172037)) (node (lf 12416589993) (lf 1117010363385823260) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 9372026979807314968678) (lf 5436416071) (lf 5436416071)) (node (lf 2072813) (lf 6789122476433113088020) (lf 2072813) (lf 2072813))) (node (node (lf 918828891648401540) (lf 95666571690012) (lf 1153030369009254462) (lf 918828891648401540)) (node (lf 105015240155279) (lf 9150666019036560490540) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945487) (lf 6789077436038792790028) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 7674566193072293806102) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 1080966174076698682) (lf 1253401) (lf 1253401)) (node (lf 103915996995733) (lf 1035926877187342388) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270018969750) (lf 936825694481678348) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304358953151) (lf 855787293628678170) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10551960982613844508694) (lf 783720896249823260) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 103916332548268) (lf 963882476215304256) (lf 103916332548268) (lf 103916332548268)) (node (lf 57731273252903) (lf 7305658328797149446158) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 7969849211738563002400) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204807) (lf 3318163) (lf 8191246178216592326704) (lf 204807)) (node (lf 6862972516324592599178) (lf 7527055302971760164908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 103364160151574) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 7010555462912068419604) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 131950455947292) (lf 999906875724759108) (lf 2214731789)) (node (lf 26941189365777) (lf 7600896323561772761134) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434573) (lf 693631314603229196) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130775) (lf 8560117995003019984918) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393365) (lf 138546787123205) (lf 12416393365) (lf 12416393365)) (node (lf 16577405095) (lf 8486466143189543338036) (lf 16577405095) (lf 16577405095)) (node (lf 14966939803) (lf 7010429358823966933006) (lf 14966939803) (lf 14966939803)) (node (lf 17249050865) (lf 1044919782925369370) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013838499) (lf 927837185984806940) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 1144031961552699456) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755017) (lf 8560117990604973473806) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522861) (lf 1153035864554209312) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384601) (lf 3441009) (lf 8191210153817619808312) (lf 1384601)) (node (lf 97318390243469) (lf 8486340038001930223660) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 122058407960670) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 855765299235373076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674638256168252850316) (lf 963864884028997639) (lf 140752387293276) (lf 7674638256168252850316)) (node (lf 132503030849709) (lf 8486421103894734667822) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948557) (lf 7969732107153134878732) (lf 16174948557) (lf 16174948557)) (node (lf 141303956300009) (lf 891795195766030358) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 51129237069845) (lf 1135019265344110668) (lf 51129237069845) (lf 51129237069845)) (node (lf 66524816023605) (lf 963872580610555962) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967038159) (lf 8559964868217642598414) (lf 14967038159) (lf 14967038159)) (node (lf 3260681) (lf 747685505248051232) (lf 3260681) (lf 3260681))) (node (node (lf 12148088997) (lf 102258876825628) (lf 12148088997) (lf 12148088997)) (node (lf 13356277955) (lf 8855401037858544992332) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803273) (lf 1153029266276384782) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 7010591500505180471332) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1153022670817132582) (lf 1204357)) (node (lf 3825541157) (lf 1080976068271767580) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768159698950) (lf 9298276019115222040654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857723052202) (lf 5903651739295679725588) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 42333143932939) (lf 3441021) (lf 999907981544636486) (lf 42333143932939)) (node (lf 34637770711055) (lf 8486430109994477797420) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 846758103201513484) (lf 52232238784527) (lf 52232238784527)) (node (lf 8892402629997261095088) (lf 7305604289999667413014) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147925139) (lf 1080962874132037639) (lf 12147925139) (lf 12147925139)) (node (lf 1466531) (lf 9298239972726016966702) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 1044938477039058956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17181941996) (lf 720660608948895770) (lf 17181941996) (lf 17181941996))) (node (node (lf 6375858209) (lf 1135033558256893957) (lf 6375858209) (lf 6375858209)) (node (lf 103916399583387) (lf 9150548933142830039098) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752388227232) (lf 7231844330904412749838) (lf 140752388227232) (lf 140752388227232)) (node (lf 3326231) (lf 1153022670414479392) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1220741) (lf 3342673) (lf 103365904924720) (lf 1220741)) (node (lf 3154485291) (lf 1117019159478976540) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 9298276037806919712880) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 7674566191972782178324) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301985295) (lf 102263641554972) (lf 972881979291402302) (lf 5301985295)) (node (lf 96218744414351) (lf 9372080991117006307372) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 7305586270103599759372) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389599349) (lf 8560009908611962896406) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893719) (lf 1135009369000722437) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 1144013269854847028) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549287205854838808) (lf 8191327223218675843084) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140203773386943) (lf 7674701303260138422298) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1318945) (lf 918828887084204060) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1135019264605519936) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 7010555459613533536270) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178789) (lf 1153025968949411872) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598033) (lf 3457383) (lf 1153040263674527792) (lf 598033)) (node (lf 11068262641749675245580) (lf 9297942734051098345516) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302231115) (lf 103365233893414) (lf 5302231115) (lf 5302231115)) (node (lf 16175194287) (lf 7010591491709087449108) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 138546786828293) (lf 8560226107782356140102) (lf 5436088337)) (node (lf 62126769446959) (lf 9150422825756193669166) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418129) (lf 6493974566855176880140) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089207) (lf 972880883672088598) (lf 2089207) (lf 2089207))) (node (node (lf 14564139161) (lf 139647037456448) (lf 14564139161) (lf 14564139161)) (node (lf 12819161239) (lf 9371909858729212428340) (lf 12819161239) (lf 12819161239)) (node (lf 1654938) (lf 5903633721598635327502) (lf 1654938) (lf 1654938)) (node (lf 3195139) (lf 6493992592248802672672) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 1116988373152940060) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 1144040757645852736) (lf 35738356228145) (lf 35738356228145)) (node (lf 13282196222757367775272) (lf 972880883135217678) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3178801) (lf 1153040262600785952) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3539313) (lf 8191246182614638837816) (lf 1138699)) (node (lf 130304007577741) (lf 918828887084367916) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 5460875833932270125068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363561) (lf 891794096254402580) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422724115) (lf 1135001673158066220) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833297) (lf 9371864819434403758126) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 6789194529629104635916) (lf 16174948497) (lf 16174948497)) (node (lf 141303956185273) (lf 8191291199919214952470) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129505521677) (lf 1035941170838618117) (lf 51129505521677) (lf 51129505521677)) (node (lf 11511056563710483300376) (lf 1135009369000771642) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 17114587351) (lf 6493947546356924235790) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 7010555469509138186272) (lf 3195149) (lf 3195149))) (node (node (lf 10846892702916925472774) (lf 1035930175722176540) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953832472922519257092) (lf 9298194953222417596492) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 893027) (lf 936826793993306126) (lf 893027) (lf 893027)) (node (lf 3506491) (lf 7674701308757696561188) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 891802892347424804) (lf 548869)) (node (lf 15503532199) (lf 112155286831132) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 9298276018015710412876) (lf 1614019) (lf 1614019)) (node (lf 909355) (lf 140747018567694) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 3375481) (lf 140749837140024) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1116987273641459756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 846754804666581004) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 999880487445692436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 95661806960645) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 9298086850338686091310) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1769620) (lf 792710506405560332) (lf 1769620) (lf 1769620)) (node (lf 1121531562716496056) (lf 1153043560464629782) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164980977407000588) (lf 1135020364855738446) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711622837) (lf 8855355991966666555450) (lf 16711622837) (lf 16711622837)) (node (lf 14967054497) (lf 7305604285601620901902) (lf 14967054497) (lf 14967054497)) (node (lf 3162383) (lf 8191147090228696973344) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3342663) (lf 7010591507102250238000) (lf 1335435)) (node (lf 11342766245) (lf 1035941170838618140) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 9150666042126304673878) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 7674539170375017906196) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 122058407919708) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 9150548925446248644652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 8191020978444014092300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958563) (lf 6125039690877872898070) (lf 958563) (lf 958563))) (node (node (lf 5838659603) (lf 1135006070465789957) (lf 5838659603) (lf 5838659603)) (node (lf 31339638464533) (lf 7527109350565335220276) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 8560145011103226118156) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 1153011674895384602) (lf 2089087) (lf 2089087))) (node (node (lf 6375563279) (lf 1117024658043895920) (lf 6375563279) (lf 6375563279)) (node (lf 855787295844155546) (lf 9298194943326812946490) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15906709701) (lf 8191075022739054264334) (lf 15906709701) (lf 15906709701)) (node (lf 3473693) (lf 103364831182880) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3277145) (lf 7969849220534656024624) (lf 188423)) (node (lf 11611234467) (lf 1144046255204073500) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 675616918174089228) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 1153009475469443092) (lf 7584211023) (lf 7584211023))) (node (node (lf 927837190414786694) (lf 113258757996572) (lf 1153043563148984382) (lf 927837190414786694)) (node (lf 8781505959783715651750) (lf 7896017207143898185774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 8559964867118130970636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 7010555464011580047382) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 113254932676613) (lf 5972959257) (lf 5972959257)) (node (lf 846776247694688404) (lf 9371864822732938641460) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16711885015) (lf 1153043559793541132) (lf 16711885015) (lf 16711885015)) (node (lf 141304359002361) (lf 891797394789285914) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10625612834976674545680) (lf 1116987273641295900) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 69823350956079) (lf 1117005965339246656) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108016365787996358) (lf 8560081961807954444302) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3162407) (lf 8191246169420499304480) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187975) (lf 3359083) (lf 936852088934760504) (lf 1187975)) (node (lf 97318390292645) (lf 8855247897879028072492) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 103366441852984) (lf 1695947) (lf 1695947)) (node (lf 17114718383) (lf 855787293226024980) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 139647037456412) (lf 1153043563685855302) (lf 14026940559)) (node (lf 62126769446929) (lf 963865983540789294) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595533) (lf 7674566187574735667212) (lf 132505178595533) (lf 132505178595533)) (node (lf 66528306077785) (lf 7674701301061115166742) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627475) (lf 1035940073541779532) (lf 12550627475) (lf 12550627475)) (node (lf 1107989974287270054) (lf 9298239976024551850036) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825364418639) (lf 7010438366023221690382) (lf 69825364418639) (lf 69825364418639)) (node (lf 3482023) (lf 738678305993293856) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552483) (lf 927840484519739420) (lf 95119098552483) (lf 95119098552483)) (node (lf 1441187619047669808) (lf 1144050653250650176) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 136905372803303) (lf 7305766415188206534670) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375413) (lf 1153049058693939232) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3457347) (lf 846773498109362214) (lf 155659)) (node (lf 8486285992611741450374) (lf 131948912050204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9298122896727891165262) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 5903633724897170210836) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624254603) (lf 3473785) (lf 972881985733853246) (lf 13624254603)) (node (lf 1433647) (lf 7896125292435443646508) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 639588119074684940) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419347121) (lf 5903651740395191353366) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013756563) (lf 1135002772669693998) (lf 12013756563) (lf 12013756563)) (node (lf 3959840803) (lf 9298122879135705120814) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587207) (lf 828739303424589836) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007675) (lf 6789122479731647971354) (lf 1007675) (lf 1007675))) (node (node (lf 4228128795) (lf 1080981567373705302) (lf 4228128795) (lf 4228128795)) (node (lf 11585104751532957909018) (lf 8486430117691059191866) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248755921) (lf 1153006176531857422) (lf 17248755921) (lf 17248755921)) (node (lf 3277077) (lf 7010591498306157215776) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3440975) (lf 8560118009296671146032) (lf 1597603)) (node (lf 11879653541) (lf 1144027563506122780) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 9372062999808240975958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 6051252713483388846100) (lf 16980517101) (lf 16980517101))) (node (node (lf 918813498284261508) (lf 3506559) (lf 140753059151976) (lf 918813498284261508)) (node (lf 105015240155303) (lf 9150620983040286703660) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945543) (lf 6051207673089068548108) (lf 122609573945543) (lf 122609573945543)) (node (lf 974931) (lf 7010483406417541988374) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 918836583665713159) (lf 14429659287) (lf 14429659287)) (node (lf 11363716797751741415444) (lf 9150422829054728552500) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1108007568621101254) (lf 1153029266142167052) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14093884496544365527102) (lf 1153018271965249562) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375858199) (lf 1144050653250650117) (lf 6375858199) (lf 6375858199)) (node (lf 139100906021045) (lf 9372026955618059157562) (lf 139100906021045) (lf 139100906021045)) (node (lf 15839592612) (lf 7010501416418004992014) (lf 15839592612) (lf 15839592612)) (node (lf 3408159) (lf 7231979448788838760480) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3244381) (lf 1153025970023153712) (lf 1237127)) (node (lf 12550791339) (lf 6641611587432091074604) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 720654013959503886) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 8560027921910960783380) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731791) (lf 126450682527751) (lf 8560226106682844512324) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 9371756733043346669614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 6789095450437302304780) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 846777895082197014) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 131948912050181) (lf 12416393367) (lf 12416393367)) (node (lf 12819308695) (lf 9150512901047276126260) (lf 12819308695) (lf 12819308695)) (node (lf 1777817) (lf 5903624714399380570126) (lf 1777817) (lf 1777817)) (node (lf 17249067249) (lf 972862188082102298) (lf 17249067249) (lf 17249067249))) (node (node (lf 2886000675) (lf 837765192095219740) (lf 2886000675) (lf 2886000675)) (node (lf 8523341883) (lf 1080981565829988416) (lf 8523341883) (lf 8523341883)) (node (lf 1908841) (lf 7305739393590442262542) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 936836689597956128) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3285391) (lf 7674701319752812838968) (lf 1253521)) (node (lf 95119232770189) (lf 7527109346167288709164) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140427) (lf 114361826566224) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129856716849) (lf 1044938477575929876) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879587985) (lf 918828887084204039) (lf 140751447752784) (lf 11879587985)) (node (lf 91882494649641645356941328) (lf 1144009971319963694) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132505178595473) (lf 8560009903114404757516) (lf 132505178595473) (lf 132505178595473)) (node (lf 13872496543863466164280) (lf 8560145016600784257046) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143888236557) (lf 1117004865827602439) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989973884518550) (lf 9372080995515052818484) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827031) (lf 7969669057857863204878) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 7010510433512864399392) (lf 3178761) (lf 3178761))) (node (node (lf 11611185315) (lf 1116991671687872540) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 9298086866831360507980) (lf 1597507) (lf 1597507)) (node (lf 16175145129) (lf 8191210130727875624974) (lf 16175145129) (lf 16175145129)) (node (lf 3227961) (lf 8560081973902582349860) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 846777896155938854) (lf 548883)) (node (lf 3825541159) (lf 927853678659469340) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 9150666037728258162766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 7969669061156398088212) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 3375485) (lf 140750240579646) (lf 11476885643)) (node (lf 61026184060967) (lf 9298077842039919706156) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 5682263784414951669772) (lf 1695823) (lf 1695823)) (node (lf 141303419117745) (lf 846761402407534614) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10182728842672787832836) (lf 963869285364187188) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170915) (lf 9298194936729743179822) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 936852085981970444) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065690716) (lf 7305631313796454940698) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 6375612439) (lf 1144031962157006934) (lf 6375612439) (lf 6375612439)) (node (lf 105016045559979) (lf 9371873833230728282170) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752388292816) (lf 6789122473134578204686) (lf 140752388292816) (lf 140752388292816)) (node (lf 3211543) (lf 828750298540867616) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3244369) (lf 891816092124102704) (lf 303109)) (node (lf 15637815465) (lf 1135024762163740700) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 9298276032309361573990) (lf 5973286983) (lf 5973286983)) (node (lf 1941709) (lf 846764700808249364) (lf 1941709) (lf 1941709))) (node (node (lf 1171471) (lf 98959536390149) (lf 936853182272372798) (lf 1171471)) (node (lf 131404458762415) (lf 9298239971626505338924) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967695) (lf 846759202713157644) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 7969714098252183502870) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 1080966174210916410) (lf 1677910037) (lf 1677910037)) (node (lf 99517816152213) (lf 1080962874132135988) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 8191291194421656813580) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358887647) (lf 103364428529690) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10551960982613844508686) (lf 810742494416699420) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 138551150198964) (lf 1035940071326974016) (lf 138551150198964) (lf 138551150198964)) (node (lf 61029808136231) (lf 747675609643401230) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211553) (lf 855771896305139744) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335879) (lf 3514795) (lf 1153030368069730352) (lf 335879)) (node (lf 1417261) (lf 7600842279266732589100) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 103364428587034) (lf 15638077641) (lf 15638077641)) (node (lf 16175194343) (lf 792714904452071444) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473613) (lf 136347495137285) (lf 140750642446404) (lf 3288473613)) (node (lf 62125695688749) (lf 7896044228741662457902) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523155985) (lf 8191048000041778364428) (lf 44535523155985) (lf 44535523155985)) (node (lf 2040055) (lf 1153022669743390742) (lf 2040055) (lf 2040055))) (node (node (lf 14563877013) (lf 138547525812288) (lf 14563877013) (lf 14563877013)) (node (lf 16577405079) (lf 8855401024664405458996) (lf 16577405079) (lf 16577405079)) (node (lf 1818826) (lf 666610816350584846) (lf 1818826) (lf 1818826)) (node (lf 17249018097) (lf 140747823874074) (lf 17249018097) (lf 17249018097))) (node (node (lf 11476983971) (lf 963865983540641820) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 1080990361923141696) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500754985) (lf 1153022669206519822) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 972865486616985632) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646745) (lf 3457393) (lf 8560145035292481929272) (lf 1646745)) (node (lf 130304007577765) (lf 8855274919476792344620) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625501773) (lf 127555966140515) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577312605488510795824) (lf 8191210134026410508308) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 963864887317676076) (lf 140753058463836) (lf 1204243)) (node (lf 132503030849705) (lf 8855355985369596788782) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027432081) (lf 738667310877016076) (lf 14027432081) (lf 14027432081)) (node (lf 141303956299993) (lf 8191246163922941165590) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 51129237069837) (lf 1144026464598868044) (lf 51129237069837) (lf 51129237069837)) (node (lf 66524279119913) (lf 1035930175722225722) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587351) (lf 1153003977508569102) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 8560036935707285307424) (lf 3293449) (lf 3293449))) (node (node (lf 12148121765) (lf 918836583665713180) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 9150548943038434689100) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803241) (lf 891790797719519246) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391803) (lf 828752497564123172) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 855787294433984550) (lf 1138823)) (node (lf 7046766629) (lf 1117004865827602460) (lf 7046766629) (lf 7046766629)) (node (lf 118211393167559) (lf 9372062995410194464846) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 6493947549655459119124) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 3473789) (lf 140750777450566) (lf 42334217707533)) (node (lf 91276186993368266130636814) (lf 9150512896649229615148) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232104534087) (lf 7010429357724455305228) (lf 52232104534087) (lf 52232104534087)) (node (lf 9445818464107209818288) (lf 7674539171474529533974) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147957909) (lf 1116991671687872517) (lf 12147957909) (lf 12147957909)) (node (lf 1466515) (lf 9372026949020989390894) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 140750105968652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754468831420) (lf 8191075029336124031002) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 1812127759) (lf 1135033558995271782) (lf 1812127759) (lf 1812127759)) (node (lf 105015911276699) (lf 9298122885732774887482) (lf 105015911276699) (lf 105015911276699)) (node (lf 140751985574048) (lf 7305631307199385174030) (lf 140751985574048) (lf 140751985574048)) (node (lf 3162395) (lf 855787294031331360) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1351813) (lf 3424599) (lf 999902483181191216) (lf 1351813)) (node (lf 3020251171) (lf 1135033558256893980) (lf 3020251171) (lf 3020251171)) (node (lf 7047028805) (lf 9372063014101892137072) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 7969714097152671875092) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723237347941498886) (lf 4295196677) (lf 1153040264614051902) (lf 81605370723237347941498886)) (node (lf 105015105904783) (lf 6862999539014284247086) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491847) (lf 7674521151578461880332) (lf 131406606491847) (lf 131406606491847)) (node (lf 8121131061) (lf 1153009475603660822) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797333) (lf 1135009369739460666) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 7896125296833490157620) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 1153040261258608652) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153061708850118878) (lf 855768597770256410) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2214830105) (lf 927836086473162780) (lf 2214830105) (lf 2214830105)) (node (lf 35738356244527) (lf 1144026463994478656) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777095) (lf 7305703364793423233038) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 7969876233336327274528) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335897) (lf 3211625) (lf 140749300269104) (lf 335897)) (node (lf 11068532859376786292772) (lf 9371729710346070769708) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893214411) (lf 103365904982064) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 7969822183543728963604) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 138546786828295) (lf 1153035867104346182) (lf 5436219409)) (node (lf 35737416605737) (lf 9297996778346138517550) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396576851988690042896) (lf 6789122472035066576908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781975) (lf 103364160094230) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969822190145161576596) (lf 927853682484691020) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577454247) (lf 8855473082258443518004) (lf 16577454247) (lf 16577454247)) (node (lf 14899822746) (lf 6124994650483552600078) (lf 14899822746) (lf 14899822746)) (node (lf 3260675) (lf 6789140497428692369440) (lf 3260675) (lf 3260675))) (node (node (lf 29140078338083) (lf 1135002771930857500) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356228129) (lf 1117024657037197376) (lf 35738356228129) (lf 35738356228129)) (node (lf 13282196226605859799080) (lf 103363623223310) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3211569) (lf 999887084515459104) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006739467) (lf 3359091) (lf 1153030368606601272) (lf 1006739467)) (node (lf 103915460010125) (lf 927836086473326636) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 5534662810227242549260) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192074449) (lf 936830092528189460) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570207763) (lf 1144008871808172037) (lf 5570207763) (lf 5570207763)) (node (lf 797232803100295312) (lf 7896134300734210031662) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8855378520966094717072) (lf 846773496364531724) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303956054201) (lf 1153035863883120662) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129237020685) (lf 1080977167783411717) (lf 51129237020685) (lf 51129237020685)) (node (lf 11511308765289616048152) (lf 1144016568389730362) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114587343) (lf 6789095451536813932558) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 7305703374689027883040) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 1080966172666970140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459205866317692932) (lf 9371981929517390020684) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1007725) (lf 1153035863346249742) (lf 1007725) (lf 1007725)) (node (lf 3522875) (lf 855774095328395300) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 1153035864822644772) (lf 90119)) (node (lf 11745419427) (lf 113254932676636) (lf 11745419427) (lf 11745419427)) (node (lf 13758963909) (lf 9372062994310682837068) (lf 13758963909) (lf 13758963909)) (node (lf 811083) (lf 1153043559927758862) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 3408249) (lf 1153049060304551992) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 1135001672419377196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 7010402336126691033100) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347177) (lf 1044916484390486036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 918829990555516974) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9371873826633658515502) (lf 1466419) (lf 1466419)) (node (lf 14497120404) (lf 8191147079233580695564) (lf 14497120404) (lf 14497120404)) (node (lf 1153058409375531192) (lf 1153049058022850582) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10478164982626875768844) (lf 1144027564110495822) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1116994424494424216) (lf 9150503897146556252218) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17248805073) (lf 7674539167076483022862) (lf 17248805073) (lf 17248805073)) (node (lf 3178773) (lf 8560081971703559094304) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3457357) (lf 7674674293757002055728) (lf 1597579)) (node (lf 11879653543) (lf 1080977167783411740) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 9298239994716249522262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 693635712649740308) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017453136398098436) (lf 3408255) (lf 127555966140508) (lf 81000834017453136398098436)) (node (lf 97318524510375) (lf 9298122878036193493036) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644899552838074382) (lf 1153002877862707212) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 6493974572352735019030) (lf 958547) (lf 958547))) (node (node (lf 10256777027746147745798) (lf 1135006071204577332) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11363716797751741530148) (lf 7600896326860307644468) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804653068487) (lf 1153025967607234572) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093884496544902529118) (lf 747682206713167898) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375858203) (lf 1135039055815114757) (lf 6375858203) (lf 6375858203)) (node (lf 846779546229620890) (lf 9371981919621785370682) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15906709669) (lf 8560009904213916385294) (lf 15906709669) (lf 15906709669)) (node (lf 3490077) (lf 999902482107449376) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3293529) (lf 855780692398161968) (lf 319495)) (node (lf 12550774955) (lf 1135043453861691420) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 103363489062924) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 6789140490831622602772) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190347636870) (lf 117653515763717) (lf 1153049060707205182) (lf 927837190347636870)) (node (lf 8781442908838841073806) (lf 8855247898978539700270) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 1153003977374351372) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 8191147084731138834454) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 117653516058629) (lf 5973155865) (lf 5973155865)) (node (lf 12819308723) (lf 7896134304032744914996) (lf 12819308723) (lf 12819308723)) (node (lf 16711885015) (lf 1153049057351761932) (lf 16711885015) (lf 16711885015)) (node (lf 17249067261) (lf 1153030366593335322) (lf 17249067261) (lf 17249067261))) (node (node (lf 10805772432) (lf 1135001672419213340) (lf 10805772432) (lf 10805772432)) (node (lf 8523358271) (lf 1135020364117164096) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365787996326) (lf 1153018271159943182) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3211559) (lf 8560181050895361425440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253511) (lf 3391851) (lf 103366441795640) (lf 1253511)) (node (lf 103915728511147) (lf 9150395803058917769260) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663171) (lf 104466221916222) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 972880883537870868) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 837764097616855084) (lf 1153049061244076102) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1080959575597252654) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858316945) (lf 7969714092754625363980) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528305946681) (lf 7969849206241004863510) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627467) (lf 1080976068271767557) (lf 12550627467) (lf 12550627467)) (node (lf 1107989974287270038) (lf 9372026952319524274228) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6376054863) (lf 7231799294908138962958) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 8560027928508030550048) (lf 3514795) (lf 3514795))) (node (node (lf 99517145063587) (lf 963869282075574300) (lf 99517145063587) (lf 99517145063587)) (node (lf 1441187619047669792) (lf 1144052852273938496) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 136904835915977) (lf 7674701296663068655630) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 8560036937906308562980) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 792724800056721446) (lf 286731)) (node (lf 1384489) (lf 136347495432220) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 9150621001731984375886) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958125) (lf 6789077440436839301140) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 3539321) (lf 104466221858878) (lf 10403045515)) (node (lf 26941189349415) (lf 8486421102795223040044) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027697804) (lf 8190993956846249820172) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057660081) (lf 6125012669280108625942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 1144009971319816197) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 9371909855430677545006) (lf 3959840787) (lf 3959840787)) (node (lf 48934106587159) (lf 8191183108030599725068) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 846764701210902554) (lf 2072701) (lf 2072701))) (node (node (lf 6375612443) (lf 1117010364392734806) (lf 6375612443) (lf 6375612443)) (node (lf 11585104751532957843482) (lf 8855364999165921312826) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564335777) (lf 6051252710184853962766) (lf 14564335777) (lf 14564335777)) (node (lf 3293461) (lf 7305739403486046912544) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 1153022671488221232) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1035945568885194780) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 9150666050922397696102) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 6125039689778361270292) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7674737351848366751806) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 9298194935630231552044) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 6124994649384040972300) (lf 131405666967751) (lf 131405666967751)) (node (lf 974899) (lf 7231844335302459260950) (lf 974899) (lf 974899))) (node (node (lf 14429642899) (lf 963872583899070522) (lf 14429642899) (lf 14429642899)) (node (lf 101716973740197) (lf 918833285130879028) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917878962077846) (lf 891789698207891468) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 115457101795695841518534718) (lf 828747000005984282) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375858191) (lf 1144052852273938437) (lf 6375858191) (lf 6375858191)) (node (lf 139100906021037) (lf 9372062984415078187066) (lf 139100906021037) (lf 139100906021037)) (node (lf 15839297700) (lf 8191093037137563779086) (lf 15839297700) (lf 15839297700)) (node (lf 3490079) (lf 7305766425083811184672) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1368199) (lf 3277149) (lf 1153029268558086192) (lf 1368199)) (node (lf 12550758563) (lf 6862972516317008347180) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 103363623280654) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 846767999343181844) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473615) (lf 126452897726492) (lf 1153035866970128452) (lf 3288473615)) (node (lf 1450033) (lf 837765192497971246) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 846761401736445964) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 7010591492808599076886) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877015) (lf 131948912050183) (lf 14563877015) (lf 14563877015)) (node (lf 16577454265) (lf 9298086853637220974644) (lf 16577454265) (lf 16577454265)) (node (lf 16711884953) (lf 6051198666989325418510) (lf 16711884953) (lf 16711884953)) (node (lf 141304224751857) (lf 1153040262198132762) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11208532131) (lf 95661806960668) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 1117010363385823296) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 7674674275065304383502) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391789) (lf 8191291205416773091360) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384593) (lf 3375473) (lf 7969849224932702535736) (lf 1384593)) (node (lf 103915460059277) (lf 7600896322462261133356) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 118759873077336) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 140750106034196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 918828891043889196) (lf 1153043564356943952) (lf 14027071633)) (node (lf 97318524526761) (lf 7600977388355065577518) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 1153009474932572172) (lf 14027432137) (lf 14027432137)) (node (lf 13872496543863466033208) (lf 1153025968278323222) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 51129505521691) (lf 1117004866834595916) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 918836583665762362) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 675618015605342222) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 7674593220167616217120) (lf 3211529) (lf 3211529))) (node (node (lf 12148056227) (lf 1135006070465789980) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 9371873843126332932172) (lf 4765294659) (lf 4765294659)) (node (lf 16712016073) (lf 8560145012202737745934) (lf 16712016073) (lf 16712016073)) (node (lf 3277113) (lf 1153018272636338212) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 7010591501604692099110) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 963882476215304220) (lf 7046766631) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 9298239990318203011150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 675621314140225556) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 3391869) (lf 140750643232836) (lf 13624369291)) (node (lf 34637904994319) (lf 9371864818334892130348) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 5903624713299868942348) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464107210014928) (lf 7010456384819777716246) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182836929063844724740) (lf 1035926877187244037) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 9371981913024715604014) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 103363489005580) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020088513050675347548) (lf 7674566195271317061658) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4228128783) (lf 1080990361923141637) (lf 4228128783) (lf 4228128783)) (node (lf 105016045559963) (lf 8486466146488078221370) (lf 105016045559963) (lf 105016045559963)) (node (lf 122060287901856) (lf 846764700405596174) (lf 122060287901856) (lf 122060287901856)) (node (lf 3277079) (lf 8191183119025716002848) (lf 3277079) (lf 3277079)))) (node (node (node (lf 565253) (lf 3260753) (lf 936852088397889584) (lf 565253)) (node (lf 15637881001) (lf 1144031961552699420) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 9372063008604333998182) (lf 7047028807) (lf 7047028807)) (node (lf 1941677) (lf 7010483405318030360596) (lf 1941677) (lf 1941677))) (node (node (lf 5301739535) (lf 98964972404764) (lf 8191291221909447508030) (lf 5301739535)) (node (lf 131403519221903) (lf 9372026947921477763116) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 7010438364923710062604) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023603) (lf 720658409925640214) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 1116994970222804997) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447589) (lf 1116991671687970868) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1153035863212032012) (lf 1777753) (lf 1777753)) (node (lf 141304358887615) (lf 999902481704796186) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10551960982613844475918) (lf 837764092583575580) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 138551150198956) (lf 1080976068271767616) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563847118798918) (lf 1153012773601722382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 8191210140623480274976) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204805) (lf 3359079) (lf 8191291214212866113584) (lf 204805)) (node (lf 26941055131661) (lf 7895990184446622285868) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143177) (lf 103364831240224) (lf 15638143177) (lf 15638143177)) (node (lf 17114734831) (lf 1153018271562596372) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957261) (lf 136347495137287) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 35737416622121) (lf 8486340039101441851438) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434569) (lf 1153006176397639692) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783975) (lf 855787293360242710) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 139646432968709) (lf 12416458905) (lf 12416458905)) (node (lf 12819259543) (lf 9150548929844295155764) (lf 12819259543) (lf 12819259543)) (node (lf 1818778) (lf 1153002877996924942) (lf 1818778) (lf 1818778)) (node (lf 1157564759124410608) (lf 1153043560733065242) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 12013887651) (lf 1035923578652311580) (lf 12013887651) (lf 12013887651)) (node (lf 17114325167) (lf 1117019159478976576) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 855787292823371790) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408175) (lf 8191327234213792120864) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646761) (lf 3482023) (lf 1153025970560024632) (lf 1646761)) (node (lf 103915728511117) (lf 9150422824656682041388) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140365) (lf 17181409379) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488242360368) (lf 8560145015501272629268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1543675923) (lf 1035922479140667397) (lf 1153049062854688862) (lf 1543675923)) (node (lf 132503030849681) (lf 9150503890549486485550) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178579089) (lf 1153011673955860492) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303956299961) (lf 1153030366324899862) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888187405) (lf 963883575726948357) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524816023593) (lf 1080966172667019322) (lf 66524816023593) (lf 66524816023593)) (node (lf 17114587343) (lf 5903651735997144842254) (lf 17114587343) (lf 17114587343)) (node (lf 3326217) (lf 6789194540624220913696) (lf 3326217) (lf 3326217))) (node (node (lf 6641602578041397330052) (lf 927843783054671900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 111063963566275) (lf 9298122895628379537484) (lf 111063963566275) (lf 111063963566275)) (node (lf 9150666052579047833768) (lf 1153030365788028942) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440955) (lf 855787294299766820) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 140750106181670) (lf 1204359)) (node (lf 3825606697) (lf 1135019264605519900) (lf 3825606697) (lf 3825606697)) (node (lf 127007486189767) (lf 9372081009808703979598) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 6789095454835348815892) (lf 8389533805) (lf 8389533805))) (node (node (lf 42334217805837) (lf 3506557) (lf 114361826508880) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 9298086849239174463532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 7305577262904345001996) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818464106941382832) (lf 693636812161368086) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 810731505810817156) (lf 1116991672560844852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824099) (lf 9298276001523035996206) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 7674701295563557027852) (lf 122610110881991) (lf 122610110881991)) (node (lf 17181941948) (lf 8560009910810986151962) (lf 17181941948) (lf 17181941948))) (node (node (lf 4228079639) (lf 1144040757645852677) (lf 4228079639) (lf 4228079639)) (node (lf 105015911211163) (lf 9371909862027747311674) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 7674566188674247294990) (lf 843875) (lf 843875)) (node (lf 3375389) (lf 891816091050360864) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3178841) (lf 1044938479454978096) (lf 1613957)) (node (lf 3959791659) (lf 1144040757645852700) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 9372081028500401651824) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 720657310414012436) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 9060220956) (lf 999903577189875774) (lf 783705509597364358)) (node (lf 105015105872015) (lf 810743594733699118) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 7969669056758351577100) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 846766899965755414) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 1144016568389681157) (lf 3825410069) (lf 3825410069)) (node (lf 846777897163571364) (lf 8486421107193269551156) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12691900403601495359512) (lf 999876089399181324) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153061708850118846) (lf 8191210137324945391642) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4362346525) (lf 963864884028997660) (lf 4362346525) (lf 4362346525)) (node (lf 4362592315) (lf 963883575726948416) (lf 4362592315) (lf 4362592315)) (node (lf 135805324288199) (lf 7674638246268285353998) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260709) (lf 7674737335355692335136) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3260777) (lf 1153043562209460272) (lf 598041)) (node (lf 11068532859376786292748) (lf 810742495222071340) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13758980291) (lf 855780692867924016) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 828743701471100948) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956877) (lf 138547525812252) (lf 8560262136579375169606) (lf 9731956877)) (node (lf 62125695672361) (lf 9371783754641110941742) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 846764700271378444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023655) (lf 999902481436360726) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 963882476215304197) (lf 1269787) (lf 1269787)) (node (lf 16577454231) (lf 9150620987438333214772) (lf 16577454231) (lf 16577454231)) (node (lf 68725718491165) (lf 6493929531958414721038) (lf 68725718491165) (lf 68725718491165)) (node (lf 3285391) (lf 846766900636844064) (lf 3285391) (lf 3285391))) (node (node (lf 88253503491431971867082756) (lf 1144009971319816220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356162593) (lf 1135039055815114816) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175145191) (lf 999902480899489806) (lf 16175145191) (lf 16175145191)) (node (lf 3244337) (lf 1044923081460252704) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1812045835) (lf 3424627) (lf 8191291218610912624696) (lf 1812045835)) (node (lf 130304812884133) (lf 963864884029161516) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 5682236762817187397644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192074417) (lf 8191291198819703324692) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 1144008871808172039) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328744) (lf 8486430111093989425198) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564237461) (lf 7010555458514021908492) (lf 14564237461) (lf 14564237461)) (node (lf 1153058410315186392) (lf 1153040261929697302) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10477894764999764770828) (lf 1080977169192976462) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11511308769138242289688) (lf 7600977394952135344186) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 140202699579599) (lf 846761401870663694) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260685) (lf 7674638256163890004000) (lf 3260685) (lf 3260685))) (node (node (lf 10847144904496058220550) (lf 1116994970222805020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1459208065542299652) (lf 9150666036628746534988) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 893003) (lf 972855591012335630) (lf 893003) (lf 893003)) (node (lf 3350935) (lf 8191210142822503530532) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c541e381bf112a225c3b587610f56228c40181b523ca0fa405a8b5f059e082c16351d38e5a2da48e986350ec5478607180c0a3ab33a40c98cc08ec71d8c8f091d4a3a30c7c8e851d58e5a2da416c8ac9049a1c2c8f791ff11461dac44a91d4a3ff1c2c90351ef8c7e193c30d8465169947863968b6923de156a711c4130b6d1d8e711872d16d20b64564824d060247b42a9856f0ada27b45a68b570abe186c32786cb1686196c3308b6316be484c2cf841311521d8c42c85b70b9a46ae20585aa9c471cb45b482d915920934385830123da154c2b68b570c361b2c32d8b630c3e4784909472d93da2cdc1e381bf23562d8c711863b0e5a299a711ce230e4546ae711862d0e45388e59b83af14ce0f1c0df872d12422d8a396c70b0c860b84404872c924318b43b9c7530e351d9e0b781791c451d9611983868ebf14a41b642d993da47fc45687670f5e22ac3b2882f11461dac40091ab0ca20c048f68921123a15bc2b68b4d16ae02ec59b81bf036a06dc1f483e702be048c16b82d906fa1fbc3af877300c6103c25384590ab547fe8d5865123fd139627284c8a44f0b441f4522588a201e2911c24724430c641d351d58e2a189489d8b428643486c1d3855b063e0c848ea479d91221e7290fd19f00c548761d4921b8c32156a3f6c8830fd9219e4338899105548661be88470fe3214c3f852178a8614c290ac6db0e79484e321872690d721ac30652118cae1cf2180c301166d247e318846523d50c0648f91ed24220c0486252118aae247c8f683972155483e36c873ca41b1c24365872a86030c041e386db16d5247e48f89238c32155248fc91f0aa90c061e383c316d60c04564491fa41a247c4918557241e0e840b389ed23da18542308b43166e48441d78b690abe42fc1e390fb16d5484659b8b4313da247c53383b90162027c3a38d23078e2daa907c31f23ae1552906c9ed241a2da43a38753166e2dac5b181bf0e16190c39688a30ed620041dd83e905b60f44564520d8aae27b41cb91ed214a157c8fa8b42a4171d8444b520989a619d2903c72d166d4816126861aa407102c24552018c761c8a396d1ed078e1cb28ffd1ed23fb1c2c39651fb84a2059c1d351f9884643fa8fbc64f0e5947d62308554a3e7225c44c8802860319943a142ff860201bc17f51eda3da47a45b5856323e30f4c87d51eda3da2d5c8f48b6b0cc6159c5a651ed8ac646c48f48b6b0db2158c8f651ef88c2474e8e98b42a3db0f4c3a151eb8cb2186a8f4d1490ad62d328f3d1bb23cb1c2c36486490e5116ee2cf85baa3c7197c21186dd0b9547868dd8714a3bf0f5439f51dd87ae1cfa8edc22b044a16b2432c76b10ca18328ecc09f1a45475623491d4a3af025c0b291d588ce00ba8e9c55f13d94746190802ea39f46e445451cd8d961594393482790ee209a390c6390e41472e44b889910e13fce111821d1fe54726881886ea38f18f48bc51c58c86470e3858728a3830b8433a51bf8c6616b28dec63722f146ee8d688a2a373222c42c51b784760b5414f510da21a18328dac4130b7546ce2bd8554a36318542aa47278e161c9a8d7c15b070d46b64528894a3570f1459b47d990ee1f628d4c70b04820f2c152872f234f1f6443b88aaa34b031c062802300da04c28d1c3db06f546861bf80630fde467e4368772a33b0c7435c519b87e6109a055c03904ee02aa8ccc78911261ed28cbc1070d71465618983a0a3271b84098519186220d9a8c7c03b06220c7408f50ff8dbe43fa8c6c447095e13f28c5c58b0b121a728c4d1851f8210cc7e551879fa23f642208fca9fa3110c21f8fd0a30b10d421f8fbea30700ec0a980788b87170c30d518180a20fd422e8424a2ff013c1218245041912de113822505050ae625b83f50849094e15c839f03aa094a8bed17b22fa10ac21484ad07e6122a8bec445088e122a8bdc4b721f945e6123861aa2ef197c22e861aa2cb090c8b24001802200041fd4229809e08a403c5175820a047a8b9c169073e45c62a9861aa2df04140a9811ea2db4554056916b848618f48b4c4610c35149e29386b8a2cf055c0e351658cc20b1a8b1c051089601e28b0cfe50cde3f4a8afc27d22a94576082833b023d456e8aa80ad0c7a0a0a8acc39702d1455e07381c6a2ab00e405547bd91261ef240dc891103513be2778078a2a71fd444c87aca2a30f2405d81b4a29f115403c487d912a1dac3f9887d0716182435a514d8bf6180435a838b10fe222c3fb514b8a9616628a4c56f225d451e38583cd2272448c397514588ce109a8a1c8a50fe545062b18554a23b18a488e513f83ea0a1289ec6e10d7144ee230855aa2731c2c1e68161226f08fc1c74809915e0fa43b4c769101144d622786fea2670c6435c51318af244be2328554a25b07d4895c40b0b5d44a635f86270e21449e18c83a0a24b1c2c892511f8e16447c3b5889522261fd43b088a7224b1cac39686a30bf21c42889c38d0d52444a891c8a7224322643fa511f8e161fcc451838d0d5e1caa88ec09f04c1446e184838aa2330c6488bc24d074144561b983e6a2270e3c3008710a22311442fb510f8c1a229c886c89910cd442e35d86250e21442635e83730ddd441e1688651078a0f9439491059002440e45288a2a203027c66f50ff8cc2082c2e550fd87ea10b287dc6db0e8543e603680730609) (ReplayFast.packedGroup 6 0x198c39e51a581c60312263c615098d468e1f98428a2fb048c092916d8eb21d728aec0492571456e02492b6a29b00c4938476b849a1daa433c45b10cd44de02592b4a23749149035113807245b2883c03922b517f62fe914c9c471c2488948a58e16441a44cc6cd1c45224e10f91a2912319448d4488b80a245f2444c59f2559220e0bc929691031c3488d48778b3e496a43ac233247521b6386913690d700d48ff48698e1247b2431c647236d218602691a490bf054c8ae4857811245621c7c70d071d044e01981128b6f167c2db41e1806a07820f1c03503c5077e01a81de87f700dc1fd43fd806e0ff2052c0310149028601880a0814700c405140a78062029a093c045024d045e0198116817b010c05e41fd808e07f20ffc04703fd07ee02381fa823300cc08c43ff806e0ffa100c047040104560198114882f012420b44198092106220ac0490829106e024841a8e571c2c39545b98b3e16e23e7c8990f9d1e8644c87a090ab229442b401790da005a40ac86d10291efe43687be8eff21b43bf483790da217a3f0c86d0fc120864368836903f21b441048139106204a3c5c8830f15202e441881e8fa7202c3e947b190161ec23d4c80b0f5120a642a88288f5f21543d747a790aa1e9a429c87710d50fc643b83f090a321dc43a484b911622223f4c88b0fd11ffe3ff885090331ffc40c48498ffe218a41dc7ff109120963ff883a90231ffc412480d90a621823f1c8530fc51f2642987c88f83214c3e0475b91261d6a3e2c89310951dde44988108eb322443ac477591221f1235ac8810d691836434860c87e320341f840638eee018a3b7c77500c51db63b780628ebb1db403140178eba005a3adc75b002d47de38591f687171c341c543918e1a0e421c6c70d07191c5e38487168e2b1c2438a510b8e12442a397c70b0e5d45160289144a553014495452a780964a9a8f0c04b23c148ae121922aa25f15f48975193809a464a055c0e90155466e028919aa39b193c8e6517b80a245ea15cc0510571094e04a8252a2df00ec8b75175807645d2106c04f041910a60288428885b0144216442780a2109a212c051084910ae028842aa1fb014487e40b1807202c2056c0390159047e01d811e8187012c06140c78096031a098c04d0261031602580c4817f012c05f40c180960302057c039015d02ce01c80b283ef00f40fb51298e1244a2955c04b255549863159260a4ef18c493b47598eb2005a95cc0dd256f10cc92c52b5817e0244049861aa567018c08987890edd4ac695892b315d60b5454352b385b60b8452d52b197be2c6c1688ab4a49f050401b924ea55f3eac83583e120814ab632485b8a557039425592a6a55312a48a252a781260302952c24d07a20b22951c04b009e0b1a950c56918194a7e2f486fea53b1b243658c20a26b44d42d5529b8da6151438152998da614c2690cd211ce605dc7da529782d605dc669529597b2104c5e85293a52605e40bd8ca4a5273a140bb8d3ea52338ec6a684991c7142c66708e3702fa3ed2789cded216e12648584eaf9f5e366424c8fb09b37366c757819d1e254a3e78d8eb7033a368a3f9c7090fe51c463848710a51b0f1c8f347d190ee1f42945cff91cde0c948355289807600fc28452878cb213a42665285a20a0f9a389c7090e25446e120911aa5071794368926c84cf099c30d528183f20b3c14f51ad8cb213a434e47f38e2246b43f9482f90ee20ba93fc5712421497601d803f24b949f6450876907c9479e38491e70e2149ee36a9132a4f30c241935277807200f41798243050949d630b869ca4e71f643fc4347868e1ae23eac8a50fa9492e9258062a4e3018c92580a6a4df196c12683d1059949b632a85c6a4d7450c40052698da6499e2a386fea4cb152c37f52638daa1bfa42cc859111620b2930c5e90b55497e2a2852ca4bb152c283525b8c9216da3b8c8830ee2018a92cc4e1245f48bc031523780c648dc0ef48439106210c2a05257829a01e292ac83f0f2722443c9523b82ae48ea927d24f022a494e420878991261e22928c45b08f9490692081c4a49f10ec2a0524d80c60284925c77b0edd49263db81c48fbf1fb43ef524789f601e2922c04d009e0db243fc88b10fe1ad23f3c8990fcd490e44188428f0b22443c252419086220c3db523f90661dee449877aa47b056491dc0ed00f148e60778078a46f1ef43b752358a82467e031919f108948ce03184e3245f48bc3b85231908648be4418834a45b44141f2522b85e648a632d82c8a40f0db41b28109029a04c28ffc21903bd47be1f98500a3db189c38a51df8cca477a41ec88b1079219e32284d30c1a219c250483190aa20c28e9c15b046603c403c47fd90161ff242dc87710b5228e2b885548feb15b42aa47f391461fcc394c70b0e521abc1c542d9a36a2dac16c8b2d0e1618442aa855b0ac6057c2b6856f16ae2d34365864f079a1c9c45388990fea474c5b4863b226e299a8e9c6110aaa158c2ad815f236a2dac16c8b2d079a447a8e8c74716d146d62b891b4a16b065c85a51b58c22155244bd14311291eae33982cf05890c0616c8b6b0ae20c023b5c3d50cca186c2a9846908ce47441d447638b3e46d216cc2d90ec61d86308855a85b30b6459b472d8d92192439342d9a3da1cb45b4815f23a627b43b1861d0c1e0b64564824d0e16)) (q (ReplayFast.packedGroup 6 0x117433393b8a7af05248c9918fa31e1ae29eac66105894f4e0a785250261124e07b8116891b124c308848c8f1f0dec3f8878ea7a310c41f78115276e0fea9e7c1ed279b18dc2d653cb8062035c3ae53c98b7e148c21453c78c261864247468982ae0384912467d8d1219f430d53c582ee0452920c0f902d6045202cc06100ba0164920853a899b0fbc1fd44c7898e13329e1c65d0e854f063b787e305d11e0e1fd88190f054d76039935ca77f0c0c11982350e0d1d0636d8740a77b112c21553bb8c1e185424753b98c7a4cd29dbc8190f214ed68a193b390020f9a9d8c66f21ed4ebe30f93a78d7e1c429d2c6df0cc2082c2e3436b843600d40228139243d0d8e1b586b706c54e760a080f70a2a049a3cec4b1018500fe01f8fb30f3a3ec48a4854327391e7601f879d1f654d7e08686b889d713ac2124fad81ee04523c0c3110d711a4619a811e89cf017c02d806103be1f043c78781090f044c00680a086930d541a486b886b30d6435c4481a6be045201fc43f086a3ec47d7803f1d5a12040728d99090e1a4425681ab1f6d121e21f8fb1090203ac67080e51b3203c47bd843b1f5a10d47d783f308863ee4217846b09ce109c2d885c11eda4e949d881cb090d4e9612c84878b523d82240c03f08763eb421a8faf07e6014421f8fb108863ee429b93a7085e48941158231046a3db47b08f7b03964e9423584890902121c6708259275e366425884270b7a4ecc30d53af80b60184149807d275e07ea9d2c3f3274a178c25691a3275b1b84298469188863ee421d8fad086a3ebc1f9842f0b523d8421f8fb100c2109c9d285b10b8203ac0788f6d19c23dec0e58293276d075e07c8171022900fe21f8fb1086a3ebc21d8fad085e1a448cd84b11b3212bc8d1852b25520fcc9d58fb7007e01442218fb90a6e169428286b90c36040c0eb802f012a06947884691885e10fc7d884351f5e10ec7d683f3275601442218fb90a6e4e9c03085b10b7a17047b685990d224eb49da80e501d603c46cc8ce11ef616a41498f6103964ede12c81fd0f7607829dac42f086a3ebc21d8fad00a210fc7d884431f724e9c91284fd046208d423584890902121c7b08f7b19c2186c0e58259276236649d9c09101814ec602d8061052601f40fe93af814a1dec3e353ad89d6178c91253ab895a14a421253a9811202b29d3c54d1f6610ec7d684351f5e0fcc21f8fb108863ee4036842f081645249d2c4270bbe13f23ddc7750f754e8e3e0878ea7431e1c3ba81fea73f1e4c093539d885e10cc21c8faf25d63eb218ec31d005d1e762c68fba8ef31e743bc539b810e037c0604729a206450c39453999006200489091030e514e5e386939510a61fe44558728a72b1aac3589393a3864e46891838aa44b00fc912538fa43e018c3cb8811024e005420a538d842607fa9c5c84b0dd94e262fc91c2a70f1abc1c55385819e03347bf538382a60ce41c3538181b603446c9537f8dbe172a41cc80d10714df60e581fea6f71f043b753798ede20342ee488d8d8a1aec376888d110e216c90585b70bf21c4243bc6c923ca473c43b537784820a828d1c44523454dd642588a8a6e7072c0ef51538566038c17e5151879209048a89153071d4dc618c913ca6b70c649ad536f8daa1ae29b6c0e701654dae07080c4a6d3197c30d5367844247b29b2c19d1b314d8e35d8712a6c30c641e983a2a6bf1dfc3c6535d80da0c0a9adc3d1049a0ea292ad2550a794d66361872aa6af18ec1d7871ca6ab082c1b6523f81ae138c91f80a4a6a7189438a5351821204c29a7c3c3269b08ec98c534b870a4cf29a4c6db07a61cfa9a3c3cd16ed4cee36a933aa68b1b0c99653438cbe1b7421185c487230f348fe872b0c0a1abc1c85341879e4cfe32891fca67b0c441a051dd8db619948ee533b870a1c0a99cc243050d4cde12182c8a66b090c30d53218c4a4c82999c6cf24c94cc61cc86b8a65f3eec1cb8f20a65b1c5c8dd872aa65702ec25353298dba1ae2993c6cf0e812c463288b10a64b1afc38b532383ea16b2990c6271521137e22084de84a309441d2531f8b9a171a98ec1f50b5d4c6e35f8712a63302ec32982a0a62f186414353158b9a16b2989c39f0c354c4639986b8a61f1004280530d8fbe0bb2985c16107193f5e2c9858d1fad4c260fa86370b5d4c1e1d6872289bf48bc26f5305878e1caa981c091018d4c061239194a5ff022c8aa52fd8f4e060a97dc5550c221c6a97cc6d70cba1cf297bc6270e214bd6891872aa5e7173420685c4a5e3118431a840b258a160424552ef8a6e1baa976d1bb0e214bae1f98424a5d31c4444b838ca5cf062477752e5a32e4b8e198811ea5c304248c952df87f6206403144c9a26e132296ec855110944d67ed8fc90a2a3af22f7c5ef22694b6e31985aaa5b3023c05f52d7a416221a96ac7e30edd4b4e0a9811ea5a30c241c652cf9d1a4b3678a85151e314b2e04780c6a593465c08f52c78ede1f8c17550bd9dde145485e52c588161402961c12725831e4c3ae52bf88164af62a18500a40718d490152bb811e478295cc08f01814ade0848168a56b1b3445588a910b620f443b851b0b9a14dc38352ad8c4a1c5a8d5c63523554a5e319871aa4e30394062525b8c721c6a91dc6630aee1cf2903cda9032635d28ffc21f234147b63b787e305d946de11a85f6a353) (ReplayFast.packedGroup 6 0x1aec38854b5878208fc39444c18762480225cc4b90982186a155c2ab056e186a266c42f00e2203c266846b015952ce07c83250225098e03980750b8217da12dc25b0c02098aa58c14f0a4204c23f8c1cb008e1db43b787bd0f921fc40ef81fb05a20deaa57c0f902e652b60a094ab822a52a6929853aa94f12ec95354a5897e1092a51c20d004a02faa50c2110396078aa4fc237045e16b2a4ec4bf2571207e2a28506800b207c90f80050829526e22284bf25d5453e078914ea93300dc21d921ea92f0a0c14480e90159525690f94938f1a0452a48c0df010e02faa47c07f014152363f7837ca46f072c91b548ba9161db2243c7710eda1df43c48486a9171e2408c548981c60acc1815487803a019405640c3810e030aa42d39b058d520e037806d070d52060a581c6a8ff032c90f545d82925172a3ec63b0e3551ee8a187e4a8f3008c0565477902a1e5aa3ac0d923d951ce011811ea8e308c4142546f89664e6a406c80d0edd22de45b88b900f151b6453912107194b5696a82e6a2bb12648ae546ba4d60fa2a34c6430d86470a92ad255024d516e022945b1ae9467e8cf853aa8cf1dbc3f88892a8cb183c30982c8a8c7207c4225461864a047c6ab545f8c6e16aaa2ec103023d516e02394571b6d516623284ca8a5714ac35c545786c20d62a2ad19306b1514e6ab83251ba951460e781f6a89f03a48aa544d86321b7c1b3544b863e093c1d054458b5e08c42d5540982aa45d29efc6f70d714c7607092d88d1f1a3c342861a9367273ca0c87732812277c1e3937113aa1b2c2b4872b114e482c97b89b31156216c9ef89d9288a17e431289d108c2471c32a865913ae274c98e8898a89311842ac5409a8124f7c4ec865723e1511e0719136a7b74f6c442542186261ae2a04d4090ada2752350c6d506cd1a7e350860f0d3d50262b193df13b250842e694470ae215bc4ef89d30d961c9c455885b11325022a20c74d28815086a1094478ae215bc4ef864f13a550869f889dd0ac615c44ef86cb0e4e5084a22c8a724161dcc38848998b3e2262a21c1a91b2d510632b9348a87f052c09854278dae509aa1ed2f72396504238bc71725ae1baaa1dc5b70dd6103429b852ca87315ec3a154379efe3ec41ed8f90a7bf4f7c4ef83d327be277ca1ac571286743ec2b891b0a863215444a53dfa2924f7a211c4230dba14b2924c77124914f7e9f889dd0c3e274c2b58643285e275c364872d115622a44178851109650cc282850127be50c42e685cf13b61c1435c919706264b4aa19c7730a6e152c4ed85cf0dd550c69ef85cf13b61b4c20589d513a2104c269845b09414f7e9ef8670a85f1b7c89953df89a64f7aa16d14913a550ae9768726a85318e4391542787a64f0aa12c8a910961baaa11c56d0aad508631291ab13a1507e23284c4a83b08b417e541ba5ee26caa0cd3f113b9503e3bd87dca81b470c302838aa7e31dcc94d89db252e1d1c3a989df139e276436186430c661c8c9f889cd075a0ebc4e589b306e6503ca0685cd2822505e3769415909621caa07c2e106e61b0ca078805078e0f92a07c3730ee61fa442583270dda0c1c2e791fb13ad4fc632186c30ee60f048e188ab1152229c3e887e92242503c2e685ad03b649e44e583b127e226cc30585ff28270b8412e527986e649e2a07c8a9109622ac428877328221bb44d98373281d504631182e10ce54fc6a0883b127e150461e093ff0716188c18489b3281f0ec44e5540d83b616b2a05c62d0e3550262ef89d6a80f195c9075375a6ea470aa01c5710e794a6e3a892968ee71dcc4e8929b13ba1aec4ed93fd8a964b1294dd29b27fa276294dc77313a24a6c4ee875324b54a6e3b989d10d7649844ed4773a536277431994030ee62762a02c6d50e01500e94d89dd27fb18cc9fe871aa7ff190c1e09396a7fb1aa435187470ea2277c4e789db0c861af44e58723075a0ec44e689b3078208fc9c9529b8d761afc4ed89cb0a964524282850113a6102422d93fb13b2191426993fd25361d2c4ef93ff13ae500636885e10e094ffe4e985b123364ad49f989d4a56b104c8e68565115620bc250529b8d76276c2a586a70e0e4a6c38185e113aa1b3c4eb841313be159495a91cca7fb274c35d89db0a96140428286bf13960cc419c86b90da61bdc36889d525d6275c209909ca7f71d5431585e90b5a0cec38353f9a4d60f929fbc6db0f0120a64148878a7eb08fc1c553f1847e26ca9f3c5cd059e19ca930c40b24c14c762e691aaa3f71b7c35c512d85c24132579c63d22592bbe8fd861f0e2a1c442af86a30d761afc9f393f127de07d431b931d25e216b42048ad115ee17342f091490782152c579919b15de21dc2098af127e71b4c2b6852ca7e34fbc9f692f114a54fbe9788ae0a7db190c9f751fb8c3e47ec38a87110abe1a8c35f93e70756190c9f68ae114a64fbe17093e8a7db102c31a85af067a14229f5c33d0a054fa60df83c71012470a8fdc61f27ca157c38886bb0d7e4f9c18991fb26de2bda8fdc313081618d498e846123f6124424580eb22a94f9e56092f1a5e247d29f2c61f0e294f8e0fa863705054f869c588a8a7bf102c4e853dda206470a3e9c7d310f54f6e8818726a6474724393525d8c6e4c8a2fac5f524ba01e29ecc429084a46049b4410b82161ae29dcc08701be4554056939b017e))) (q (q (ReplayFast.packedGroup 6 0x110c8bf8e510066545400f801b0f2e1e6c90f883b019201e49ec903d0a2613ac7bc853f02ae1ba481153d9884a12b4a52939da06e48960688db8a33b48947bc919d206a11240159527084a4e749ec55278a4a147ca6fcec3032a40f29cecf79097e40f40ca8ec30a4a537a8ced2251ef245fc094903f1ca2545407a8049086e4e7481b845309d6549c761814f233a5352a93d2251ef24e7481b94ed80460654a80903d1b7251e625980e501811bd637a810aa73b0124a8a8129207e10dc8bf8e51244a3de406d80f509d65252912d2250b0a40f2912d39d206a48947618045025240fc3c19037088205648bf8e510066545428c849728f2113c81983ef082a206ca75c75d2796533606894eb19f951e600f801b00f20384a95539da44a3b0c0ac801f0036112403c80e11b7216140d5903ca44b04242c28556a33b0324a4a517faa4e39423c1c45329d914ae239878329fd04a6728801f0a5604a409e81411ef245fc81c4129aa5214ac0948e5101ea04543c68815244a11ac8ce903308760ffa912ce510252533429594792a2a03d406480eb298240da8cec0f5022a1e4441d94cd2a2a007c2449037298210fc06880c901b636e429d92251ef2142c0a58ec30a26145481e949b206914ae728952719fa04a472880f5003e006c08a852b0192034c06b80cb1ef240dc6dc845529da01e481c814b273a467481a539d9d861e1c3c9939ca33b008c2dfc4b1018114ae09480f51ca25334a8a802b292a10bca9494c1086a40dc81a919d0d6e16fc21484270a56149c2588ec3207a54ae0d58db8aa3b16fc21354cd808a5334761517f88ae5492094ce5102523de4275c179207504a672884eb29f63b0c094917f051733f40be903a85030a04309828aa2ff04d47f4951501ea008c00f803901ce45540ac8157220e095481c9023064a045c3c3878d0f261efc9b9900d22fe17049ce9034a9f7007c0848f2902d605c47bc8cfd029600e2275c071085e112c22a845708a240d481b903920660504a7d84eb1d8553ee22b903908a240cc225903507de115481b842f00e2008c28a951d103653ec3cec4950932541a275c0332a2a008c0848f2902e233f49dc80ad1b7211ac27541299ca21e7476181091e5204a49e8c173207513ae06894c8825339443ce8ec32a4e53340948f79029613aca8a80f50046007c00d85a9292a40cc064807922c6115481a903727a2035c2359502aa4f0504a9454cd805601240239035201a04bc22585c1085104a63ce8ec3003e006ca669527206e11540948078aa4f5334275879d1d8604247948e512a47036c0b5813d2a2a03d401194950092010c0c790352a3336e4a8c903ca99b39443ce8ec302123ca40b5813d09d6545407a802b00e20324a4a80490086063c81a8db9207a14a4a5244eb8f3a3b0c015842f2a4640d42d49033087610e481c9037029e149427594d48f3b00aca939035089616a4819879d087610e481c9037299a40f4a7681951ef153b60ac80ef29a94f66a808db88f3b549c81a85a92066112c72880292a5607dca7685a7089604d402280332a2a03d4011802b2a5a0ffc40787770f261db43ce826d015a4f6428581268f3b33f414380d70196090c81b879d1b7154b6011846b015a33f423c903aa9db04d402280332a2a03d400f80c900c6525440c83ff2a5a53b47bc552d80da00e40778cfd08e640daa76c17729da33f2a95ce512a4e40d42d49033026a011401995150046006c191831703ea124c1a0878d102a487c1ff80c908d6458c057815719fa034c7bc5527aa4e548e2189522aa4f3944a939529a9c240e2a93d4772a4716a4819551d826a0114a8a802308aa114481b90332796133467e5515aa3a408c10a900d2a2a3b0ca918105232e3ca41ae819f206151de1f7939d28ee0ff2a92c1590071548ea8e9023044640fc10d8fe90b521422a54d4a90925548622384ad08495476a8e8fe9042240341a9919caa3f05c4a6b551daa2a3b0c02e80f50056467436f83530dc2403410b903f29c240e4a8d90350a2a049c3ca877700c216a481983ef07f9546e2258428aa3312fc0605517aa1e33f2a8ad51520460d540855515842a4034a89c3610215544600f801b089a48e2a87c46b2a1b039c056550b81ce4552a84d00d06a2408aa83c0c11b71541623584732a0702b467e55018322062c76181091e5153fe06b8473014553f62c59040a9af01fc051457f8db215fca5d480b906a20cc405877b29ae53ee2198414a9f308dc03c46998bd218ac34c54f7821604c2a7ac35706be1ae2a79ccfd28de36e2a78c49509b953be2248424a9c3538481e8583208153b60c894eba77236e2a74c08701be02b2a73c103026153961a78346a9c708c48b154e18a8653747bc94df831e0654a6f54d98ef61ddca6c54df9d8652fc79454dd8b224102a6dc237070d536623c817b07f6535e00880a2a9ab006c00f80788033006400e8078a9a710cc24b84dca9a3005400684790f06028aa67c4790145533622984ad0a3e1092a65c83510661e2c3bd8113001a028aa64c04907de4b7aa63c65f0b8d490609e9240a98b0ce48b7408b8116023430d54c38a4252faa28c22528a152560199494a98300cc0a0843f292952fe0a79350a97b037c8aa40398072039c03c44ab895612d430d481d8eee2072a5dc6630e8552e61de8880a96f) (ReplayFast.packedGroup 6 0x19d29e8c2db0ce50b2e0a881c685870b2c30b82c2a797191c15053c98bc24e929d0cadf21fe2e9a9cfc6330e454e768ca92558c261c8a929c3cf0176354a7d6cfad0915493e8bf81b4a44b038495c519da6a2156a8bfc7af115940e6013802b02d2156a819c0e7201b02248aa4fe98d7650aa7d6c63d22aa1232794c6550b89202e09a8fac8a7b149c975441d8a5204c2102d4d3092e202a095d21f108a14fa00dd529206604ac7619039003640d4288903d0a7a01240818e5101ea54547949495083a53f47bc401ba07200ac7f4801b00ee142c2148205003601dc01590390a1610a436f84cc9fd300ac0958ec3003601dc81c850b085216c429e81031ca2545407a822b046208dc8068fe92046072c19293a1022d40e679494e1207240cc29e812b1d86040c72880f5295540fe31585aca06740cc81f84432a5140ce0958ec30a7a040c728801b01ea08ac1188237201a3fa48118325022e1e343df94a09e5304ac76181031ca204249e88f288a7b04ac761810322fd04ae29e812a901b20342ed412b825654a2266c425298e10a2095c12b0a16011400d80772a2a00ac28a8513206a40f421293d9294a12542568db9206e10fc2668f29020a394401987710efa20d40828e512066006a40ac47702fa1e6e03e879a899b04ac289903d0a2a40d4015801b00ee142ca5284cc825704ac40a919d1ef144ae31a912aa33b164c820479b8196028a095d037025614f609d95288257467472881051e5204ac00d806f00460674a83412b8f3600ac8ce8e51020e14f424a81051e52011400d806f2a2a03d4011812b206a00143ce519d8066011400d951501ea48943cd919d243e1e542208789207e08c411b90231fd20c9408b52258f2e467607a8126a06740ec8198cfd08ee05f403e80a2a06701bc92993a8902b0114a8a80f5005604dc0c48f29021a0414728803329da40dc06d853d25851e763cb81268253072c0fd401b8252006c7bc81031d8604140c48f288f07112403c453d885e1104219903f206a10fc3c19038803704a40a8801b0a7a53523c1d3c90d7114f60828f2902063b0c07084cd833a36e2145c4950a16109200dc01b29ba40e200dc0710252040c76181051e52008c00d9035025706840ce9518803704a400d9037051640cc0818ec30a2a04ec2178071008a5454011812b279633f420380ac8517040c7618515085e01c401183ef0516206c3ce8414851700dc0818ec302760114a8a94ea803704a40a881031d86007c00d878301de544481c8079206604ec2178447206a14541f7812b101e0ff2095c12902063b0c07a939e8253545407a8023003e006c7288033025240fc8bf919d2072110c14581091e5204ac266814b0a7a40dc077951100f240cc223903500925324a4a846b02e2540a29ec28b02123ca472893d1051613340a5812b025240fc8ce9039088645fc728951501ea008c00f801b292a04540248043000e002c3c690351b721dfc40a80e100f2111481994ff2a2e0fea266c12b051604247948129207e467481c844322fe3944a8a80f51ef205ac2669033249e525437480472a1113360848f2902d6110ca8a80f5292a0124021818f206a36e481e85292935107606d80cd01a653cc81b412b825640d4064828b025240fc8ce9039088645fc72880f5003e006c20e807929f605340a590231ef21ba406d80cd01a614f481b8db919fa1444a37903c883b107403a812b206a032414581091e5204a481f919d2072110c8bf8e510046113481983ef244a33f4266881b24aa105424a80c11b7203340e38f78a4ab008c728917f233a40e4094903f08860a2c0848f29025640d41f7922519fa144481e946f1b7203342c48f78a44b032406581d71b721e1c060881b092a12cc20a8511207910763cd903682570324145802324aa04aca6a8447083a40dc0609224a4ab0a2c0848f2922fe394407a9255022a075ca7d8cfd2772111c9ce525581920a2c094903f233a40e4221917f003e006c3c8883b24aa40cc2228079029a408ca80c6e90a814956064828b02123ca4094903f233a40e42218e51005649547bc9523019a40dc6dc94cd888e12c421252558f1a205414580c9025240fc8ce90390886008c0a594d5088e40dc06b8cfd2a1e0ffa145c129207e467481c844322fe3944a8a80f500563b0c022828b292a495428585130a2a40f481a93d9a7b2111c81b80d701a233f46dc9477897e4e6a92ac115273e1e1a929c46b09b914f608a92530a7913ae408806285173b0c0228129207e467481c844322fe3944019951501ea13ac81a851524aa40cc14580c9258549568ce9039025240fc22194771ca10a2e728802324aa40dc1458489891202b292ac129207e467481c917f1ca2110ca8a925489d73b0c01184eb00e2111c2229037206654143cd919d207239440228129207e110c8bf80332a2a1db43bb83fea4ab0114019919f0f37035ca6644eb9ca213ac7bc879b0a163b0c81d8129207e467481c844322fe394407a801f02fa33f401c815720461ba492a479b9d860114094903f233a40e4221917f1ca200cca8a80230056109424a879b2a561dc441a9527207a12b4a5290371b7254047bc903b02fa33f4a8784dcaa4f467481c917f01ea549aa95c79b233a40e48bf80f500564f6481e95278a26049a3cdc02b008a04a481f919d2072)) (q (ReplayFast.packedGroup 6 0x177c34d5623877e0e2ab10c3bf071d587e6f58ee903223ed2b0ec1f92ba5586e1d7953cac330584787561787aa445ab0ac65d0b894cd631d9334ac270b6cabd55dd877a21c4437887b22421f543b495dcac230b6cb08552d86e654b2b08c6470ce9583e3748fa8aa9b07b4aa6560daace081c8eb5277849a196c17992a324ee0f449ad82c5040e475ca9d560b839e0a12b04c4f32c0f18bcb02c461091d580e2ef93a48f171e2c41a560184760b44acc55ff82c206fc0c155fd848e0ee2afdc65f0b8957e618b86b8abef159c5a8554baa72552caa246b18c121ac41c552998a8e4a62afad0a50b163e921d2c3a9074a0c4c1dc55f388821dc2af7d5ef1f6957c60b88ce8abdf0e5c7d255ed8b9a0fe42d555eb8da21712af4c6350b59579e22d8852aa9308fc170886d2a92557aaf2c5cd2749578e0af92d0abc3013c02885caabbf186414255dd85b6191cadd937703160fa2ac1c6412b05576e56382d114c957660af935aabaf43ec4ed55d5839e0832ae9c6410b9e1b142dc559d85b65672296c6d90a5957461e99300ab9f43ac2c98fdcab9b03e408955cb8b9e1b1437655c995a62b549a18ad6ab8f0f0ca9551f1863247c2ae2c5cf27a1570e12394e0ab83191433955bf863655322acc4650ade1562aded35f02d156ee1de8241071d56e62cf864b10a556de1059164ab4f09041de95a6ab631914ad855b58cce119430d55b38dbe082c1b4544988c21244245858701d64034a2447d38fa619d2ad8c4d30ce156be0b58f2ea63f1f64428829f0ce607e498f55ad8b9a4972ad5c65d0dae171aa5dc577297556a62b890fb8cca0f5c87d55a782c2569cace446f88de19d2ad3c80322420e3aad2c027005605a2ad1c3bf07862b728b4c62f22d1568636e926cab3f520c8b3559d8786566e0df83e8ab33027c314825eab2f01cc03682fc88ff116c23f55959cd2345c0bb8fa4ab2718a442955919b2e3aac0d58fa6ab1f05f47d2558d9b463adc0d58fdc9dbf563476f81991ac556360ca81911bbd562e7068e4103563532ac4cceb190206ac6555587848e0c4c1d583a6a6030eac98052098c8a4822ac2c1991abd560e2e78672a3e30f4c1d4861723e156067978f9502da3432abfd35d2ad955f604580aca92f525c0448288aad703a405952558c1e18542454e1da4aa0e9a690d56b1c3a05e4690557b8c8e19caabccddd1f4a064476e511987a24462abbc063104a1372858c07100ea071a690ce1d02e63c2a64ecd21216205e40bd8c9c9c3b38740b78e30aad73e0c72a816b1e5555a6ab59569156d2036220880caaeb03ac806485590aa21baab9c2c50586199c95c44c98c2e18642645571829e04c2ab7d0f92adb03b40e353d584164f52ab5c2e105a22c729aac6df26a940a681483db07ba3e02814d02907be3e4aab4c2db14b9559e16291e10599559601380c0aac751142fb85aaaac31b1432085cf0b724b74376555f8c46097a8edd1db222316b488885aeaabb16bca2281f6a41b0f1c2b4920caab702240585559a8222196432886eaaaf18c434e52818caa1a6c940926caaab0c440f5954caaa717341b786ecaaa309348ca554f88c218bc989554d8496081c0ec554ba74a43fc22582b90ab555260b683e8a7131b0c35d88031002482c88193890e214f4632393d0aa8f11a4017554588ce15528e3c461238d13be27a84eeaa8719642b784caaa8318c41238282aa7f4f84a34473f8e961b3c39f47ab8cc24e9410585cd0f5554a644a86052a5154f61239126aa77090c318861aaa7343fc9d2953788961092927c6510ad602ec927872eaa6b194416d880923f9505ea0b8672aa6700941229496a5db4bb48e1524789f2491aa98d3a7112e22029fac309261545f618493f48beb01148be45f38be617d2002c0450009443e385910e8f3b10d43ce420581ae081229ec4450a79532621894c890cf188443354ab8c3e52aa9e8c61f27a13fa63618fe8a9b3034ca6c53d782064f5a95ac64f25694e563019394aa2304eca8855018886540291cc04d247152ce09f94b2a073119c81c53c5827a4f12344c2370d113f5e2c38fd6a6671d2c99943f18b420fc2a97c4b324e112be22584aea73b0eb49ce54e78292539a9b9c21126e522663258898a757111c9d5538581a24e129c0c0dd27014c8630f932091131b24444485f8076217a4e6c9b3139952f63a8925aa8b7021ca5e40df8086516a061c0df01854f0e36b93c2a5d7111497552a9888e4aa28cdc4452335443e2cf910f23c954b616d93f8aa570b6c93e93aea9c30f4c8934317862e538293cc6bd24f14fe61de93f929714ce61799338a9bb1b3ca6e5529a2860e2aa93c1bf07cd1c761d8871caa471b6c9af55198bf218049c9475fa1fe082c3af45c98cc21722a8bc22d03ed545621f80dd0eb921763bb885caa23145407f8126a8c74ae433392d8a71f518c29d479d80921454002d38f000a000c3ce407780ee01c4181550f8cb20c0aa84c0e509664ae2a83c0f9028254160b98114aa0718c434d5501828e5402005c03710261dc400583faa9fb03a480654fb81c64b62427c77f109d53ce3c68116a9db183c30b8282a9d71f843dc514f846a453a04ac097012a186a257c5bd095e109a244c0eb0911538618a802ea473052c91c54dd8e924842a6ac2ab288d534e22d847aa9570b8497b93d9a396) (q (ReplayFast.packedGroup 6 0x6446f156f59b92064476656f3880a1422b78c64b0ec55bbe38c93150ce55bb6147910ca64b157c3129324a7cf21449f3403b875600eab34c859094d54a61e6856b0e5d1ab635986ad0d4e54661e08ba7aa3259a4a94871080770c4c01d8ba6add736840d48eb4add3368424c8fc0a46f011c91b533987ae52ea5d3cba72b0d47ce97b91f3244d193632685b689eb18c499c449188c25b9424884f5201950ee362943aadcf18bc27996e588c2122a5d3cba726015b8e9d289faadc30f0497656df8c861b0c44e889b112a214442591030ce61bb41ed9468aca71944b2956dd813e350ab6dcb85257e2e62b6cc64f0ca22b4ab6bc10502d1550e2329542adab07e488d56d38c7a122ab68d0bf032e380a99fc3c5267d5b3e3658a32ad9746ec8fe5387a3fa1cac3029386a4ff1d3493f56c391564d02aa7c63129da1a729f0c7bf0fdd1abe0b092ed0d5e4ba2989c3c717b9484632191fca3a756ec44b94b6a353196c8b44ba7873e4c4ca4b81eb23ad1a2e345861a974b553c89d4ba38092011c2dd4ba18c5e48125cbd21f0fde0dea5c6c6c327c2595a5c1c89d10a24f425bac54b0e0517be32b86cf0bdd2ca604792b68497190c2b486cb0e4d081e103824b05892b5e16d92088e03023c0b4469986e629ca2f7c62b0bd21a6494f85ef0d2e474c3804a73878e4a149ac49fb95ae2dd49088ba117062e943a38751174e2e8c1e386c328d222bc3b489fb037e4fb453984c1222a2ca25c1d21117422dd456b9149171a27ec0df91a9112a440cb5c8ba70ae25a4c8a28b83172e157c26995cf8ace573ab5cc3c7255315ac8fb51458ae215548a485432cba45148cd92a900e2140c1658596a4232b5c3a68ba716ea0f1c4908ba522922e342b5921123ed2b5e56b96cb174a15b42b89149172e2e9c5c691cd2423229c90589fb23534bc45c184ef8c4a5b0a246c40b091a51142774ad7ad722e9cb6786db23ba48448d48ad717422e345ba80bb05b6381c8d2905ea9f31154a7c56cfa2922e342b3920f172d5ae68a48b8d0ad647d45c196cb174a5ae487956cd9c0e064478256cba5f624845d096cd2d96190c3228ba70aee2e32b66c56d0ae22e5c3658ba6ad975b2c2b785630e3618ec539925b170624845d08b8d16ea1c9c8e496c6ad9746d45d356c986e61af437656c785c24822909c6cb242554d61e29534ad8b1b5438256c38abe1c52b60c755253d5afe3618726ad7b0b6c1f456bb865a076c8df56b98abe27eab5bc3c7140548de1089236ad6b09dca7e550f84e25142a23c0e3288e543c06256b3875e4802b58c5570b2e5abe0a89174ad5b0f7c83b556b816202ccaad956b26da008c036811f1a415aae01196a980da047ab53c68301155a9604f8a88a7d744ac20593eaad4703dca4a558f82ee563aaa1c4e92a8558963159624aceb1b2cb3a45bb8d9216eab50c56d25311a260258688a36b1d1c8da47f1806a1fc2b4fc13d29295a765868b1508262c12949d2931fba39040be8ceaa36b46d438d516d88b6134c32284a5094202dc05c916cad3720c43fd56158dae5852b4cc4cf091d5a4e2b891f48bf717ec9d351b380ea5a4a8a2d1b322624512b4bc09f15415a562b68422ad2701b427e4de99f6606446f4569187f2173496d54078e9a501ab47cb35157e0b5452f54078aea501ab46c241071548263109208ad171554b44c6110e45540e1799502ad0f190c33856838c422a52ac9c64f2b25503ea0782e6982330442ef8c16ac4b1954b1252efa356102c2e692ef0a0157b633895ed08f94f9e92e93e727c5101e2808505080e5a0aaf3c6252bcd59960af913a8fef59943fb568590961ad2b41c11d00f11c7631d871cad03466c299567f88861dc28b6c40f22d914c629886dd233559f632d82c68a0f466c283567b8b9e2262211c543084559e60af8556acef193c5a556758c9e1594397567384860b1a97ed2fd0ff559c636e86610b8d099613282750c3559be23480aca69b0b549a6566d817615ac6f6566b84760b54acc5669aa324bb2b33d2cb1c0959963f48326acc708cc8c15661805205a2979c45b0ce24bcc250565fa7365424247565d8af614b2b2dc70d047e564e22d9592acb3173c2db56578d86484aafdc6df2bf55436044950cacab04c41b15653879e470aa3dc64f02c20f342b5946d0e5d0caea3d832aa7270f2c328824127254bd61e691390ad24bd2b28c09502d1593e0b083cd28da470ab26c1991bad592e30b8286ac9318ac2d556478c620a12b22c4670ab9100e20183f6aa8f5514aa38554a81b440c8a1940cac87193c2b587268b7719242dd5467843e519ab20c3c92a6158fe07080c0863b0c6c18e563d8782447ab1dc1612b75483e8d98615241d58e685190ad0dd241aa046c0b12ab602342ad5637a96a1f32452c3730d862292b19c6292c6541be814906eac6b1ac4886403b807a00ec1a256338c9e116c9cb54398cca1b64a1c5631878a58ba6ddcf7b1d8a06446dd534f85a24d3a304c70b0c1158be32891c2a4db1b7c93653958c86187c976516b8cb645aa35ac7f72729182630486b510fe1ff49cac8a9281918263049394a40b196c902562d80fa032c052553b8cb654ea7edcfdb1c02064477f562b9fc23a240bb8d42aa570dcca95515182c24542907c57b241d58a68558de303563b82afed5fd0751589e1cd861aac4b) (ReplayFast.packedGroup 6 0x588abaace6f02ee3472b56d6ad1f760f6c7cd56ad87c25ab28ccd19903895d4e1cb810906d940566e4829320293dae6ca8f6b05263dda7c8cf911b2a12647c757518c5617a42d65257a512013492b54b382e252caba7c03708e610e496f42898c1e185c144574d913a1c527b4cd9305363da263fcca9032231faba5c6db24fd3dd66d382931ee92e0e5c193aea0973714825829b2021414624f9050ac83187cb2050179b960a4c80b5749832e06a4753523b8d9e1d2c91d57478db60f4ca5d57458e3618ec1d9541f8cb213a42b7941ea7270c249c949a38796268a60ac6551829268e12089a2ae870f2c44057419746176ab9fd22d23f919ce32186728e9f18b43a7573d849a0f449ea573b8c865042941c1f925055a8e02296a28bcb1b442f286feae73152c3aa86feae6f190c30f942aae6b06fc539517d878245f28fcc0452585446e9ad831923f2082c36f911aae6706940ce8eb8ae6336940d08d5aae5f1994b9753659e224d94756572f87ae1cfaaf8ce3f2be23c6a72ec1431cb95cb62e78c2e8de34b5c378474f8e9e1c6ab95c6e10f01499e3a89266ae53013c02586190c2a0b32b93c5690ad625e2a3fc031008651fab92c66f08824b1aa39c06f00e651cc8aa5723ae422bb41df8adeae430f341e38aceae3f007c08f571d907e14ea006c77b0f120032b8dc0d903895c6621b921eadbf038cb6f54d78eda1deca6b400d801a028aa6bc16d29ad5c5e0b580f929295c563358304ae2710d48cf5231887e1374918853aae231d542ce570f87c24922b86c515233d1e6e23b879a81431dfc050570b81de071ab51c1352d455c1e0a59350973727ec5cd841317215c1603f80d50141105624a8414adbf0acc96c56db88ee029a959c0f725655afe10a81fa9557190c3248aaaad6319cc8e5d1cb0b95597603981c6aad30384165538baad24e2c5f0401980324552afec1572ad954ce115820c85db087c06c82eca9c71b342dc5475806a086c9244c138c82191460953c58c8250f29c5caed05aa2a229aad17526b54c4e07382caa5fb151c38252fb81c2071a006c00d27894a962a18504a49f28fc52485cf1489483e32d92a4a3e747cc790817519dd47ce0b7817b19ad46368c68e4502f6329a8c6c179231947669c5889a8b771cb48e785baa31b05f4677510f8c4e52da803d059200e096469b43a3abfa0e8a104c02d0412109a728c3b92231309672881791ef123a631b85e10b59239e2b188e711d2452453785670ad6443c5388a790e9a1b643fa95451849443e2b3856b14e2483c53c50e582d20094aa350e3a1d6380c24c90e2a1bb37f424f90dc8a6b43bc87284991c0d1396370853488bb1964028804b08ba1392879c45b256930f632796be9877197436b95e0985f187c35d96df296d171e330820b0b8e4cd260ac5e52bd500f601e94e2909f213c2b0497f822e004c0f149338c4e0f14b1782d1047647cc45588a70fa2482c12f817b0e29248e31b81ed2a65128e49984a30ac6248c60a856b0dc214d48a485552a8a25fc612d5f9088d14d602680510a693056251893312462ffe8a485690ad63022491cbff26e230a2223c5570aaa150c4918611088e14125ffc567229230625eec09f180524d61b995269267128c5d691490ad62e3a223c543257e51748ba96b10a5e01b422344a397fe24d44998bdd0776158c8da8bab22922e3c2b38b992db61b6422d862516ee30543a587430d7615542a184672bf25974595840d06e61c4444e88a1105e1da41f381bb0332165c87d84cf15b2194c2514c15a5f245125ffc3d317bb158ca194ba9855644da58cc3cf249d12a61ef9094888f111c8c684fd0952186a3c1c0510f052ace04f92fd10d9290610f94748ebf0c64105935b26aa1d7c1b282a3829a4d4214ec2a30c0a0a724d2c23f0796268e32887f29147192411f8629221d1d8e168904c8e871d0c61e93131482269461d8743187a268c2b78c150ada3094b3a88a72242228c5d496b30e8630f44d1856d184a15bc60a96751566269461d85631482229c89088a3175259d44578769115a1ebc455885b0c9e1b2c5ee81bf27d20f9c16782d106de2c64126935b07a24f540af8c2f03661d8c09081f906c5228e0b088a296c7058488f49a58e8630f44d1856d148226949788bfe934b30944d288a72416157cb8349a5a41a2f724d1cb6318761d0c61e89a3134a29048fa8bff0abe43ca5b1d2fb134b155c0af8743187a1d5c5ee83c713465c14453912111462ea40b391f5273e2ffc5208397075e2acc05891d8934715a42b58c2522623052451c86d25a22acc2608b628e8715c4aa288a30aae057c8da8c3b08c22ffc31286150ae226944d186db0e8657e41dd8b630d7e1c4444a914325a20f4c5d457078e2a5c1c389481d903a1062b84c1771a25094605f92d904a15c1e35f8b630c4e18945598af317fd5c168fe872b23ca47dc32886cb185e305458c91f918491f4e310864705aa1f4cacc5703a3ca473c44457018d46470ab7fc6cb0ad21cbab7ec6a90e215bc636696f0abf311a4afc55598c4655629c8c3c10fe71fccb7e86a927215bf68e186a30fe54f761df93f48b97187c38845c78b96171c1fa95368fef0c2444086bf0fed02ae04580aaa3e7194491391f310021a8c9ee56fb9c2206446a856f984b23b026ebcdd71f3a064476b56f79dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c01892f111ee231e3aa93fb118d23de8cd870f030a00c44be89670826157c23fc47f1a5d231e2a5850528ba140419a93130b3a122404489088e9f1d3c4c541eb8a9614048a4919b27e6187c0f588c712ee4bc44af855f2bf223da0f5c1851216152c2809149233649ec0f54335998e34f428a8d3083d7152c28293f329ce046c0f5913b124a0cd20f5c54b0a0a4fcca73811b023a14040f59313038e245c03285a906761c1c0f7858b2a8d07ae81c854b0a0a4fcca73811b0a020cd4a4389250ab618442349289091202c4017859d03d61bcc2d64925811205a219ac917066a4dba48ecce3195614546734917806200d46788cf30a2a32b2485c90b12271d2c2b888f89217242c45a979924f6244a485c61f0d7e4a3493d88e12f3224fa47cc54b11f12426234855a91f35d8c8a547a58d9e49fa23fc185006a00cc28584132346401473d909904fa0cf41dc418784c2254446a818725e225aa0c3c031006618942af81bf030e1e94413847f22922602130c18504c24a6c4a889210e8646d44d686c90c82235448488f92d66130449b891d0612593a484d1b5135a1b2446a93ed12421d0a130c9a90a9626a48a4898312a624244c882610daa1bfc3a58755135e269c8e688ab104e23dc8d589709213098448489a70eaa49a2484c261130649a43a589af2d7222ac41388f7257e25c247bc031006e232e22d862109a611f23a7c7550d631b5494f42618b9a260c0c285e904c2269a195c899239e4732130c261135e0f1c43b840d08264fcc4c842618c961d2c8ee933b1216249416d80bb0ae24c9c1e9893b29721fe43ec95a326ed06160c2899b119609844cf832b13321d443a7871b132e184431d87f511ee262436593ed12950cae130899f0d86232c0c2899b006a0cac35889970c86252c48489fb0782470c45588a9114e22bc3e887e922421da4aa4927911ee0ec448b490984c2267c465818513360ebc9f688f68d630614490899a865706149cf899a84c306148da899a830b0cac47b8627119600c401a89630e2222743e882610476242411f89fb113e1e9c01986b12bb20612358c6b11195258e19588f71196189c018803512f627ec11f82610fa222744b1497b8d7e245c35d8999065623dc4658627229225ec189978513121ae4367899f239a229c90589638e2a1ac62af86b086570cac358d2f112c50cae19589fb0cae245c35f914912f61894388889d104e5d3423f46578c6e091c1d5958703ea2bcca4b432ba29225ecbcb89090ca6252c12083bd0656245c32b86a50d520e2c3fc8af32bce258a32bc94b2f2e2424195891724ba17340fa8637077a09048a4897b0ca600c401a979d0d625e6c44e889510a2579c39493d112c6267c4cb84f30e9a195c34e8ff9015633dabcdd79b26115e764a5832b122e4c243fe88a12f371c44312840b12c50cae01a80330d7e52e4184832aaf2f252cbcb89fb11965e661df8031006606fc0b0817f0f3e1ea48a188a11c455e5e4a5914912f600c40199797122e0eac18995872c2e057c4cf96b9114e1e84bcc5797929600c40199797113e1e9c9ad815f2f33232c0df817eaf2f1afc38885cb0c4a265c8b5896288ff00c401b847eae9b157c46555f9904e5d32944d2892bf11e0e9448782a1cb4a24872448da51212322f7d2890bdd101e9448406863b4a2418e5547a512551a923d289248d48e69449238862f4a2418b514fa512453a43ad28910e91dae944876a86434a2419051d7a512475a114d2890451458e9449162805f4a240174079a51201e2b86c13b2e195e565d98af105a22a3281ad037206a12646dc57939a3a09647fc5791872e0ed2baed6f1239e59d2b65d6cb0b95481e90381a9032e3af2ba7c13b0a2a1264918400d81a600322e3c6df0b8d111e2b68446a46f00d491b572189a65d72b36c3cf2e410bb61f082ecaa53193ca94400b826a002a2dfc0e50b7d446e1e8911a82530844094516d8ace45b23f8c2190fe145ce04a91728993184c26455e78e12579aac9c70b2b2554fe1e7966ca5eb1b2c97a54138c46504aa87c6c32a7d1e7609d879ca99300dca64523da512115c11a923c82270cf4a87400b81ee044a003c47300161df4051800700225d3abc7c27329f95e36bc68fbb1fc606bc6d4578daf1a43140cb8e06af1b066c0cc8df0af173eac1ee906aaf1344ccade53a7a416448418493a70c020e2abc3c3d70cca4cdabc2c6d30d7154663659518af070eb488c560da512059c30a84652c195e067818e0503223f82bbfcf03033a3812bbec18b1add5dee1b98f90aef3065c0d48eb2a55b157c9565777875a4e7a299c051009a15143698532aeeb05140a186ee89ab116c26a80b709493bd677a84991df53f160cb81931ae121e6028804b1f9e369424c8fc489730c449b7427f898612ec30d426b84fe09ac25c4831906221e2a7cd28929f1029e069817b014d535e01894d6aee70fbc21883fca5c7054c97157718062035c3b7576f8912140abb6c1bf06e60462bb5c13b233d5da68d1842b08921402bb3c10910ad497e369925eaecb01c403785f690b31b1c32284130b9e16de2db885909415d8e2ab9761ad5e1412bafc0330062325a979c64510a220bc26992f2aebb116c32284a0aeb71654bacc0ef0595408614b8293204136d66e08db5052237aababc62304760b5412e5623847e) (ReplayFast.packedGroup 6 0x391a726c21b0446393280cd0191c7e5d7c6a68e0d192e38cc9258e42a033034406d8d4c99db133c821901910161e343bf8ced2d463e5466e879b1b2933b67ef8da70f3633b280cc4cf208640646ad57a1864a3afa6e5cdcb03263582bcfcdc71e5a06747655799a6a23cb2a7fcf891b8e064476552079f1206247654813a40e37c47dd81911ddd0ffe23994ff0efa204c1ff4e0baf32382aa45c033291539769938e5cae9b036cba6579d827e04f409a8ea89337266c66d579b88720ff2a8fc78d0efe547a8e0c04b23815e66bcc818b03123522bccce0d033a3532ab2d29f2aca065c0c98d58a1cf110421990e6ad47110411196a29eff3dfc06980db1a013dfe66d80d71efd19e633c8d930196336a821d0432f365e62bc9d7931b3d5e6e06b80d119015e6667280cb1b3d410e06980db019a322a813d02707ba410abcbcf211b52067475e5019808600cc6558ebb1d6e3aa440a813f20315e4ebbc8fb0a4971e6c22080450272088c9255773832206546e157639bfa064477e4e0f828604dc70757538b662bfaba6c0cd1bf957ce9c293811b7d466609e91990231354eaf98d531a91320e6c98ea703563e1233cc0d3019a320a33bc9fb16e222645b945f98cf217e433b56b18c3e1aecb58573388a20fcc2f08426ae630b6c52c4a5585c20b6c52a572994a60b6c53d572585aa2ba2afcc13d2bf1382e6a58e1b0322382ab8cc0cf1b3d07260e481faa1bf10cc86f570f80a2111403c570d83223a72b84c0431ad15bf606780d519015a4607b8126acef4bac2845637808a5c32b06cf0703223822afcc141026a3ad270ac137028a3852af9c191032e384a6b9c1931ae53bb60c881971dd9579e02497188deb1bd40984d538326354a3c7c13f0f1e046280cd5d90ef914ae01b92de87df10e41f7852aa023011c0218d90a0174044805822104264062805d0112016085c8165011842a088c10f9010a037406c109902ea76f4edcbb95475828651d2aecc2232be5568e202802eaaf743fca9c92eb005a5572378c6bb06e61bc4a5b55679b2e3c3c0ce8eaaaacb3a5c78881911b014a7e94f81a3031a067c6ad529fa6ca062c0c48d64a1ab433c94f8189031e35c215ec2bd2605433e867929f2e61433e6bb8e8d03563c7239ec7450d9e1c6c38f860f0c761cfc39e85850e060e14ab24d2da19e43546a184711a5955961e983b2a1ab11cc23b90d4a19f433c69b847921d955266e3849920a9546629a849b092e37da698cc91093234c2a88c21b043e3fba003c439000d53e6bc990409c8b0f8483243f787ee00ba3a4cfe102e639121c5c23f0c4e5bf41c5447b8c422144413847b2d2219c22f7c7490bdd527636f87808e430ebc390549782ae03bca7c53f384864e4631b861a8fe708fc3f953358cc24cd24d2c62713494d36116827106090006238843901ae137441a883310261dec00094ce83a307440fb5327828205140a38e32a60b008c05f497f827e0c944bf44878066121a2bfc0e1294a12fcab2436d821650fa1b2d11926b60c6412683d70db619941b2836d058a0b34ba9814d01c615fc95c52c586121afca8c4881877a2202961c6c326090c76233846906394b0695a866f06554a7e0c597329d231f649a64d7b9af63c2c0c88e909ffb4fd489196fe9ce73ff483883251ce54a267da8e7302d63cf2935d55b01e549a6090928f031206446c44f6f9b3e3dbc1498f7e9ff705bc0b58e849a3f3fec68f82592085473e21f8540a383038c03c514b8c8659da66ad14b1a7e32940b98cd4a297452c7a8817d1c51452e0b881751d094266026804f06c508ae027822b00f12c465888f9ca00b346473581771f4d3d6602280f7258524a67968f4b0cde3d6248cc919174624a26c5cea10322362a73bce77064a41d270ec2bd2556186a6a0c4f30b3933de1b99469115e1da4a934cf386260eb470e4699837e1a62678c6c32d912c46b848e6495eb119c234802e8e830f4c3a049af843e5c3a4d4c24107960e3a4d3c3090715267e2339288933732c40c88c828fa708ec3e9446f8c8608fc17083c1296a251c9cb886f08dd2666330824d07a2082c9ad911b2ace023c1664997847e4e424c5c6292381262621d83fc93070f048e1912325a126063248643162125f637086df234525ee01880d5243d25de0229511086a4b024b8c0e1293925ae310885108de214a4b3c0d72a3d219e2cf841310cd15fe2bf813092c7294c05d8a8a92bf257c17082d515c1257e5db82d115e9254e126935b07a25ca4b064951821e141219fc311067d252e1109724928f08fc32182e12c6e557a0aec11d02b924fe120864705b6187c98f87f9113a5a3449dc6a90b95245e11295d49217022c057488187d249ac44048f785aa55ea468c405023600ba463c105011245d4033806d005e4ea422f83f6917b047c01481f68e9f34bc67c85b31a8111fe2a5874b0d9e1c0a130c031006a0b8412d41eb8bd249720c3c1870a9609840c28031229214048cd93f303d622f44a28947082611fc4a6874f258a25023a7c46b0abe134c69790d9089a03ac27e447f830e152c280914923364fcc13081eb128e251445e85050e1e1d543a789410abe0614209803108fd1d3e23084f30c5e123c989859c83d7152c28285012292466c9f981eb0e9e00c447b88c711a123de2a585050a0245248cd93f303d6)) (q (ReplayFast.packedGroup 6 0x24a66c18d4702ea24a286cd64b21b143760cc81951ae93f7ea0d8f889d0f3a1c7ef4535aa32437429a558b9cde05e47d5521581a203746e34ba99752360c0b98928a31b4634b154ebd9d7a3f8c0d58da8840b08142b885550c2a4852ac4c0d501ae4162ac2d7551f554f66ba283b49d8f187c3108a1e9c2f187c9ec85ca9907385c6414679a51e19e270bd7732b0a3b1a6a4d2931a9256340ca8e169a9356240cc819502f23522ac4d58902fa562ab25c49f1bf5583650295f189a6281aa38cf551d1205c46a15273a4e64dda764d47100f137167c38ec903223712adecdd903223b62ab1d6f71f553b4e9e681ed2de5374e6e981911da53f96b068fe4a9bf3b2c0c9904ca86f0afc9655433819a034c64853cb82ee3422973c31f005d4b7e044839902d13f4ebb18fd2a49740f40b98f0e8e93492c3a48e8902de38aa78fcf1f20c132567c483dd205d220e4418ca302de05ec64a528f81b25bf2925c74902d605e47aa47498e923c82667c17d199d431e0b88d1c9dfb3c1c765866f1df93c7e80985b320a9367e33790c69b0f4b7c9254d6b9b3e35ac0c5970c9ad7361c0c48d6a9b4f369c78f819d1d753d2e6fe8f4b033a3bf2934d77f1ea939f615991a49c4b389473e50f59a2a3e92745ce8b1e423af40cf8fba9a8f34246a3866f1a6d3a2e7458f4103263a8a745c18d25cd2ea67458e56897712ec5d44e8b9d1619bc7404d9b831637c26c1d0ed20ba19bc87a4d679b36360c0c581891acd3896712964b1c753c5ebcb8f171b1a0644751520785b64f2a712ce251cf9408630a855a9e2f062c0c48d749af735ec78b818b0312357a78bcd93033a3a9a6cfceb31b3e067478b500fa40e3cb2651cca32be139f67a48e7d02d63f32712c17902de3892713ce2724d25df49474db5a04236d48079046a837395c0b58f2ca2c345847c4512f9ea2062478050518326065c6b1503d82f205bc7104205a25e081281dceb70352368a7d8cfb11d66067c78b50278ee6506c4ee4e31a0763de40bd8cfc8d2350dcbbc9026840b0d1c2c18691040a556c2ab4205a7ee081268ad5631a2e05b479a4c9984560afc079473182f63452378ce312f4205ec0bc8c98840b08140aa91750aae1cc4ade4205840a0d1e2c191f4840b414439983470d22160c33597250b060814a5f8556840b160c87d85910d221d1c1dc91f10b065a0c335854b0b1a14dcb3b903d206e081496d92b12e3219bc378503d939e0ee45038a091372159c16a903c840b537c10250518b0650ca102cfa71f4a337c7cf82051d5536fe8288dbe991b32346aa57a19a0a05dc72a559587b63de27d4d5951f515c9687d82fead470e5c1db500f8536403ab37c2db05aa26e2b25c1731e2d585602296a29c4f49a474f426784f2099a651c8831c4e05b4651556382f605bc66751c18d720cccade4235846a470270bccc102ee385aa91cce502fa3f32685c3e11a151a468978690a88b3adc7da819f1e3540868108db485230a4414b8d90994332840bd8e7c8d23152c3485037a06e3e82853c17702f234ba718cf832e4a38c2142c33d05091a462c18690a0eb59bc2ad492384d209ec30d46918cd6248c27f863728be51142d784570bee1b5c0aa91970d221ae27d6c01d02d1346e7d48d1b02f6429a491c9230aad39167d680ac99db39147d049238a92153483a8ced011259dca9186d7187658542f1935f00f25bcc0548922aa4718dc04485490cd6558c20594871246548cb794e6d9f52429c0bc8e6cab2b3de43378fa099db41d4676958f8aaa4c5e3089316a36f183cb254ced8a9a41d467686d71876197431b935f012a5bcc246892299db164483a85490b1a153433591b724ba18dc2d68765045a4704a5f8edf23e233b47d051f1a3e256540bc817b193547c666f958f1c6941d62c191f09d0f3d4c0b58e869c1f383c83a579d889210aaadec155259147c62ab91f1286618ecb5987370e660254ade55ab84864c0a2e1c6db22650fd6ad5961507ea170abbcc3e107be41b2a64c471299132360bb817919195d7e04980c6ab470c441a151f1a7ee568c8f883b4ab47568c1cc97318db61ae2b92c17d19b5568e9fb83b49f0b3e141ed83e11f6d3e1682483dd1f094b6e96d82e12e494b6eb988a8483d34b6c0f495a29827190c60956f3ade600bab8cc2e105b6293273bce772001577e30895de94ab295457182d514f9220616d8880a52b4a545e34e4d9c9a38d2b8bc13f29295a0e30f86232d0557ce09e97169b67012402380431b65081623b82049eff3dfcaf95709832606446f356a380925c2283ad79d1c1a04e4719501987be0f8483a4ced99da4062102c51904093dfe06c8f7eabe73dfc06e80d519c955967bd8f85035a3a9aa67cda71d7606a47dc50099c1a38dc0d48d4c843b087410d822320114a7eab2929e9ecf067c78744d789b2135c5d84e99808a3d9a6c1cd8303223a62832c1991ab140de81b9064a6cb35acbbc8ee4a0f3127c83c52df81b257ca94fd365253e35dc0d48e8ca497420caf94f3f8312064c0ca8f3e9c1f04f4707439387261ae27aec219043e3d72841c0dd2e31004601b87710efa11e4a67801125bd3fb610d82231fd940de1f0903687eb0fd42124ff587ae0d8a7b3c0470086357210ecff5043a420a766c21b04463d9a730d7a11d9939367c583251ebd391e7268e61043a) (ReplayFast.packedGroup 6 0x1734b7155fb8ea25c8a96ed2dd2b954ffe9ff867501321164b4c539784820f2c9cb45e79a4e430c0be8e78883f107c2f395faaf4f0b6c31090caa40f09041de9206af4b1aec37557a3a12a162c847816f1f395e8661e91bb26c55e5e361962e93530f2c4d45431acf650c42e5534b8daa463c9a548e983ea23a2bbfc1731cd55df630f91c513465de6453920b15dd24fe1de893eaee72154ac1576f83f24dfabb1c6352ec55dae4a88328a2470f2c891576388165572baad0a31dc2144c85557498cc24bce31092f2ae8b134c87945b7882616dab92c5cd06555c8e9ec871eae1b07e4b7856b18b9e5ac2381c6d50e0534ce64b8fc290733f347a4816d1a65177622085dd1072138ab5ac65b05e6555aa36c3c128da47f24d4c9a92ce95ab668e96ad2151562eb5a80e928524ea2891d62f1353448c4d4557dab1642a218fc61903b1093e127831f03b143968fa90e48d2f0c64350455d8c22185434b431d8aba0c7435c4d9f9b3e413275cc6110c2a1184abe4ea19d723a847db56fdad9a3c440d68e8cadf33aa475383db1d595bde22f95f91c7950ce10a821f2025032ea1980cb1b51098e2258263045538fe7ca8e3f064a3d92b75c22f06c541a610f822120d13ec611781f69d3b3a747d84e939d2637ac774819d1e793a4e7498d89033e35ba2f5c5ed0bd601e2837c07f010a3242114c2290999411630886150d35068e0cb81a31e353ae67508eb888a311441155029a0de40a47d983e1208937fe6ff90ba9adb35b4b7556f3879a0f1c5b756db85520f62b65c5bf004e5332750d6cb1e7e3a840cd8e96adaf1be435c56d18c26185c34d56cd8342069c75655959e4236a40d18fba9e773e74aca8f8a895312a48204e9d9d3a06340c48ee49d3b3cec0c98e9c9a17342c67e56cb831a062477556b7831606246b1490b81d2248c4854f05a18a064c782530fa61e00ba6f6cded1dd606447db561f81125dbaa6bc1051f5940eea6b903b2c3d3c3e66f81751e1d5ab60bd8faa9e3b04ec0a38ea89da3050c09b8ed09d733c740cf8eb8ad135a242ad56a7a2760232b48c11b15e95a1631c9604ad07023cb6b91f0acef199c9f9566d8de61ae2b30c0eb2751592e2e789faac57082c1b148778b9a21da86bc43721ad214e041808110a535b60c981971ad937fe6ff81971fa91d3e018874f030957b609c8eb4ab235a9ca2753458d764d12163c613058d4f6e36193db0dd937e6847817b1f39265e75b8fc30a2a3f5237fc1911bf117ce313899687174484905838a89ef17cc37f44f189ee13c403c4edb9db606446ed4245848a00baac6c3492d89548e0829650a137104c84d50739cea41cc1928ffeaa3f36940d48eb8a3d718c48f555198c22185434e4c8d991a368a942c3c5250a58c27f3c2210432084c7f354458d860f04184968522113a4e0d181a91d3d35f67498d7d03223c329e5d3cb2889535ea6b8193032237aaa6bcee9032e35ba9e5d3cb0326062479e53cb9d3e06347744efb9df6064c85b4ce9a7963e0c06a8ce8a79703640698d0485f705a494f42f785ea0bdc03c42f985f20bec03c53b1877a5a329bed37d07820f2c573537d96ee0f1456c531f804a598215ac2b507b14a9e95382aa87270e4c1da42b7856e4692154c2a9056a186a8b2d1650765437686e931f033e068c6ba531f9b1a06a475150dd9be23bbc0ce8f40a19f356c1498ea4a0cb4f2c72b4e9b9ad236746c2ceb1033a3c526b4cd691b0a064474d4d69831606246b44d8ba1aa433c6c5819520c93a0669b817d1d013af686e8ebca6234f5c8c650dda1ba5b32405c80b0f0e1e4e3c99082a5c705e46a9400781ae001a96fc6432d95499e76f9590a497035cb6d4e5d827a397286ac15f21a923de31188f688df188423751c9811e5b5a888c10725c500360bb800c8ebf0f443af421184224df2249c135092543be08692dea10704d4b484fed843e3fb270ac0d92105117e09e8e148807117c20150eb8da6499a2f8c5f103e1434e31095eca197191c98f439d873a4c42853c0452ed51abe1e686ae8b6f192c2db501581a6535a7f0c3e12029252e06e894a9b7738147f0818b1ea9357e6dd97491abe064c6c9509fadf232da800cff30432400281ed6d11fb9367e6cf90b887935c8cb3683c907862df26b9d4cf1dda35ca815c3bf2d6d3fee1ec929e992b5ab464a904c9f2f32ac0be8e0c9f0b32040be8d4c9eef338412c8f609ebb155c7add14924493b2606b951e9d0b43bc9d8905e9a7f39e40b98f4088f311e48758d3f08e6434a723cf5d1eb6086c7bb4c97a14e325a10ece4702f2087273dcf85205641cc1ef8f969c831b7c8884d2ba38a472433945e38bc6468a23cc4791a5611c469a447988ee11e48654e3b827a045252bc2db05c2295a714c0f31d910bc67ee8fcf08ee33aa177c2f105de01e270dce1b1c6a40f47344e1ba4963e940b58f349947328c70d8f1d02e6390270dcffb02f238a2651cf511d0a05ac7ee4731a13e1cc47d04c9fa9fa47c257acaf50ab5325e64f817b1cf5220e6518883192e33240be8e1a992f05d40b98c9699433284a918e3a994332840bb81791a6507c60f893cca6474c8c33a4ccf82e6333a883c02503aa441aa0dd41b225f44bc0c781951d3d506e78d8eb703423f7263fc17b18fd47ce8f98fe11a8605b47aa50e5a752155a7d6cfad21c9))) (q (q (ReplayFast.packedGroup 6 0x926a048105260e3eb2122c24904890a461488f688e2f1aec38b55af8c4e5eb2750d6ab1425326675095af19314016bde9004a2f318c48bc5729ad6a54ec955922a92bf257cb9497b48c5318843148a82af8f2dc42698b76ac3306fcb0c57c5a45a51a2b9fc37305c25cfabe1d11915cd5f061da8285076d591636685b6a61b5694b22437f843e4c341bf55d58ad25752bdfcc2d0ace3072bdec5690ad62efabddd27105830b0470e5107a3fa51a42b58a28a00b2f4c2b38bc896232c448839004ad4b5a945de57b98c3e5a1abdbc6270c4a2a5a9f2d36327ca1d0abd4c1bf078e4e241f457738e4e1cb43658a2eaedb187c3128a1a986b30d42098c2aaa07196ca815107835a441a357c6af0d461aa4b274ecf832e3b3aba2d55b2e895d8e2b48a092d72288abafc6270c4a26ea728d2771ca1175636283770baa1bb2ba7c0d724615d16a7480b10166362c011806d02615cce1e78ae8850b18c412182f3050a13d2585c72b26824d64585571f86220da257fc64f0c922bfa326c6c50b9e5dcc32652dda5ba5c663629658a8771b84a1d56fda7ae34e478b56f782c258f2b7ac6cf266611fcb6bc15325ca5b5a964d42125915b760c39234a3bf477c4d952a7a34a038c95356cf872e204a6d7c1a91b5d59663209658ad9b28745248a3314525d1451d56ab9412159450356a986b659cc1ec52a18ad64a82b1bcf171cfa3a2a52bca572f5229fa79fcc0709a6307264ccea119325bf479f8e9684f309e4154562f9722134c5c3560b8d865b3aafcc661272157b625195db972a134c5c54b0b8d962c2aaeac56b181556be0cd96fcab2b40ac1e689f2aa6715ac2b48a229ceb39d469152c58c86193c51349dd939a273c4e589d5258a2772a91c32b14313e5e1dd8f96a1a3110486853978ca24e5a0f4c06903d132660c796cc8197026406543ff88720ffa156c2ad1931429e28990a683d307a48df4977827625daa19c13d2ed95076068974ea70710d4b1b448d8c6a123264fcc9f1c351fce31387f2800305f4000497f843625fa7fec3cd1ff94dd623884e2a6d308dc9c1423384664e0a993c0672e3d46f699d83b48e474324391519182122492860c2732839342e6858cdea05b00c466c50018622464486083629fe7349c801825920993fb67f990011fda40b2345c55f2db919fe33f868aa1831b7caea8342a08f050c0a38f8089e313c47874cff99fe411a67cc6170c26548a3efc16d19f10bae10f82eb0fbe0dea85dcd67087610c46b48fc09afb050c6be507187b20d74b39501ba866406a7ccc67b0d0e022a7cbd595032e06346c64f9380de520c7b34f85a36e4c5c8de4eb58c3609fcbaf4d7d8272051c75a4d619afa35846ca819d1d5135860c581891ac13d9e1b1944d0419374e6e98f98993b430485d86e920e1323663d8c9d032e06a47cb903a98f7323463d8f849c4338847c98f671d554bfe7138d6708e235aa133c68304cd3bb6b7a8f8a9bdf37bc7768fb8a1bf3a540c88d7e9f27064c0c68e949c433e7476b81891e6534e606396ab018933466688f4d1a6734e47ea469d8c561a72667c02503ed326e6678c9b02ea388264bcd33192e38e40be8ce29e3b110421f90de9da33c7476895ed1f253fc610f82191fe100a601280292d5202b296dc46526d149d6082892499a349d4668817b1e3149d60b7817519cd1bbe36193750ddd207e40f973324bd39d673a81771f6d419e833820ca10b0e5c1d94e63a57e5432688d0851cc605f468850d9a1b242a287ac24725fd436668e817d1cdd433679c8e6f02e642a2812c215027247e27f5ce571f1205e482e4f3582e635da788c65105413c3e30992749d07394c81283251fd534e60b68d3883ab0754b054e678b8254ca63dc17b02f231ea67fccff02f63dea706c147027e399a22fc45f1c1939a696d87429a2f345c7348f349a2b43d468a8f0e9c6f3c440b98e3682d73a0c0b58f4ca19318ec31c955a9beb37d486c4e339c663df2716c033006a38b26fac497093637d2706d5f92dee04ec7064f879f0e4334874843d2191434633784e284c7098c2e097649f0f10fc8684e5d9f021ba47c34e3d9cba4c9c71e4e49806600d47244f1d828a3c72883d1071d5538f671e8f929b7b126c24b8dbc9c7b04fc0a18e3ca1a310e422090d0a19b10ec22190ccab0301140218d6282e3384474a81711969441e70881771969419e0e791069cb3419c7c581791cb1141e283852ca81b10fc8cf453f887e14fa9d9d7192bb539a60b88e68a30305449644eb39f7e1454759510586e61b0c94250998d860dcc18483c1281a4eca7cac06900ce0e1c84c4f83878a489c882962e9e1b2f242098bda9e1705ac6aa4e5fa6b62c72719cfaf07b63e3a66ec0b12d5602ca245c0252ec5118e975848b08c64604038915499973374719817b02de332a719cf2b02da341266ecf0b1f0605d466d4ccdab0233740bd816f1999337666e8f0c9c3f38cc72f817902de387a72fd5af1cbd38ce7868f9502e638ca72dce5b02f23e3266ec17519b95ed64af8a90af67220c1cb8c9c8ec70f143b157b1805a10a2bd7c6cd0d8e30da3afc6df0ebd123e279862f091d5eb63128a7aa44f0f14913486990d24d8c9a98a92af57193c209975d0526129aaf5c6612bd5026e04d8758af530b54572425f8c460b5411d825ead33188c170973b2b06) (ReplayFast.packedGroup 6 0x4f5c40f450d8a2e143477f450fa1c2143c77b4741877a49cc9d8473f894a20bcb6145f188de17c235ac62305c21f444288bfe8d431884ad846758c825ac2162c2e105b6294c33a8a9711de43ec36d91dd058a29b412694e10ed61c64a1083b8858b0b8433a8a97058a4fdc53042c5877e0b8433a8a9705b6294c87d856307ae477436d8665059e1a844d382390c0a182c9ea82c9058a50e4a5d8a8f016a07e42748a8b082659a4b7846a185c219d454b87fd11424ebc3a38a948ceb0b844dd82e10d4229b433a84e92e56190c530830902c2593ca3686c90ac615ac547842315151a8633a937109d119d633a82e114da0b848a48a8b239a229c4dd83c1115e1da445687af2242159432182db14a606fc0b083e72c4251b40d9836f0c160c1c09095b325822a3a33ac2e113760b841e39149151647344578769115a1ebc455885b0aca06fc17082db14a60f449ad89990632057c54781b32cf60f9c0908a9306de1a822f8c6430c4608fc4a382e110da504c1f2867507d2086c2208143202917bea22853706121ad43f486bd06e65daa2f4c5cd0b9e5b8a274ca1705ab17bc5fc84e917ee0b543a88bf50d862ecc3a98bf327da0f1c0df8a8d28d222bc3b4911509822cf216ac4e917ee17c459e871d151a285c2f78bf922922fa4327871f12422ecc1d68bf305aa17a45c082e1047e4e64acd45f18be245245f485ef17f249ec5fa8a1717661abe1b9856b2e6917c62748bf706465c8a16acbf315e213a45fb871d151a0b542f78bf917660bfc8208763075a0f622f7c4e9236a2fda274c5ef09d24fdc5fc45ef8bde2fcc23f8b81167a4ebc44a914317664f7450b45ef8bde13a436d8bf88bdf13a493f8bf888ff13a45fc847f28822fca23fcbb309d22fe423f874117e911fe2f78b3d275e226c425847f06e6572c5f889992b8e2bc22f7c4e917f217bcba38be88bdf191450b83130c3e11fc2748bf90b96227445088510ed2567457886652c2e0f541d5873f151a2fd4170943d2b0617342f7447f89d22fe435d86bf17ea2cf41c2847e89d313a450b44ed8d761b0c9ca44e989d22e0418c8bb3078e4dbc5fa86bb2f524e2449a8b3d0cae2a34bca862713324a345f844e989d22fcc30f86430d5d13a60b083890e1e2ecc276963d0cb6158c2b5930d17d218acb0184e92a86507c23295b52a365354b6845efa74a2fc22f4c3c12f062e02276caf109da285c5c095a7176513b65fb8b8109da2fd45d98af105b65e545f985e90b9a177c5f886c50bde0dcc59e8311142e0584891973117f117be35d83bd0dda221c447912124161da4add936307ce05bc50b45e9877a497459e83730fee076c9e644ed97662bc41de824112c21b542f487a505b65e545f986310be2517c9e6925d0bde076c59e8bf927261fdc9d386510d920dbc3eb8bf12d8a3054940854f25d613b43c147a58bd20ef43d2836f070a4fe459e45e98b9a17a45f993d110e24484905893b27611e9612096c50f4a2fe44d289a3151a187c92e8bf3139a5d0c59e49cd8ca21fe43fe87d9115e479414f928317e11e964b085ef040a2fca3a0c74b23ba2bc43d28571236a2fcc3a08bf7040a2e04b20933b1679272e36f95e09367155ca6b85048ee750b44e689df0ae2272c4d986db13b650643b989cf13b2172c44e885b13aa159cb3d89d70cba4bcc8fa89d09367273c4ec89cb139a277c10293f113aa26cc3a5923b13a6159c2b891bd2155273e4e6974b13bd27364e79419139627549f88773241a2774453920b204e1c443128af313a1272eb9589cf139a272c18494190ee6111c2b692bf280e155c4e889df02be18941e092e89c831a0c30d4ca38ad215ac54c4ca1a52e0bc62c1967905e1325e35e83730ddd0d1eb058a370d8e2922178c3470e8e16442c1858d124215342a585430a6e47d42ab85552d1645249a88459192e5acc1d6955b26620e5c3608ca119462834502960d1d423bec1784ca39ed239045188a170ad6134c6514f69a58a289c51489bd13ca54cc1e3973e9c8347342b288a91096328c72084d30e8644244f54e4193c6442450e4ca3878e42da650ca37148a288451684d30ace3bec7e74c979f5a4d7c6518c97146e29245228a21145a134c2b388590dbe28fa64bc6c12b2a4b148e188ab1152229c42d884b22423da46508e41146627e4884886d192d328651489f7221221b46504f698e8627f4884886d13d613044e14e41ab2a1b0436f96cd221259ec4fd89e910da13044e04ca3941a284c504960d140e1b7c95a8a0a9943279426089bc992f279c26089be97ff504c348c1db2ddd0d1e3a385910b061634490854d0a96150c1a38bff0aae15548a4935108b211a43488bd3177a2f845f28bc9200a5e2436f84d310b22f6a348c2490a125514a77855508d21854b4585570a6e328c34897bf192e1304b598fad26be1b046509109110e44849ee95ec994357dc5ad4c97ae8a325c6a4849723c2306455082e10de12ffe1a387470b22160c490854b0a86155c2aa968b229209243088bff200a39049494bff8b0609242849149068e1644490854b0a8614dc65183c72baa15a45ff856b28d21b0c9f688a91532212c2609109168d1a46650958b277243bcaad93a90d721304b59948320e21a42124c5550c2209242ab4ca389fe4a4c65190c90e463906877955b27521ae413e806f1c81)) (q (ReplayFast.packedGroup 6 0x11ac23b81c8814f1edc1ba8842801b021c817800d1a121e4441d950120c21e343df80a31d96052c07380a708aa0532053c0a701463b2c817800d1a121e4441d878d0066416421f853b0a1650fc9dc80df243e544c80d40a7a05e003468480a31d9641743c8883b0ffe016c29d850b2e0e3cb40b980a720b24ee490a40a7a0ba162482f856108d653a40d28dc6801b1e4441d95010f1a1efc053906108aa028c765800d1f12052c077814da47208ac11890131fde0c94a5040a78f2220ec3c6877f0a6e41740518ecb20b2167421f8477029614ec4b3850b2f31028e04380a720b2028c90a9589040d028e053814d20ba0aec82d859506ae416409d8f2d02425e7c0518477040d028e21f853b10821dec9188495273658fc684807b02ea028a1abd0591e5a142c28a9055090234240ba807f06ae0ffc82744818a2a415409094772f3d0d5ea4d819d1b8d0aee0a68f2d0b0a068482f414d814e41641ab8dc720ba053472b813501ee0aea0a6d14920ba0d5c6e3814d209e029c82c84ff20b616549898d0908ee507482a856d25d50d5e053905901c24ee49128d09092a0b2cac48e57026a03dc1ab90550866417423b817d09ba1e2c08a4357a44a12fc7ae42bb84fe34244ea915684ff05f42408814829b0fe40a6905f0b0a14020a6c5631eba06ac6e340a78b1203bc2c7905f20b64174053904f087605320e4d50d1a11029e2c4905f0b1e416c82e81c907e65d6472b81a1014e3cb422190610b4a12bc04a81ab0b7e371a0e4c58920be163c82d905d01de415421a814d814e0b2c72b40a78a2603dca5681ab02fa081c6e34087801a3e22040c4ad25d500360dd808729fe00349dc8d0902f64172006c1bb010e403ca7f827f1d96065482f950920b205340478a17008a537c4ec8c6318c20724006905d24920aec0e283571a121ed43dc84770ef6208405380a309ba138c3118083010257043228864801b021c76581bb201e53fc0ca905f011e285c0e482bb20ba147c72b80f71a120dbca849059029a064c6318c6107ca0034403451fa98a41021abc2170696404a006c477001a38ec419878d09ba138c3bf86452496028c31188528577021c0dd93b929fd07260dd808729fe081c0438ecb032a417c0dd94ff201e09fc0e492af29be0e5c8e48e5701ee4174817950920b205340478a17008a276423b969f20360dc4a1b94cb29e109fe0188207a77234220e4c0871d96065482f81bb29fe403c0478a1713b207143d9881b205e542482c814d008a51d47f787b70096537c92495d9041e406c83081cf057e50dc1068e67092a0d742d8905526be105c1f6802e829b10fc219843920b641548278131897e147c9754087810e417c0cc818f0336371c796904d0212023c0b483972081021e1ab905b010e142c294905527ae395c019814d086a01244ec8131233d053606d80d3019a4164684946f1b8d04c604389db0692406c0969454810f276c026813100da021c82c814d09665424060802515e905361ab905b010e416413f94e713b604c40e4814d1cae037c6e380cd032e41341ad901b040d09fe21d8435209e41541f993aa840f40bc01989d90403487c924878d286648d20e4c1bb1fd5021ea738e570066276c098814d06ae416c4ec81bb01b610fc0438027005a080406f8dc70316065c796904d06b6406c0e49767255e3fac9244201a0b610fc06d814d205e539c72b803300da27640dd94a7017e03043338495097e4154024820106b60aec64a827f040e088ca8885a720c1081e06d8e57006655dc924846b29d24192100d055009243fc146905b087e01cc03a901320361dbc8ad87c90cd608040948f1f1fde17dc2d485a727e64cecaae408793b604c4036804d010e41340c681971e5a371c047946325b2081c017408786ae416c21f80db13b604c40a6902f29ce395c019806d00e601344ec81bb06b6404c80d80470ede1dc490f87c90f6e1df43c680871b8e062c79681c92ece4abc7f589d68393036c72b80330ee21df468490650f364172043ce5713b207240128087011e34248328f2d291e52ccae682551fde0c8c0fb41c9817e00bc14681c893b70424796818d209a042e1af810a86af27640dd89db13ba0d5c826902f298652c42908f2d0056008c07a810306b6062c72b8fdf2026406c6e38047142e294c9cd80c129de3424072905520b210cc80a847720b9294e25984bf20b241542199716942f032406d80c1096641621abc9db209a053c82f818f1e5a4b841ab86b893bb276c1a6904c93b706340cd8f2d2986417a4ecc143026e40bc1a48eca93af275c9dc8dc693af06ec05a818b0332065ca7f8f2d20be41341a694c3205e411c0e249d582963b2c6e389d520b216240d5905e93ab01cc0a58ecb02b2416c0a881570266039c6e389d520aa5e7ca86846b2839275682d8e57087e4854019902f1d96037c1b58fef13ae275423593a92f3d275e24983232082457c13e8cce93ab10fc817878d0f22208490f883b09c6406c11191cf0cd64184371826286d703dc1b5832529e5274e11b916293a327446e8907f093241ea4e8c9d11b9a125c6e749d1893641e24e7cef51ae11bfe37f8ef8939b389c1cb9578934b194c995493b809a3c5a40fc6d50eaa2dd23fbc54b0b391e9607490c08f070f0cb5e476b8a8e08123b1d77506f20f9a28bc5432b1a) (q (ReplayFast.packedGroup 6 0x2194469886b117e071c1e39211114e482c9d788b906ae4a7c0b4930111620c141708d5e86af22fc43288d310d60c0c47283c72422229c90593af1172019403381c70e1e007c00e804b009a0d5c0b48f1706224dbc3ab4357917e21944698947072e23041ab91191165251e45f886511a621ac18188e5078e4844453920b275e22e40328067038e012c02680692b0e22c418282e11af5230643283030e1e49ec3ab486b860623942b4856b119244c4462486580a2012c4329287118a01340808d8b21aa007c00e816906062394432804f00960134399926f119e1dcc3648b190bde0e5c76f48658202158c18188e5003e0074025886502d2154caa1856d118a232439988cf10d6483445f486b88260c0c472864f115620bc43588d924c21d54460845b0942133c3fb486b9152212c455882f08260c0c47286cb0c9e1aec31592ef240a23043b9845b265521964328733119d219642988650ada2322432c04b0826550c462485380a2012c0268e9a8e67014402786658caa4dfa181c57100ca019c0e3830311a61d34025804d1d790c0e42988d90d7630ec46786c50b9e01a4335806b0bee190430f8065009e012c02688bf0cca1dcc18182db06ae2e0ca0b904b0e6622e41b7971e8ccb214c46c86bb1876233c2e788bf278a22c4320804f00961994b3982cf2d61214e033804f003e0074025804d0e9648ec43288bb117e214c458835711661994b39956d02d258da1abc66b00ca01a414682db06ad219691d88c50e961b3c02591df0176000a429c06700ca071c429870f071209541db801d003e012c026926702d2388439c956290a723942f9863f0c92272c46748438c4e20c64d187728a2f15ec28b48158e9a1ff6bb085988f7f043497381688f7337d487147b38d865094a34479f9b86126482b468581761a123cdc2ff271600323ccc2d113851e5eb378772862f0c5c35c478b9cd212ba3bfd5dd2c211d0631096c9282a56c239fc5532a751bd632896fe8d0b2b5c41884a58c8a116c26984a48a2f145c94c46678ad6193c05d873e8bdf12542f745f184860bcc27a939b245117be063953e85e31a148db42d986022da417882d90e350c061808b368b6b134cb4392092e420884208916c86030c042f78571261a16d22f7c301165a27b40b083bf16d647a488f45b586022cb44f681610e1e0ed417882d90ae217bc2f892f90ffa2d7c45093e5280e16d45ab842d169a159c84d45ef86022cb417895bb23ba2b222dac4652a861964a6a91ac87231fe4455938685e327b42f78b6b23d20e443cf8801112a16d45b4914905e21d4c5a685050a022cdc3a18447021e4f5c97581bf2d720f1c45683e907ce1ebc17082e314ce5acc59689b302c2162c2c3817f036a35f48c4947f291917be2f788950b6a47422f7c9ed0bde17c68da969316d2157c5a145ef87222dac8819693166e17bc5a1439193da47a41c845efa2922d344f681bf2d722dac2b8874d0e86111c26995cf16ad16d64f685b525e24d4c5a145b58abe4bc45a145318c86188c170823f296a251c43793fe8723440c8a18531165a05841c84531a6821cb4564899916bd14be29785310a01169e0a180d9135d15ceb798bbd077e2e2a2a7d7932e124d9228fcee9196e05f470944bd9f76366c7a044af85fe0032256c23b0d691226b13965087ff153c37a43fb8d8617ba1bac95324090aee32183c10be250420bbd3b70229032e00593a310d5000e02680031baa019c03281c729ca204a010c17d1c09000e0268d7500ce01941ff80210006355c84187950f12002c0658c9102ee071c6d440cb8042000c6ab804d1aea0ffc02790831b6e1e643e0806700ca0074034806b003209549b98db122be378a001c0cb07fe013c0268db7042a35d409c80511bee019400e80df015a0dd423582bb0f32205c0938003002a1dbc1fd93131be636a4244974c85774c9c03280cb00ce01ac034801904aa00840278db70f824dcc6d8833d1bc5032e0288df700ce01946488375038e032a080c06700ca071a065c03100420ffc027804d1b6e08546ba813900a237dc06f8da901960aec3ae8b970026005407f810110361dd41f083dd08323634b5f8de31be216d41cb81bf0e8222ea1bac431086a37cc27f8e0080430084034832306ea36c40fb84ad04fa378a256c069064600841ba8db103ee0ffc027804d1b6e08546ba813900a237dc06f8c91006212b46ab90830f2e378c138800d01aa25ecaf384311c1216a46f9437586460dd2256c323264d0ffe0268d7500a237dc28c8e070a2a38040278db7042a04e406f83ff1bfa10cc2c28e051b525d342408d5709fe53246f9448181ee05e4b4f43ff809a35d40288df70a32381c28a85811c010dd6033801f28c10d5e181800c857708548fc4231887e051c3b741c98b7a12f49de40a38896399c2e097b0810f0514b3f400d801a021c82d81410392395a043c00d010e27647c440878b0a155c00680a31d964f5c72b814120b6150c0518ecb2e0e021a006c087001a416c2a1800d20b616140518ecb040f5c1c2ab41c981464f5c765400d81463b2c00693d71cad053622a822a801b028c765834920ba14dc0518ecb001a541c79680872e0e07242c48573029a416491292148393165407780a329023b2a0a6c0a31d965c1c285814b021241742c4841d0ae6416491295492462) (ReplayFast.packedGroup 6 0xc43a404180060c82017c00323ad007e0019182803b000c017401980f2000e124804f0082019c0328051003e0074025804d00d201ac080830305aa000c23c87510b0600640b4929f1c4e0f6487f85f7072a382c08f84c122aa345438c833d0b590e560208051009a05cc0bc92ce8033000c0808067003e00641ca9777023d0066033806500d201acb59801888f34a5c001c1010492007c00e804b009a000c2c1847902d23c5a23cc04108f2521c035806700ca01a400c863d0492000c2c08583020211fcabe84ff2dc911fe12480030b060404025804d2d9e09240018583020222da23cc2490006160c0808041003e0074025804d1e2e204c8ac96ac872b010400f801d110611e40b4400380060c0c027875700ce007c2828745023d000e16a810100a2007c00e804b009a3c5c89a8003102605a40c883971dc10b56080804b009a0b54713801f003a05a4080873305ab007c00e82d508fe05a216ac3950082131c4c9855f22760b52263c39502020c0c027804b009a3c5c299875688ff0e5412480410ada264c2af92f108fd11e6020804b009a220c8f8839719190e56080804100ce019400f801d072a11e426396b319e6455408f8882898f0e5423c84c7297a0404026804b253e0eec18194230492158c0278041132a26344c7892f0c861b0cb2b9147114e23d489084c127ea2452263c3030202013c020806700ca007c00e80ad1106047ca118cf3098226544c68961129224bc23788f488f30404124804f0082019400f801d009601340b4856d0ade25e44c68479015a2584269854f072e1cc223cc249008215bc2b68979003e00740b4810100ce014402580690c7252f4983898f12920e1c48a81bf2ef50e56124804f00ca01ac2c3856f24b613f2181c57104934524124804f00ca01ac8fa84fd0202165a124d1f50202452400f801d009a012c6c581690f3e01ac027806509fa0e5400e80ad098e13fc12484e506065c9c23c44c780820074026804b00ca02b46a4439580820134025854b12de0e546c5801f003a05a4027896900ca02b40338d492592092427291490d8225cc16a820512ba187c35d856712ea1914a15439580a2012c2c8858f098e14d44ae43038096014426380411362261c2af87b8809f04041818555060621e41ca846109ca013a43cc05100964a1a181c303072b007c1ca801d02d21cce025804d08bb273481d43038096550c2b692f1009f0104181855f003e0e5400e816912ba1ccc22e83030082157c23f86cb003a0194056839502be0144027804b12ca104c937890701762c640bd8c8888bb0e54ba5804100ce0194028801f003a012c034806b10f2117431784f3130e05a495f8461132a58145d080191222471c05d86551342104c6ce81bf12b521e602083032e9625d42af8395009e007c00e804b02d2550c4c3926f122202ec43c839712b606fc6cb48798096013481d4853832a36621cac7332e960c0c020804b009a389c2af8853072a44ec4ba4853a27625921cac3030082012c026885310f20e5418c83a90776389c2af804f24de019c032801f003a1b2489d80ad1286241cbd9811f12660eac477439590f2214c025804d072a4a7a43cc8530632010403283a721ea3452429c8532e960c0c387804b009a4a7c1ec88c1076d214eba5804100ce0194025804d00d201ac94f83d91a2a230400c45779d1e06446bc430392422554020801f003a012c0268879127a0404469816910a64a7cb0c83b711820f6439985750aee0c0a469c10110f2007c00e804b009a05a46c5487980ce01940e3892112aa0104027804b11b2057c0df9543130a237c43c856d0ae2264c4d886cb1632234a46fc9210ad6159c4d89407132521e64908955008206fc032801d009621e46d284f3017602b44b9890d19d6230404f88fa91b3012c0268d8b253e158c1dd8f171242255402081bf009e012c3aa874d135626c496188af0ed24454493958711f6489c469d26f1219233e321932286070c0c4c9450f8c7214c2286c50d0a1d23266c8819d1e1123163618ba69183090c179865b25450c0e1818984917f161cbc048bb8d7622e616d8e16916f012c49d48b39d2222aa458c5cf17191e7e36d83d30f3d21ae85c84992165219624c81911dc51eeea5087bb02511e7e18c92448e3f539419f4357a96a21bcb9d43038826267217dc79f20a501060338065038e010417d830311be1d4438f42fb917e0bec1dd80650096013403488d906ae22ec1e883d30ee6239432886c3238622ac3ec886511620bf4168934f190615bc462486580820c0c90088de86af0e24020830311be007c00e81692d11010617d801f003a456418188df00960134429804111b2219443583b306ae0c0c46f863b05f601441ec824321fe233cada88c5082614cc464486b85f60c0c46f83af07a222c445f806500960134034877305fa0b446bd4865808223643a2c04f009a1b541c2971e86af1d1478b4041809a012c6c582fb0082239439c8f1680830c0c46f8357075a22ec026804b1b16158c45f82fb077601049ac8f171156229c45787d110a244843b484c111620aec3a988d286af1b8c45f806700ca012c026806900d622dc1c383731ac10bee0808357003e0074025804d05f50d5e1ab927b11b10d5e18188df273a1b8c7ca430380ce019400f801d00960134034830311ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c41ea8a3113f212b45048625078217cc4df9603145e1b248f388750d76279c0f58a32895b0f5451886492c0628ba1eac50f13ce27e41ea87730cc628d433584ad14460c241e5824127265a3436086c92c161fe451794bd0cbe2824bd384e88cc70f543b989f90c3e268a1eac50f13ce27e41ea8a330cc657ec51a466394120f04184861f0d7e198c96f92e92206057c2ac976287ab0f544fc875f0e42279c50486bd07820dcca87472187aa143e2878a0887ab1b8c1ea8a088a6b58741b143d587aa14d44df4653878208fcb1944ad92aa28c42568495051a24fca998a0905b6003434282ff0e4213a2256c6530ea2282451983c528d222ac9cf8851095a2b5c4a1493f927e28d450480bb13f2481c3eb91212972279c2878955a36a28da49fc0bb13f2282433187d5240d00ee8e3803a8f571d2c0068737a6ba4efcab680f10b39198e30f886f112a4ebc4f38737137e497457985cd09d256c433147378c3e21bc3e682e1047e09740ed912b09d25b1c331d1491445193651b866313f2193439ad5a9146d198e51a8663241621c444d884b0d76187c12395d107a65d1c4f38a2306e61914ae58a2f0f56571c3b946638c3e52da326c7732a5a255224ec6db0ee609041de870d0cd6095417f8517093a1934517893f0e8e28d2326c62305b65774ac1449d8c460b6c32386630cba1cdc39a8a23145e317c82485cf0c9a1274aac4955a7ee279a29aca330c86582c29a8a350ebe0d5ca0889f910e65e0c42596c913cd14d61708623221e22744289583145e579461743d5946614d451a83d5146e30bc3afc5cd0b9e4e9451743d58d760f5498089e7275e0dcc44d884b2b9628bc3af93c29293234c3a88517137d251e50486570a1f143c51a89f907820c44276936f1465143e4fc8a09098226fc237850f09d1250e4df893d09d121de5248a4b145a28dc52288b7293a28fa3fed72b0a861ff240ac52f28ba14123fec56d0ffa508a38dd6c925ae442a387c6310a9a15242c682f90d351b9617982432c8d005e00b94928dbb07ec3e497708af73484665945d28b635ea2bcd5972ad915d69ad85168a8b039c8b34423a1e23c1c28990f684975de4125433386662b3a1fad1bb25850cce2a28ad906665d2c56f43338846151456c892115ba0fd41998ad50ad24b0c453920b0ee6108c35d92f7149e4ab45798ad08a8b0fd4211833315aa1b1c3b9854515be15a496193ed114e293c90584c115de2b722a2d3f707eb108c567854515be46d456e8571157a0ccc56a86c72292155c2aa91f515a6184430c8ad12216226c42596c92212173429b881515b222dc4fd83f5081216aa2a2c54525e22b422a2cacf08462af41b986bd06662b54363914915a65b642b28c3d27b622a445387e91096482c88485370a8a442c56e45458b9a108c55e8acf06e61af4282810f2d750cce1998adf0af61b642994333866615144908adc86670ccc2ba854515ba1b7445585788dbb108c56c89fb0b9e214421186c3159e5cec52784c1157a1d0449e8ad086671b742ba842315b21b0c2a28add0af222ac45488510fd2212c952810f0d720c1c95f939f15a20ccc56786212b622af488483730dca0ca22bcc57508461b0cb214575a2922b4a2a2cacf084615e456c8545185e173c28585cd2b921c3c37187250eae190c35d8543257e2b4426994ab149e15b42ab925d0ff915162bc8ad908461aec56f8acf0a8a15d42a1852d081a4b744fd93c30db253d490b4579a57e2b44a038adf22925b6431284230d861aec1e492ec8a8b108c1b993f71579145e33582e1095d108e56d851707920f642a2851715be108c1ec83c915ba15e4930875515a2430c2af87728af32b4c2b591f7114e482c38d4423959e145c1ec8adf0792108c56a85690ade15e456e920d218a229c905851715be1d5438dcad915de1dca2bcc51715be108c56a856907b20f242b789428a8b2b3c49087510e362b6431d8a4f05fe44b2211c5790a2e2b7c1e4854524be4a64211840d2b1a21dc4fd49438ea2431228bc5710a2e537456c820509cb1d2c27245178d9e15ec28b8ad3297653d494c4517892a145a49ed6b3124d09be13793c69277517490b4933878e0f345bc492f93f60f045054927a4b6328428291f52276161c93a9684922b0f641e48fba8ecf4a243b38e36922351a48f28a3a921b284c4ef8a03149254b44f84907a2ce0d2494f48fb9942141247ac3bf07cd23be9d286fb2c5523961e39346844b0894b7548df837e0584b1083bf28d523661e38cf691a71d449ab45478a8e165a1abc64306ad23461b983bf037e4ed49ee48c183b649e245bc6bb286121e687d858b23b921d635f862525d91efe2e6879fa74a1dca3a2c7ff00c51cce21f844321b5184e30b861301ca44da2f5c31b064114d61d791188a6755142ab85550d72025c00144f7880a0072278c2db001913962cc975b0a09000e00187be862f000c18b42458006091218ec0030639131e00184f0891b000ca4b447f80065a4223cc0030bd5101e001966287ef000c9874395800613da17bc00305ed0be600182f885df000c177432180062bd2181c0031c510b560018ed28493000c1fb41018006234203cc0032a4901ae001923c80d3000c4cf403b800600ea033c00309190196001840680a3000caa3404f8006491a01cc00300710136001914e8097) (ReplayFast.packedGroup 6 0x57cae291d3144a27dc1ce93c28097134c44e83ff08d6133c0968a2d040a15c413092f9144a165c428960d23ba19ac3b982db27a2571400685cd145201dc025870687ff134c096866b145a111c36c878086fb4ebc8dd825c825b04b4130c4d3099e28ac1308a2907fe0df451643ff8ea21cf43b5859c86fb11ac2698a2b04c228a4b0683578ea20704a3e89bc84c3134c515826113ca0a7c503831d8d86070412e89bd11521fa442596c90b9a4f340ed92792d6627da14fc09d252d09862698a2b08d6098404e8a2d0e3a26f4b0691dd0a2d09862698a2b08d6098214ec9bd0762281a130c4c1137a0ec4b06412d89a604b4af893af13ca527425c8a252e5a28a2096c4d3112a482c881812d140d097612e877304c20f1c32191e523861b2c24e8999145d09861e396b90c8647f42b186e1025a4484b95937122620c744fb95e313c90976096912104ba44c413094b92d725cac4f24261853a09748988260853b097489883c50c8649ec883425dac621b2c1e29469025a482c0e0849d146626fc4a388d313ce4ebc51a412d853a125412e837d063204b443887d70c860f1c2b4946923ca470c36083570ee60b6cb0885f90c02173414f81f9298e17ccbc28a2e86af15a424a93710c110a761be812d10e2190c1ab82a1078e0a721bec3c724210d5e31085632d720d5a12ec12d10e2190c12e8261078247f48f285632d7228948fa82a10c4228521abd1f514290a8633896110f7d0986b5c89f684bb44c4321872504c104b6321872504ba04b4130c49d0d9656548e1412da26204b4130829da3ca5ae45124261878227dc26992bf13e904b6392812d2b2a4842096d6b90ac6133c4fb83c128d228a4b9589e5038226f4b508547025a06ec0e3956d11020384adb877284bb133c4018643078e5ae4a3491fd23ca470cb7f85630d8209748a48a29144a151c4cc81bb0f061dca12ec8710fae07044df8a230c1228cc517824708ca197c20f92db0ee65164262861d05b6584c05a84210b9a0a740fc84cc847b2e8c9d288cc83830d5c3218725078e0704400883122065ae48f291c32dfe18241a383d5129228d20e0c3c705c207041f2836f06ae0ec451982a10b9a152cb6241c1878e190cb7f82a1076208f41e386432dfe229c90588ab10b61f4431182e10d9615a44678441275e0fa41f282610382070c111837d0fde20dcba0921e847b229c89088ab10a21f643e8823d078e0d5c15085cd07620b8446e8a4705761cd4500825d2d8a09541ff94bf0ae9097618c86d506d21a5c0fc83d110c61dca11ec23d078e0a842e682e107ca0dbc3a89404847b0ec41e3864306ae582c8e188ab11ae1f44150862305c228cc2b488cf0882216c46a85cd237e18cc0ed83e907ca5d5c12e825b0382070c1118773047208f440686dd2b6a5bc45144357878e1d1c8f288af0ed20a8439085cd07620b841f2836f06ae44c45144747878e1c8415085cd07620b843ea87e70f561d1c418c6431006200490591032e024bda3f3c2a10b9a0ec439090eb0fab28a49a18a3a8f5728ac9a18a3c8e431c843b9875fad72469c9a747218e420a842e682e1078e5ae445787690e8f0d5c39ac36f07c91c8615085cd274a0ec451d86c90c460b842b588cf09a64afc50e43578da64bf2150c62305c219cc43791032d720f1c150862305c219cc437910306ae47948a489f713322892304c3d51446446c51742a18c460b84339886f220621ec3b487d50c861dcc1e2823b267e0a840cc92268be72444b0591e314510ec61d885f30d86095432186090ee6145cb18823b0e421ad445546098be6173c2e686c30c460b8432191bf03b61cd430491c311561f44428825d047e5a6239ac5f30b9a173c1709777274a27a41b983c72f891c869cf85f28cc74e9451e4609a74a24ba2f9c2550cd61c9437187570a2e173c2e693a5147a0f1c27643b18c460b8436183c71a5502761d8939f0e8e1d443a98a1314920dcc4f8809d14890ec63a387510ea6284c52285f313920b8431187210cc60ec430447218d820d1c3c084468cc71d443a38a490ea6291450986bd13e202749cf45f394922914509920109820ebc2f943b187625ddc33143b1876252744f843b19492280c5228a13064624341d896c9282e221c30291212056269a331ca13149227c41b98a452d6627241708a451392188c52489f10d7a0c649b8834723f618265248a45249e28fc32094168be727c41b986bd1942280c48683090be628fcae588870fce5daa2f9c3b3088e4e9487f844b266a328415c89b2876317349d2924e813b1d1c65087190ea61d441d8930727d62724510972b068e0274a4e924e813b280cb9583230be621cc04e88708be7188cad89149145902764258a37047e188c17088e311c244843e7825d2abe0274b1186a9061a1bb43758377028e14e49bd81e289cf011410d8325090e002c27380a18f1a003c05044ad998e32440c88cee893b07ac51b849d2e9628c224ec4ad03d628dc4fc85f314661824504864d093a26fa304c1eb0e6917ce0f58a090be61dcc51b82050cd60b6c3d545f3ae5e28da256c95503d70f5451881eb0ea612b2287c6510ee512b60f583d5281628c20f5c9f9146a282435683d5146207ac256926114661aec1e0960b0c120c2457989e6895b28d44fc89bf1086282425685f283d728d4274862513f2)) (q (ReplayFast.packedGroup 6 0xd24632822303fe04bea2b8c5a80bf015c62880530f8e1f2c3c487bd0eee204402e8c6918e20d24632897f18b216a463a805f2e0e315407c950480bf16842cf850b0a4a31ac21b841880bb1684bcd858f18d9015e02e805718ae168c2d0859f28ae316c0ff87c70eee13fc2c78c692f3631b202ec34918ca053c10a805c80af51740a785a30b3e015c3ba81ff00bb316c1b0918e80af0d241918c6500a61fac1bd83dd29ea319a029c05318ae050c09b8c650692314a029c05d0b46167c0298c6f028204ec0a38c5118a631941a88c5b03fe1f1c3de945d06460cec097405380ae014c02e85a30b42167c02f8c53026a04e46288c6506b2316c0ff87c70f7a0d5462a80ff0eb6021403f8c4f2772311a1aac5a32d5e217c1aa435980be314c09c8c65026a31440998353231d0d56191812f83c6316202fc05700a601742d185a10b3e04bc627805f01ea04240818c5518a2021409f875b18ca1f1c1a8822983fe316a02fc05f00ba04cc2d185a10b3e50fc9e991930a1631ac20c88230f9207fc114412f80be017409985a10b3e0384097943f27a6464c2858c6b0832208c3e483ff04530d6462d412f80be017409985a30b42167c0158023025e4c1408180c1051a314424a813f18ca0d441aa8c5b03fa1f2c408841718d611244e9822887ff168c2cf81fe87eb39940bc8f9c87270e4c1fa8195033232dc9dc8d6487eb37b49dc8d2287273edc7568ce103564ee46cc438d805652921abc357034a06846b243579b0206ac74b430187ea443a080d64903de0402176c797141901de17694eb2e35012e11e8357025a01dc322804b0c420c045258a471422097445588510ce22b5c3b985cd0b9e198a180c38d025a0e4c1ff830106fa283a1ffc38d072604b403b804b2e5628cc879949d14750f5622a88a687270e3403b86450c4215ac7f4438d825a0d5c11e866b00ee191402586210eae284c1c695b110e2482c3fe93af10ee27c21c6ca490d7652ac4e4866b0b9a493c92e841f13e10c762b58567146d04b609686d50a6504b61ab831d0a9601dc0258563071a1414280856d25d628dc2a5845b14261a143b9812d147e1b44af596d716e904b6366812d0b6d0e362c585870a96141436a831d06ae284c11e8a4b00ee191402586b9232e0e343c089f125a60e4c35f8ced1c2d0c761ea854b06390f5611e807700960ffc1ea8a35239a43cc4558a3d10a21b4497986610ee62b5c50843ff8ad601da1eac07700961b541ff83d52842279c1be8a0887ff152c8e688ab10a25ee42e683d38e0a1ae4282815325c90c76bc286d30a0a4f5c18e911128010e768cb92d286af0d5c3b5857109c90e3608393d70a9e3a7495c808f00da4b240b443658ace59121abc571047a01dc0258357071a291c3628365081a104c51a85430a590e360258077047a0d5c2d8838d141e0e748a28a32873b159c34295d6871b16c439286450c42173c36286bb06ca56c4206841310e6212cbd28537071a52ac296864d137d0e368a28a0886cb18842e7965910aa56c21abc357284e119450586850ace4514517435786ae11943228365147628f445d8a0a86cb0a3431086d70cba4f0c1dd836505b61e5c5088a0f2a621aec4f0925d0b9a472cad8436584821c3422d86450c42482486588710ff258d21abc645140227fc4f995a90d7622e43b942a1a3665c2a14fc1c113890a7611f8a02847b0a7494d8077009608f414f91b514910a7e22d86450c42070412e89c51156229c26096b310a2448416c89ff15ae19c418483c10b9a0e340af879f14764ad4a118a32847b0a7403b845b0c8a012c3108357053e09749cb88ab11521dcc42d88510fd2482433882e305ca17342e785d7047a0a842608365274a27a21b2c6c30d7a0dcc1849099130657cc19442a184ba22ac42881c1054227021abc29d00ee012c14f86450c42070412e88ab10a22b5c90486710ee60b3c2e685cf06ae26dcb9e89c086af5accb71431dad02140214ec04b00ee4a6c8da8a130ad6283c50986c308b6188461e88cf11560a7442896870b9a173c9d28a0a853b1e5c3b996b3272e27ca03bc07714560a748da8a2c853b01dc515829d14520d5c503429d86ca28b414e836500ee28ac5038a2d09820c744f2436580ee28ac503804b07fe0e741e9961b137a262c43991b90e4a10841b2899903f2574c5124421813a145a1ceca07009618844fb839d0efe1dca1cec07714561c941ce43ff80ee28ac3218647145a1dcc1cec09d23b901de31080771452281c1ce83ff145a10843238465a1f61dca210c421009601dc51486210ce221c422ad20b22151086503804b00ee28a435d94ab137a18842e685cf24ba28944f2841fa75e227442882a087ff1aec32186c3038209741be96e1137a22ac4f289f70756091c9f3439d80ee28a435d86210ac615c451686430d8650aa130c555005e155a03bc077145a281c1be826080ef0e7403b874b0ed64be4b7a8506873b01dc235866b040a1d2c2ca859901de13f422a933280ef15c403b8563145a484c453920b275e098625c89e4825b173493140778ada288a025c4d3025a28b42b880770096134c13084cf0c4252dc2ca854b145101de02584d3025a28b4130874b221628a2025c4d3025a28b4130846b099e188444e885107fe08142b8859700961d2c514960d0aae01dc43c877280ef) (ReplayFast.packedGroup 6 0x4f5c2908529213a3eac057809b20d639bc85184351f5605142858008802b4f5c7378521214614a484e84351f560514285809b00b20d3484a853b032e52b441f8de3002a206c20a939a80bf0d3484a405981363eac057850b0a4214a484e8049214610d49eb8d1d1cde00cc7d590a3028a42a4a56919f00b25344107859d069a425c02f84a8815f036c06980cd21423474a378de281374f5cabe4057887e015c9d590a0810b39bc86c94ac80f7036c06c80cd214241046f194e928b618f4241826909560aac0614079a0d6088c2d490ac80cb012406f949b2139017624a8499244a378a02bc435087642741f9909680a73b240eb401780f231bc02e801700ae314c029814d18ae162463981ab0342313c62a8065011e16fc6354079802e163c03c405d8a160172032c435271e040a02ec01700ba31a402b806518a501e60a68c5680cb144c28a8c73010231aa00bc01718ae015c629819518e60194637858318ed005e02e8c6900ca31bc227805718a6011402985a30b42056404d8c5501fe005c623803100fe1d643c3807b189e038400c807903ae314203dc057033a314a03cc5a10b46015c629809b18aa03fc00b8c470062011403f875b0f8e31b406b805d18d20194637844f00a601bc107876d03fe110463a401780ca31bc02e8c69002e13fc628401780ba31a40328c6f18e2113c03c80e700ae314c04d8c5501fe011402985a30b4200cc0b98115002e1e4403d87ff010a142c2c28c730a321584635846b015e178c0f8408580ae314c02280530b4605cc07f80330b42005c0428c4f022a1e1c40d807b0b3e0684639963f28ee125420d8c6a8137019463780f1188e150c04d40f180ca31bc02e8c6918e2015c62984ff18a203dc0ac844f18da011402985a30b3e035c0be827f022a313c3c380e1263a1dd400c828d041e07f4a4a8c5b0882114463a409b80ca31bc02e8c6909fe3144019844f18da015c629804500a601e49dc950d090a083c62780d1013631ac21984eb0291026e97591a30cbe1614265406598da015c62985370232315c032809b01ee03fc0928c5118aa0784638409b8232315c02b8c530136313c0d58108813731b408c8c57025e078c62a805301e231449dc8c47244a125429b806500ae314c02280d7087e168c2d0853b295a48c404d883e83c703c4628843f295e31c2078cc710a6e019421f805718a6014c0f08c55033a313cb8e805718a601142d185a10eb24ee407841e182a210fc02996af0646078429d406580ae314c01980350062314462c8c4701ce4ee4627819d18aa5abc082950d011201940f383f683c310fc02e8c6900ae314c0228053107e2104422881b0ef620840818c6b088a078401c970f188e032407680e108ee487c62e8c4f09c60b7cb1641e1908e1f0441d805718a6011402985a3041e018c0f180dd18b208b462e412f8232315c02b8c530a26042208ccc6d00ae314c0c88195189e31cc63893b9188e05ec08c805d18d2015c629850b0a2a526c635411980ae314c0c98c67031231540c88c4f2dbe31740ca80db087e011402986ab0c06181c352803108ee04644d78825102220ec26e90d1020614fc25386ed109620b2081c5a10b3e145420c405d8b420174081898918dd040e02e85a107fa084463684530452315c0ac80ef0032083c0f08c51087a10c40818c7518d61f1c246803d0f7a31940978c58845308440a68c6c842301742d0979a83c301742d081e118ea10f41fe41e180ba16841fe845702aa168c0308439086231b4635804d18ba053462b810301de1f1c00c803d0f7a31640f181e10646095412c9473188d053602b8c53031206440ca8c55189e5424639405d806e015c6298817101e1f2402e8c57029a10bc030843b087210f42188c6f18da31d4635821118a207fc0728191189d084602b8c53008a168c2d080f70eb2064403d85bf189d07fe2d1859f02aa08ac114414d80ba315c40c8037023105262d0859f0932105a08cc05718a6011402981890322064c62a8c4f18ce5b7c62e80d900c6087c1098c650696316a02ec8170f920174081c59f087610e421e843118de31b463a8c6b02b203bc0a6803d18b6084462c405d82060174637410382060426639858b18ed040e3bb884100ae314c02985130a7503c603f8c46801300cc29d94ad1082211492180090f121edc90f811906e2071202fc44d01e2495a02bc34928ae316c02b8c6f0b46167c632821503fe1f1c3bb805f021231a202fcc6528ae316c10a85a30b3e07fc3e3805718de1f2c424805f18ea040c62887bd025e16a462c412f8b460c940f1410380ae31bc63285a30b3e515c62d821503fe1f2c424805f18ea040c0a4812f18d2047c0a0c5a9067d04be2d1859f28ae316c0ff87c70eee015c63781098b42262202fc59f0dd2088c22185da80bb164463b405780ae314402e8c5702120d24a7a8c7118ca319c0bc805f07ba1e3c1928c59025e05042d48c74825f1f1c3c4924118aa530c0cd8c728213015c284405f842a04ba02ec05718a2014c2d1805f18ea01ac62e81091032017463485a9069253d462c8ff118ca319c19281e327c2224a084c05f18ea015c62887910f860d5462a810918d216a41a48c5912fe3192084c10927a631acb83850b0b42167c02e84311039017e02f814086ab014c07c811502e631c20a0c5a30b3e))) (q (q (ReplayFast.packedGroup 6 0x14c6698f1b01a600549eb8e9f00620024969811f1e5e01b40aa80c1017e3d3402d8215043e3c9c1578f2a80b7015c7a485bf27063d1202bc137008a10fc9c1919f1e8a144c25f8f508013155ca3c805b0b3a014c2ab94791e36016c7a68015020e334c06993d71d3e00c402b84bf1e8a4e0c10786b927960d3c0048f2f043e332a02bc0530aae3c6c02d8f4d002a041c0158cd301a64f5c74f803101820174038938300ae3d1202ec015020e014c8f080c11996017c10f8f2e80b701e42ab405380c253943b0805280af149ca5240538aae018402982c12a5d014e02e8ccd0ab2018473e8ce9002a4f5c41c807b00a6015c1b482bf0f0234e202bc1070bd5014e699843f00a60d7436f86e100b6156c8bd807f006e00d4018874f00ae16a4694407f81fe40940c4899680f7017403cc58323e5019625a8e1d0c2612aa030c0152ad200549eb93ca80bf4f7ca41405daad2005202dc7df1ee5015e7b2816d19e9014e660816d1d6d00f622b822a802b220c07081c711060564282401180de5972004c1bb225e038c9e58e7d294e0acc8a99489097e13248f54007ab3e1b548c040018022000402e8faa800300440008de301a2014a000d3b90022347402d80d7214200048518009000e3b8473780f70b125d5404240118002428c00480071dc2005402f97550a2a427401e801100ae4ee4ac24057801239bca3b897100ad00f600090a3000e3b8428a909d2eaa142c21f843b0079004600a805f0a16000400397550022378c8518ee10a2a42740048e6f026a00cc022806120d60dac7fc819d1e724364a8690332f1e11ac31e826d001a222c8bb821f25d648d484b96390a560fb4a9b4061802a00242a290d880bf005402f80012146001c77080091cde04d429d8793107d017e00090a3000e3b840048e6f01ee04d421f843b0886428484b90ad2afa123409387950f1216a49458492802b00540038ee10012202c73740158002428c0038ee1001239bc07b8135008a142cbaa8515213a04543c680152982526401ec065214100560038ee1001239bc07b8135022a1e4441d878d104200048518515213a5d5428580610a821b8c00a8fab007a41acb1c821f042a112c820901f0572028c13182a70cfd00f6030820f02ae00f485682210bb24104076970f0b12425c8509375215100f60ab80071dc2002473780f7026a123422590a10afe00e46f18d1d04fe42a200ac1bb0002428c0038ee10a2a4274baa95630312064c25f8f39212a00549654011801255f2000c0011f5601740038ee1001239bc02295630312064c79c90952dbe0034854805f090200047d580071dc2062479c8011214206548559563086610e484e8131212d00060038ee1001239bc09a8033008a05642c78585214242ac8549629034206b40708f39212a4c749dc92252dbe0afc68e90d9092a003480f80d708ee00041099577212e10cc220909d215a1a2401e906b1ff253e4273405f8426087c80f834b20d500467d580071dc2558c0ca950921550026004801100a742842c4805e802b39f415f80150019004600882cb0011004600480792152014c03880c901da0384073800d1bc6347401884770b0a001c7708045214604ec21f941d213a47bc2148425092a0044abb40798012017e85580071dc206ac7ae8de280b3039c8724053a57a13fc003856d275900461108213215a170480f40098012001c7708fab026e011402e90a900b23474b56805f09fe160484b8d2d214210e400894d90f6a20cc0e284dd09c60624ab1849505c6014c79c405f9f56001c770859d00be54240c48f3880cb020484b405f800e558a02cc0072772558a029d2bb2081002685580071dc206547d5400780a601640048fab000e42ac0c794bf1e710176069807b1a39016600480070a86166202bd0c71e7101569eb850480130024029c95100bd0056109901e8013001c2a18206800f001c2c280070012005468e80d70b12428200ac009000e4ee42c48de301a24282004d0a3001234749eb805d1e7239bc07c805520d6051c02c8053213a012421a9495002a05dc84b405380ba3ce407c800701ce0154835814700b2052ca3b805701be5254107822322c642b2004c05520d6428c0a3805d00b23ce4003814b001242742948057083a539c01580f51cde4eac850805308e6425c03280152929002602a906b2146051c21a80310092002490f878d00ba3ce40eb805fa7ae39ba004c05d1e7201fc02c805520d6001c0a5821f0446005482090ad00120134850405d800e5c1c7318d1d27ae14a484e805520d6530c70690a30a1642a42c490a108ee0174ba74055800e01549eb80592e0e398c86c4059a7ae433202ac0551bc6001c0a5834d212a0d4480f829b0ee655b41614055800e052c97d400987de425a003cfab0012017c03c909d00123eac057809b20d6050c05390a300ae030c25f949b2d964e6ca7390972142347402c8055000d030e03c909d014e428c02b8fab001202bc04d80df29ce0162053c079213a530c79c844900123eac0c594b1071a378a03ccfab00f2530c79c818d2962042c84a40798012539c85184351f56012400480af0136016402fc2a31e72063402f40599cde01648514015a0d6086c00a40599f5600cc8358145040241ac7d58145042a407c1ad90952f1607140539198802b01e47fc4009802a) (ReplayFast.packedGroup 6 0x5446498157196632c40ac8cbf021632f421f80dd00ea330465a821f006603fc6548323064a32b40238771233e48d441a850b0dd2331c662858b198655142888cbb084a125426e84710b5232e2023c049008e010c65d8caf18fa514413592248217052c2c98cc681ff04fc0ce81a101fe042c036859302be322c69a94a70ab5042e69b85891a8903fe09f819f034203fc0ce804502be055c0a8815900e6051c2c5810b1949051e6a181591a7a04fc0d0819d02a2324465395070f2220ec6a2814b02b204cc03a843f0a76142c2bf83348217335469d8d0f191e348c0858d07043e0374a60413f829605440ac89511925042e8a99489056618c4a23402b8936125c6f24021805623ec01040df84165cf48b24039ad2e2fba010c02b028e071c85880110072001cab68020817b2f8c2af8bb880fb5ccc5f240219a22047c00680e101be03bc0648155004201f4018821f21b20ee4bc882550bce0a5c1ed82e702161f6c3c280bd027e11dc740413f843e3a24876813f09a24b52010c0211aad055600680df1a6e32440aa8d4500025e440d78d2682ab329c09f8033043e161486c8d3d07725e4421f82551a4e0a5c1ed92d4823f047ca38817502e6329a08fce2b19ae05f4a38402ba162051c08f802b28ba5abc0e380ef01c203240088039000e55b40aa80df001a3d2c7518f311b1a335c09c821f035600c47ab85851eaa3d3c23b843f27065034abb828b1e8d05560aa819d28ba49a40ba8c9082ab51747818175198d05361ab81ad035e069c6ac4149835e06b46b741478b16155c0a2d6af02631644282412fa14a39ac0be8d188233183c1634007800e04642ab4007800e04a62c28504824b42fc0d58dea823304640088387024a0e649b7412787860f3c5f04125abf60ed208cc011070e1b54000858b0a65016602c958e822b2d642b48b6c8227583c7d1410b81aa0a5ca07962c8213162c3584103a11e3b740d48ddc81cb14143aa815301ca1674027822f2ea1039608180e52dae5ce2072c7550df20392081c1530eaa03b408141078eaa03de07b81070fed03de07b881f0a9613ec27c84070a09041e40f80f70a961d54076815702071b541ca40f7903e152c07b81030df214148c083310d71040e40f854b0eaa0396072869e81ef207c2a587550b3a039627d84f901c903d67ec8fc727063aea078cea727063e02072c62b293e007c28240db872e3c5a06bcde91dcd034e6438cb703223382068c0dd01aa34da066d18700b63c7437f40c1ae5602fe8a480c113de02fc4f1804b124227aa05fc0c113de02fc4f880d113d627840e080cc81a3030449089ee819b24f44da40c18182279c2b685431029030697880bf13e2279432789e30c4a159406080cd1fd20b62066c0bf13e227948e688ab10b620bc22d85650a16193c38588b50eaa152c2f285010a0a27a4bb483f928ba0cac87984132b725bc428683f109aa173487384a71dee085c0e680b90be903064f5804b25e2278a05fc0c113d61d3405f40c1a29215c402580c0817f1c94ba589eb122602fc061d3d9000103068fa89e2817f27c416c86db269247748ef865d13d219ac4f0808105b64d5c33a89ee815f0e1c3b2822f0505029e7d98ead0a2a3eba051ca1f0096290a04dc1bb1c4e05bc63f4093847e237a048d1490479020617f80810019021650e8a05143626ec1d88a2081031dcc3cb879905d901fea72933c80f7433c753407982720daa035c43926e9018e1fa908e80c35ecc8f8405f8d1a5642029c4c300a501761df930a80b710d439940578aca5eaa029c0e309750136a2591191ecd00f620484792c91009e035804d0b29008e64d8d16802b348c64381ab196d00169dc80048013150c2974005802a55a4029801527ae3a7c6698f1b1a2a0024191833d06723c8c7978027000a008c66581931e7a0afc9388f4907c2086c0698137008a00c45cb843f1e9a00f48e04023855e4692002c02700a6005468a800906723cbc19e8f2304360c8c78d93d71d3e334c0028f4900463d348e0803d1e56038c11382af0dbe528a01ec21b01a604dc022803107c22e5c0c9843308823cf47a28f53057e148c0514005804e014c00a8d1500120ce4797833d1e46086c9eb8e9f09663d442588f450a32039424a8cd31e36034c09b8023000a3d3421b8155007a3d4a013c053002a345400483391e5e0cf4791832319a63c6c9eb8e9f026e011479380271e9a470402b849500b63d24259941a80b7016c21c84ff1e85016e10d80d30062018c91b8825013e137202bc1cb1d3e086c78d80d3026e011402d8f4900ae10cc21c8f451e86148c975405b8b1a3d52013ce9f1e4e086c6698f1b01a604dc02280310046016c7a480e524e20a3409487750eba10bc0609271004e024c048805e80b7072c10d843f00af1b743f8828d234a3caa011ccd31e36034c74f84950f3a3d1425f941a8013014c6698f1b01a6345400a93d71d3e00c400480270046024c04892d3023e3cbc03a81551e9a016c02e805727ae3a7c09b80451a72017c7a4940d2706142c2128f4480bf01149c18f45299a109c28596710b7a467c30d843b0b4a3d0a02ec01500a63454004802325a63cbc02d811f02aa3d3478d93d71d3e017469c82bf2795017666980d30062015e24a80570f3a3d242588f4480b7085410d821f1e4e3c8c0898f2a8013)) (q (ReplayFast.packedGroup 6 0x128c9ac421783d2011c3a982172eee095432483890d86071445287730453128c34c41c5838a4fa405f421783d2095402387530ea25e0c88c8719042e1734bc187530ea246fc111d45126b609341e8911926e20594111934d2ae5088e03694832ca9085e9ad815f049a0f442d88389042e0b3c25183c70e5a5c0c45681f90f5e0b0cab980b529065d9480c81b4842f093432486c326e256d49f48a310656289a107c9530aa907c6b71833283d3011c36193ed0381078e90896571265011e1158229008e078c0e882172cae22ac111822b0452078c0f881e9008e216c4288249041e45242028b3109a6116cb3d8667166654e455f4249a2922efc97584d308b61a8433385cf15ca43fc5e5420f808e08a40f1864303e2083c3a98ffd04925acc81c91492f8e2dc4879845b13f6199ca9c833284934e7c0f483b3008e08ac42d83190492452435c8a7d0dbe59ec5404249a73e216c3e8882707f208ac11481f1041e011c04f966b119645249758ae31942141487f83d126b6539ca628535178108ae114804703c6190c0f88621041e07a43a882d9179e3ff4365856916f21c9c455882719425acc8a48501150a2f141fc809f09a64942114c1e9044f1d4c22341e383d21d4c223914903a22f4c3a88be503e2083c0f4804717924014269845b10b2078c5ed4223994214020f1d00517922cec31982232d66171c5be83c915da058496880bb03c5088e5e484d3151255ec3e98aec83e307440f88215a5e22ef20f8c1d103e215ac10a92bf042f45248024215a2922ec20f8c1e90ea6111c0f88211a5e213a20f8d1490ea207c49788bb883e3011c32186cb0e4e22ac42d81e904222cbc5988639127a59eca248a5f16664bac0f890ff157d084602386430d961c9c455885b041e3ff49788b6f176259ec89986df1769083e0239149047a08420f4d77703d20744b958bd309822a245be823f0e1a011c8a4949d124e2f248028bdb10ce2ef20f4c4c1008e07a4bbb820f042a229c890972b16e629fc89c849c842b1b0c8e29643079a2dc48988b72841f07a43a8972b179d07a6bbb81e90d96011c32185690e4e229c89084c1041e084489c892714f508469788a04841f07a44938b6e83d31b2c02386430ad21c9c455885b0a161d440f48b79293a4524b25867683d3011c260875103d2083c8a4804a841f1b2c32185690e4e229c89088ab10b644e4a4e9149150259ec53e41e9950a4bd450740478ea628343a9804716ee07445f087510e861b0c0f48b35061251ec8a48bc283d31d4c0238b7703a22f842608a8325ea5cac5e640478ea6011c0eed2f1176d011e3a981dd2c362a0c506838903a2128c5f087510e861b0c235809f0416556c0239653079e08ec4558c491a46564c2b78bc2808f07443a98be103ba082c1c484a302ce0594b0d977715ce5f0c4cc89530e322f543fa91490aaa19243968bcd1786160c455845b08260cac41784a70b76173405a81f90b5a07a428282c3008e22f2105c319243907763a98a0d0712074425187510e865ddc59a86bd17c21b0c4a6894f07760f449ac8ae7115622a432888270fa21f64425820b2d662a0c11d820f176e18a404f911d2b32076c10c81dd05a61564a1186330b5a16bc5e18bcd0b9a0fe422d80bb0dd61bb4195847d054a08c43e4938c841f44ec105c397273d081e916872a84030bec6de8dbe83ff28842b484e883fb07443ab41f1879e22cc37a41e7a59636641cb8d9683c75a6c25241e1a16200442fb40f18636043402840859e0a3f8a012c1cb03a20efc0128085148a0fec05f408583a21b8c3ab83bf19420e240df88d102c22d9c5aa891b0d9615a4395839114e6448c97a88a7115e20bc1bb8379158e299428089271366452428287a10ed2171c8cd8b410b0e162c5a5914b021e05fc1f4918909aa079a012c1d10dc61d5c650838906221304280892713664524a4e808d0a0a14f42c3858b27ae009404281e3037e03c47d28cdf08ee3e82078c1d10eae32840df918927ae046c0b4808f2c2a410c04b871906720cf42448ed10cd20a340f082b51c8e03c40f38ce31956336467380352705079e018809f278103c67be899b006203c20f1ca451386194c5134085810a13a454892f5180507868ed8362804b5a2423f833d004a56fc0638ffa83af1aec38685fd10fa52da0e8c5710db614ca0e5d72b088d07169d9968e834f3cec83183df2045067e18993d7068506566e581911d9d022ea85936d0c6a022a0c7c5cd2a45063632d862b0d3505de37d94da82db012c5224157a7be1b54b368704826b19ec343861a81ff04d407f4155823613fc124414787020e0c00c413fa7723c5a08bd72b0939042e1db800081ff011401992b281fb3e5c25e40fba7ae1d22024c2f92aad00262a1856d00aa0022003c157000d011e036807304e20c1449083b88027004c0ab814b1966054464980ff195201b40398323064a32d4656827105fa0c1484283b928a2074432d862d059a56d49124013829603fc654801300863d6c63e4013808e05640a58cbf02a2324c6608cb1021632f406e843f02ae32cc10f8033188a310c09980752a2a487c3b8919f246a1dd43c688350a161b1c37386e9022e331c662801301f603f42c5887f198655142888cbb084a546c24a85b10b8213742708caf08ea11b433681fd051e1832023c14b0266) (q (ReplayFast.packedGroup 6 0x4e7c1d681d1012206fc6508013038a2d1404f91490a022d441fc96c71052232a0e2c2e10c460dcc1f5880710a2560c0c0942f17f9060642887d10c46027cacc825b0c0a1a42048cca100ba02749cf83ad075e1c6400980470ea6074455b8b67180606fc04f91490a0a1404223810f28ba33749758c290d8e02440bf815f0aae162c48e40918d7a0dcc3d187e910960cb4b6481db2629019e0898f8a80271d4c3a88743008e074402e80912d662ae4170809d037e07140c0801328b655ac033913b210a562c80693311abe01b4970406780ba027402387530ea21d0c0e880912d662ae417081bf038a004cab5858b23e9004e3a881d10ea6011c02e80912d6602740df81c503021c646508013180e019c2c9960480cf1d0c0df81d115720b84033857b0de242149eb95650b0e5812033d0f900cd004e16c8743037e074455c82e1135a027c0098cdb05fe43e49aa85048027164c2c5956f2b3e00846808d0719f6340c00984d909b60dc4853418195721d0c1709429180e55ac0c041c5ad662ae43a182e1075a33cca148723180e060604f91012ade33f2048c75100ba07445d780470ea61d0c0c08091157106063a9804700ba1d440e88ca10a0214148a487430982111ca2e809d1366249c61692eb037e162c2c38f3f02573acc7e540918126027202ec7530122011c3a8805d0e860a7c02383c70ea61d4402e874302560b840e293ed037e1b041f48801220648448998180825707149cf871901221d4c3a8805d0e86190c0238a77138a06fc0f18a9d03d239a409593e883d30934ada41e3878e15acb5c9535115622b44578a5910b61ebc3b4935b07a20c644cc83e907ce057c55682cf06de06d40d980b502420b0c1b381f90dc25bc455241c5a73e02443a9875100ba1d0c02383c1038a078c09591c5114e44841c781611389078e3a9805d01221d440f18e69008e1d0c9cf81c50e3208e430595b5153a07a423092bf0c362a9433092c1155907a602e87510ea6011c3a1939f038a02440f18e690e3208e4ada8a9d07820e24549856b0722214435085cd237e098c1d941e380ba1d443a980470e864e7c0e280910c8604ac9f489c4838b0f0438c8643047e52d423785310d6a4e643e6886f12da1fe415d40f181e244f2095c6c90d962ab45529329284615b4078409385c2024a048c0912401037e0258a1c81231d4c3a8805d0e8624f426082d9008e0ebc048825d143a27fc453823d07824484af1855881230ebc3a9875100ba1d0c49e84c105b218ec3218047078e06fc0488b870302078ca9a88ab115a22bc1998827105e21443d7876904860f9c1f495b506e20b945c8962f0d42116cb9090d308f605d45c882cf127224dc0d981b5027202d406f89fb0ba22e6c960812b1eb21b842b6893b1fae39fa0c0c56b22922e42048c04700ba1d4c3a8874309820b64321830902c2593ca3686c10ac614ca02ed39f038a011c3a9871900ba1304983809114ea26dc4739657037e22aca9a885b03e25cac538949d13f622648a48a6e81231d4c023802500ba13040e2818125e202444dd418183d2011c1e09469115e1da445391211152212c455885b0c86017426081c50d865caca4e818111e623c4551971926164fa435482e505c61d8cb8987b283031c6402e93071942011c1e09469114e1e84455885110b613040e282171132452428289271516043c0df81610c4205fc0c084772d0d085e321805d0e324c1c26081c50d86011c9f49149124e0b143508a9a83d309a402ec1e900ba011c3a98217004a128c34c89fc80bb07a4023805d078e088a0f8c5cd0b9e07c2111c6bd06e65f14a8782db0b9a173c1fd81f080bb011c1e39469115e1da44558851044602fc49e81e90e32011cace805d06662c9412195b5164e17a4350405d808e51a44578769044602fc0df83e706f2190c36193e905c60b94ace88a7224222ac428885b105e074449e871900ba05843548307061a0c3c1c7913d0472180430582292b6a171c48c822b049213a45a985cf0d4109262b58851105e4b040c285b5167d08aea3488ad0f5e22ac42d8b47169215a42e7971903661e743d94229958224044818ac50ad216d48a48ac284470ecc0f4c1c5008e1d4c3a896b3078e0e240f486c328d222a4457884b0ed208a41b996c92f8a173416d91bf044623643b942298c861c644da959d27d2293416783d1049a4d6c4cc8223237e476cbb2957283d3299411489c2838b1b0c3a981e9038a08ac9be824904da09fc8e188a7224244e213fc6511302193c580969525ea2c22136c22b0a1e07143a981e904564df402382490ee609ae36191c3114e448443688ab0fb20b449bb818b1f0509260e2875303d208ac3618047066627f432882d127d108ae0e281e9008e1d4c115914904922e3cb5c88ab10b64e7cb958b99293a27ec44c82698b9a46fc131c33d11f509260f480470ea60092115c22b038a07a436180470ea60f1c10b91e506e61af445588a9114e22bc42d87e9109644843b48ba32d9217548be876307ce0f942e685d3126203648df81bf0eda076c3c48327065a0c2c71d422b838a07a40238753042e00941e386c313f64e942e696c9110a440c1154217804a2caa0e2c1e9008e1d4c10b81c52f060e244cc8b5d045228e20e2c3892eee07143b98229158d0716bbb82550d86229432881c48457) (ReplayFast.packedGroup 6 0x4e94794882f0ee610344d241e3a292142c1578a2d03fa28fc0f1829d113a126a14ec64b08b60e443128709105e216cadc84a72de202d405d81f90ee60cb4937829d1391126e5248391221e0cb44e440c1865a28dc060832d146e2924509849b0b9a0c8c5248a130722129438d92f11441129652486c10d8a1ae451f83190bbe127e0fe80c289370e448d58a212216226c3f4849726e2280a196c39114921aec50986c7093602fc1b992f11442442c38d889b0b9a1fa442593cd2212076c29b89510659126e524839115e6497451085cd2216227442d9149293a28b444c8a3e892f49749e688c1017d05b6524854b0a02102c8a48a4914421d540b640658cb618c4a9d82f32d6a5ca4233846900ca0c5a176c49f16de0bb40e88b8b094a5cac274920d114e482c97b8a6d092e2e1424d925c894b2dbc0e88b8b0ae6127c1768497170a24ac4968b25047e13a43658569241a22a445388af1096482c3b48713020e2e1c1b991090d325b243b18a73040e110c2b0822103861d1224fc2ed0d761afc5c384b91649126e2e685df13f607445c5832b22922dfa24bc49703a22e2c176914916fe15ac25c8b250d7e15cc96f449785da2e1c0e88b8b0d8645245bf9643114e482c24d84e92e56125a24dc1d117160bb45c386c322922dfcb2188a7241622ac42d967b13f6527424bd3af16491236ad19553207d121600283851105001e19c80068907047c3a480e720e912069eb811e886310c4257447d8cd61b8c0fe447b8356214a239c24d260511be73a93d71bd9119666181a9191d115e8a494a72572156a22ad3d72075056e22b815b0031112e225951c870b4f5c71342b78d061a3448540bd870a0ada009c0130179045600981148147004c051445380263942228c0132f81113e00992a08893004c61a444780263b1a222c013252910f600996a28747004c1d1443b80265e4221bc0132d3910d60098c10874b004c1d2443180264ac2214c0132539109e00988da83fb004c0fe43b780260eda210c013150d107e0098bba883b004c58a441b80262baa20cc0131595105e0098b0c882b004c4c8440780262e4a1ffc01318190fee0098b4e87f3004c52343f3802630121f8c01318350fbe0098c2a87db004c5ce43dd8026271a1dcc01314690ed60098a008767004c50843b1802628f21d7c01314550eb60098a1e873b004c521439980262d921cac01317c50e4e0098bd88723004c525438f80262c7a1c6c01318810e0e0098b7a8703004c5e3437980262c121b8c01316450dae0098c2086cb004c5e84361802630e21acc013184d0d5e0098c1686ab004c58d435180262f9a1a5c013183d0cd60098c3e864f004c5ef431d80262aea18dc01317550c3e0098c30861b004c5b6430b80262d62183c01314d10c160098b3885ff004c5f642fd8026300217dc01315f10bb60098b8885cf004c5fd42e580262a52171c01314b50b7e0098aa685a7004c54f42cd80262aba163c01315690b0606a924c857f004c1da42bb9db2422c0d48dd88573156c30885ac856f1bdc37e839d0a090ace220844321ad0abea99831d145907fe9cd82b7236d01960329070829b3ba477581ff055e05348a48f5d0aaa47d46b286190c2a543465b851f02a25abc0828ed72ada3eb419e8ec505924c04bac909f12c611dc77242af83fe3bac77781d10b224eb4155c31d229254cc51641ff9dd63ab40cc8d6503fe4aac2aa41ff87263ba4756817b1dd63b942cb84770a8607448fa81fe82eb15544a992ca829b053474b93b902ea32da153c8612596326214fc3090e1222a4453887f241617ea14dce8d02ea32aa14bc01307710a3e05a8d691b090a2e6d18e271b124f5c78542839aee05d4640427f819203149c040958d061a3404a416f82de05e479a426da4e24dac2ce4269800a389a0b7cd4d02de352a131c13b2951097e70c819d1aad096e3278874849328540258a26847f4524004423d9fee40c412c8d128217004c085422b8096089a114c8090e55089e97889ba80cb0194bdd41a79e76069c1ee83e12061088e7208286842f037c3a141f197ba2ada0f4c4250f71078e5168a3f082628da0e2c3c30ee506567868bd283030f3c509402b9e2600ac6f3849f215d04ae1e383bf175d03c640992cb1d15027611d87d112d6097a049c0f12ae102460ca8ea91b2a06a47c6405d858a2a42013c59b0b2a54642ae8159004d00960258024808f012c502401380264a5a012ca21140a07044dd401383a21d4c023805d0026024404980251759024e02e809d01260244009804703a232840c081c5127a04ac5c58227173e452428089b3172a576c975856308b61a1442c93a08257074402e809d008e004c04880930302071449e8753194207440df88d1168a452428285011366111c5a8945d25d6162c2c38b5b09a604aa0e2ca7911a229aa0c0c09300ba0744260972b15523284009939f27d62a5ca4e8ab10b9e4524550845b09a60d92049c05d013a07149cf8323008e0b843118091002601740e88ca127d6024c5c5809f0302201cace949d13f6560c439887123721f3cae987bb04b5071612a809107664e7a048d2f1194201749cf83ad075e1c6400980470ea6074404881c5152e29ac8a48501088e2a849758aa908b6134c363856710b21d043428ab10b9a29742d694510b910716023805d013a))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c1db808d097644ec2ad86150c22082c2ab82cf09de01748c5806106ba0cf4127847e83f70edc0e9c6c102be1b5497881cd831a08fc0e881cd2ebe271415591491fd2193c4de41cd831a08fc1e381cd0ad2483411488a7115a0b3c90587af09de06d402e80b52292483c4b141cd856613a48a486bb0c4a157c651932c831b07441968ab7039a063455c854b2d8106360e681d1065a2adc8a48aa125e22a5c22d97b7047e2aa42b387092216227444d882f10b6212c0fd8ab10826192cadc88992de2128425385cd053240fc2678a5d0d72074c0c687812a2d07ee3638567293a29acb6485cd1e524e9420689a514b907360e8832d156e4bc454b97b7047e452455087090daa2ae435d910b113a226c42586df10b620bc55c845b1552159c47e88ff1562104c32595b911325bc42ea84a1094e13542e685d305320734267964914ba07ec204818d0eea0bdc099875c865b0cb436a832d03a208fc554914915422ae445b86df15610cb60e8914915424bc454b823f1552159c3428a5d09a6116c1968ab9221622dc44e974915610cb655491491542152c1e985cd2c8a4f24558429f914222bc892426b87760f1c1e1826b222e2972135c3c7077e29e212ec3b728420a5a124c3c717590276323809c8483075c24e4231806a40b2115d33b0aa24d2a0ebc1d72292045c1188a0c83af12d48a481d7022e284c50391cd114e482c50783b325e2442c50241d7822e075cba58a0c83af045c0eb822b0d9e4ce4118d2f1008d08ae0eb866b06d9075e08b83b3076a1dccb2083ca82db0ecc08bc1d1018703dc06183f9076a0e4411f849d0ad2075c08b86490b3e0f049ac88a90fd222ac19585cd092e05b20ebc3b501ee0e4406183f907621b7c0eb87732c061e0424f41d78d860f04328963104d622ac45383dd10a24484a5c80bf24ba17342ef839d2c262bcc223416d87ba46acb2d83ac8187030c07b875527fa45240514117a2920eba07bc0c10dc6045c0b68117018208ac0eb80f71489075e115811703ae1254060804b27fa2882115d3f7057e030408b8001031f1b8c0b6c1d102d9045e0eb83b50782063c08b80bf0ad6092a08bc1d7018208ac11888e924ba045c51c423183ae125402580c1045608c4474925d1432045e2e6832b022d08c61da825d114e482c1e091212cca388a0ebc22b031e075c8a48a2704920df457980be83af030437181d7247605b406141d783a228b20c7c107018308ac1da80c10486063c8a4824107821ab427686c303ae0c2405f8231144e5cac8d4849d142a0f549064231876a063c12086c307821aec327856b25da58f40af823122765db2118c22b01820bcc32d8241076a15acb1e815f031e1b0ca9488a910960f0435681d7061202fc276872522921aec121828d04aa4c2492e81f50bbe12348cd85cd0dca5e94376939b262652141bb922b2d52362c78b8d7b03f258542c38e152e0635ac17481850fc608c2120c21700020afcb958217048208ac196849c84834774060421783a200220c7c22b0182090c0c7849f0c6e2bccada8216831f08ac0608243123e28a411580c105e60ed40c78a49078215acb1e824b047e057c05f849d00ca155c2c3925d2c4a0e2a0c7d5a90183074411580c10ee60ed425e86c32246057c4d186250ab2063c89d8a14831f08ac1da8773077a268c12084bd2f2e1aec35686c3053e02fc891815f284612743f286252276125ca4e818e897b0ed43b989a30c4a4bc450e438bae4a28ea115c1d1076a0e2c4e4823f093a15a4b1e815f0ab212f411589c2897b0e2c4e4823f093a4834453920b02161d5425dc9c5044f442c113438b821612f41da902b0716229c3aa84bb001112f61da902b0716229c08581fd0dc605b425dd20d047e127225ac755018712e406143b5876a12d408389fc896b452402592f105d912cead6832a884719ac24f43b5a29227fc0e88a030d8627dcb2188a724160ed4978910b13e90f2e9fb80be86db07f48ee424ba74e229c9c38897224908161028a0f05b61dca102c20505b60f2c1ca861f0496170c5f2807d096a0eac16c86bf272a4b7c36586c90ad60acc5eb96951789092e1ca8b79134607445f242058cd60f2c0fe8ae9096a092c19982bf09660c44590913d0db60acc10294030ae219742cc95ad06da0784211424b871e187c1d582d90d7e4ebc44a91030b862c8412596b9251a0acc5819695162512d633581fd000112ce1c783c12efa1b2cb9582b2896344a416c44a59ec23b040c88dac84972c84125838e87df0e342af91f5180d0f2e33584a485670acc519424184820f2c32887288567452460581d1185a2f3c1f796b9114e482c108c4ef0421016e78e82b300b643a2257cd8b072e499a255d22525763252254d0771baa06a476a44a583fa1e2a0b5c16b1fa9126e81990d885a311cc96583a8853b0a5c000426d80122924509829d017e0dcc0008297057e49dc3b98a13078609b214ec009053a042c0fa82d101de039c787964685a30a74188800902160b2c8b381f506850a76004800d14260a741d589c905a21dcc126935b087a48a4912862b23590a76004800084db0e445098a490d7609b406089c884db4bdc168927c83c74d6c1364009a5e228848a481e3001228da0f1d149145a116c0fe8a4914260e4428586c7055e078c36f949d017e1c6c24d85cd113a) (ReplayFast.packedGroup 6 0x239432780bd04961fcc59a82a7293a12cc5ea42b9a29243f48cd842b2f3a156c03a91750a0507c66148c191866104c05e92f12ed2300caad81f10abe34ba124ce5f04910a9e05e808715050a6605e8a0d264a2cd2062c0c51e2d02f611f914901790a060fe856f218902f61ac835705320cd42b286cb017a0a040af8327073a06fc1e38b192cea0d5445688af13320f443d78769061e06d40d9975d016a04840fc836305860dbc16783e28533170c05ec31b06ae0a0419383590ace0efc1ce95a5037e0a641aa82a72a7202f418783350d9a192cb3a947b1ffa22ac45486b30732216c41e84b91132146c3a186e914e502f619383bf06b2159c140815f23ba0f5c0fe80bd27ee0e6496887f90ff6216c3d781b3024223bc7fa970d061d0a0614081d106690a660df9150850345241ab82990636193c1ac82b905020e6215cc3590c9e15943658327078e1cbc14c831b057222ac42d949d22760c3c17e88991146173492e82c68573116c89d82fc854f0d64206841321fe0c3a14cc64f06b215943658327078e1cbc45587d906324d6c1aa934f058e561c1ce83990d324dbc3a142819ffa0e72135d36b054d08f6135823d1bbe065c848426b9f3a365c0d78fa684a31b0c36582b2847b066cb2642299c5e390c71c92912ea5089676d8fa284273d7c6d581911d7d07a67268eed2df60c9473081911b55077e3c487bd12fd054e85e90b2828f142cb6a94e2827b400411295a280f310fc03c413794a20f3c544412b8dd20dfa07fc6bf1fd250ac36489991475014e02992a681b3204ca6180fc81ab126c86640a1889e0d2a02ec1ad1d09003e7bf95090cf1002e007811704520284007800b034e4464893953d19be3de475583c3035206b46cb8fa708e6184c12884bf1f42520c7cf843301aa017417140d58646035412c82dd1ebe03fc19d8e348143002c05081a681971b7c2e240a187be064c1a48ec2801f002c00783df1c61003e0d3800f23e2054c8ba8d14801f002c7bc8cdf034e50d48f8833b06620a047af825904d5002e0058df91a25002e095800f0016069c08b944b1f6208f4043400f8016069c00783dd022e08f4a258fb0801f09540f4400ba0620c8c7ce81a701b2344c00082291dae003c09b823d1fee077c1988e65019602840054137885e051c84584410872424c2d49088801f04dc02280d9001e0cbc09e8213203a0d4c35c400f9a2608f47fb8219001d08a61a481a683bf10bc1a282292116051e0ef8146845310e421f908909fe42320efc4fb03fa1bec37e90930886423209ec0d906460cec732813d2915003e018832305821dbc243800f0f8239940ef833b1fed07a61ee812b9f0a045a027c2f505ee013c2a4859c824707a409582990b06161c0fe8a490ada2f940df82b30ade30741148323293a141461b976927ae104c7df8fc11f3e3ac419c833d02463e3c7b191cf04364862114cc1d14922f940df845316420f0c05d822903ce44ea14cca4907de04ac0f4820f16422f940df83c32bde155a12dc66b03f904ae0fe8be514920e345d781e902c206fc095825b0532157c9788c0685333e9478d8fb5076e1cfc1ec425b94920fbc7ee9149047e5efa0f4ca490b160fbc2c99149047e3d74aa28c1d216207a2114c2d9071a301c524855f037e3e94af78fb5052e00142428269070a09f41a68e3e844f162c00041fba21e021a0e9d519240507368e688a7241622ac428882f104e159430f84d321e65c8490486a10abe4ab420784110442534c35d83fd10ba176a0c5c30906e64b441f39241065106269ad8240825b04b446481890aed04b67528e8f03163572092d5672d6e437a061c1251dd1021e0c683c700ba070c0df823f039a04b48a481d31152229c457884b24161da406183e50d86442c9788a8b11d623b404341d3878e4aa49068a98818701748a481bf25e2074c06189bc83a71c443129321020e2a4a061c05d047e06fc4df86bf0d4606341e3812d00ba06fc11f81cd224a22bc3b483e525e2452406181d314c2116c0838a6527664b049e48a62818701740df81fb0185021e32786bb0dde1bb4bd0910b0442021c4268560825b063402e81bf047e07341e3812d26b2229c9058226825b01740df812d03f71b544e2412d80ba0f840c681bf047e04b40e6c569137d04b6061805d037e0a744e2818d078e1d542a5850107a6102c2e685e126422aac8fe88ab114e214490586730e221afc53240c380ba06fc0e89421018501760fd823f00ba074412e8001025a057c11492f101ee0d1c0e64229831a017411f81fb03a20974000812d02be452465195f5078e447c0fe855f04522a745528a9314ee1b2c230862f240a2c6452c422980ba06341e39389126a1e049788a6083f7063411f805d078e074412e8001025a45240af8ca3223e1ae42a585010a0a14cc975840527ae162c7cf80031d563e8c0b3851514e1074e54e8a9304b60b6202ec05d00021b040c683c703a208fc8a48ca30e56229c905812d02be447c0e980c309de07ea0e9c1d100ba00040e9812c83f74bc4536412da27601042ab808d0186162c68a405d8d8206341e3823f03f61564651872b0452229c90582990da206341e386c1047e1564651872b114e482c455885b22760a5c1db854b0a0a0cf423f93fb0572093c990805d0b9a07e438a855f111204b451c4299a276)) (q (ReplayFast.packedGroup 6 0x18c2be83c8812b008c04a82c705b24b2c04b801b057e05b41e4810328ba375a04ac023021a154c04b801b057e05b48a481032812041467c817702d20cc404a859c820747c403191912772040c97181a5a8863aaa0bbc01b057e008ca2e810519f21c0416483c91bad043600d82bf004605b4058c23d0e022ca49dc81051621025ea1a801b857e008c04b91912772499c184801b0046025c9dc816d23220afc93395790aa62494086808924ea569498f83d9051a0b6419d911329fa55d4058806f00da032461282a707de111c0fb821104a6084c72481770432383c72c836903d245242c1844b05d606fc0d2401b804605b415f809723224ee49338553124a043493a821b00360ad44918c9e8037499cabe825b2cda161c00d421b8046025c9dc9191057e0c249334097857e05b48f88097035f008c08282bf28ba1c0493382bf02da161cb56409780460414380816d28ba0afc933957902d2025c8b78eed2b0245d4039807528123b4467c95a5263e410c39881af03ee084c01a821b04ca38c48a4859d04ea096c371848b0512342c23b82c48513135c8ff4275806a15c48a487f50b3a0f642128135051a016c96393c104b2342a132c06d00e65c5404a96ac835f06bc13282892721099613a82650e765b6a0d7d1b72721006e736801b1f5219bcade41a59f463e7c9c18eaa833706340cd81af1ab505be0b7828a8347068c14541a1806605e40b9816f22ba3c52011c2bf004605b470d802302da517409293b91a29008e0b6836d057e008c79b8021214a0544bbf402382da008c0d2817182960082011c16d02e235fc9dc81a102a2008a0d0c17125f635fa0b8c16d034200840a581511ac64ee40b841a5834a06ac74a415982b200821b6c2bf044d0c2639c80008363011402181b082db108c120836d076a02fc211816d0d7e12c418481171426283c1e688c48847090421196a128461fd404b92b6898b157c8fa8bee8143158c05091f509d10286050855f055d12f62a985710979130e1ee81c1076513060e59736896b0a3425a84f0897f0b84247800c897b0cec1ec44878a96096c2434409852e4462116c03d0532102400c85ad045a084225dc36f0242513205ed67d0179072e33581ca854319ac15044b58cd61cda140c66b05010dd61ba80bc809f013c05e41d383a602f215bc2b7017912ce2f880bc84db09b405e406580ca02f2258c4b5017910c6335843089475d2c05e4095812a02f224fd5030179127633280bc8447088c05e449b8cd655fa0f0c66b03c1009e01380bc820f041c05e4135826a02f2072c0e50179042608480bc8093012405e4497ac1202f201ec03d0179020633580808203040405e40a38cd6028a247c66b2add1236b2380bc890f1c3c05e445388a602f223dd179017911e6335879a85e30bc405e445188a202f2142c285017911ceb5a80bc889f123c05e444d8cfa02f2223c4c70179110e7cc80bc8873581c05e442f8d3a02f2133c2670179104678780bc881f19ac4af440988f202f2202d04501790ff6b6880bc87df46a405e43e3aa3202f202fc05f01790f8648f80bc85f30be405e43df9a8202f21ebd26d01790f565d080bc87a719acbb243cba41e02f21e0c66b249d0efe81f80bc877b13d405e439dadce02f21ccd54f01790e2e5d280bc86ff589405e436da80e02f21acd5a101790d5e8b580bc86ab45a405e4345aa8602f219dd53b01790cd6aa080bc86631a3c05e432f8cd64d72196d22b01790ca68c580bc864f19ac2fb43258bbe02f218dc5ed01790c3e3aa80bc85fb1a4c05e42f78d1a02f217ac68301790bce34080bc85bb19ec05e42d98cb602f2163c65901790b0632a80bc857318c405e42a78c5e02f214cc62b017909ae33590f884970bcc05e42498d2a02f211cc4f3017908de27d80bc84231a6c05e41fd8d3e02f20f8c26b2a7d07ae35d86bf05b1077635e86bb0831075e88784b08397072c2e181dd161e159c0eb41dd8ad215ac8a48afc83af452458341c39bf642d47e64103a11e3b740818193244a3e920d6cd731bdd0426084971080ef0f8403b4101820240fa0c6c1ad08f500f603a803c8317075c0f541618d965eba0adc23702b503be2a5850511f214048fa85950b3203bc8a4844d27f613f20a1c143148101de0a18076824f0a342f740bd847e02f207bd4b9077e0dcc93c818b11ea0f9410c878d03861f8417440bd81ee02f45e691491812074461496b9114e482c1088a3081ef074409380bd03ba03dc5d683bf022e06fc0b092f11806157c2778ab3112a227c450818d22861e9c3b4863727ba5884aff83e916ce08e404c82cf227d03de05e80f7017a15a490688a7241613bc97896f71709049e18c936f03fa02f40ee80010e860e24251812703e20c0496182a7114e0eac905910b04921a649788a1a84934bc45a041f186324dbc3a186c7148a452460c81f116ce24d405e88051006212c90596c9221617348d58c0283e3125418c936f03fa0004a4e83ab18661e6c20983d12ed242ca093c31926de07f40ee800107120f1c0938b1d049226646198a45037e452460c841304960eac0f8424b83fa1d0c5b382b906e63f24acf907c83bb2f842b491491786092c18c936f0e8630f4453920b03ba02f418c936f0e861aec8a48bc3293a2f5419592f70b9a497415341dd85320772125c56916ee) (q (ReplayFast.packedGroup 6 0x5202014c37115da2c840f58acd06e6172c44d884b2b9650bc58b401d8012091c18c83a90b86195c4cc845312a6096c00e830d06a20d841c68373037e173c35e95cb2ac2223c0fc876907d60b3cab9807129060694843401d92a6195c22989990b860c6412383a902ce05940f5861f0e22227441780290aaa30dc2b1856d0ade0acc60e84132e4218dcaa68c07003a222c20140298cae07ac12385c308a6187c388889b1096096c4cc83190752059c0b2820f0ada15bc0148bdb16c2308c1b981610dda173431b954d09ee16aa014c61f0e22226c425889d10b619d4ae997192b960b3c0fc819506de12ac1614009848e0c641d485c30cae059c00480290ee6254c8a0805680530a3401680c725b253ec98e83e12906096c64a8a13076613b450740098b86195c05f824706320ea400480290ac6015c3b9802d1be202ec03b9341114e482c07f93af05020eba07fc5632682229c905865107c20ebc5038a292216441464b8083942a06ec29b83de80ef00b46f880bb1492284c1c88a2d2a560d1202bc0bf1332114c02b8a4914260e4451f83c10d7a0dcc9d786c523b1015e02b83b307f20ec435e83731161015e321861f01fd00a618c8029005a083c3b9402d851a07140c04029af1a43146f881ab1dde44f4b8340098632091c1d485c304b600241968773079e00a42c88583029a08fca5f40298b86002412d832d0ee619441e7824707c2449c32b80bf06320ea40af8255005211ac24b839d238e4afc230823904ee09f497582c105ba54ccbb988ad0f5e47d42c58d87005a0484a2e919d054606cc0dc81331d063fb473b8077008602ec83688c309bd00b66c3805b0a9e06b46af84a52c2a138c1108035106a1dc4099917508bd00a62e1800904b60cb43b98651079e091c1f083190752059c32b80bf0052049c1d78a29142a1b0c43a40298b86002412d832d0ee619441e7824707c2195c05f83190752057c2b1856d26820d1c45687af005204840dc80bb075e21d450a40298b86002412d832d0ee6158c9a088ab105e091c15c8319075245c417a82dd0582162c2c3856d079e0f84893865704aa153c81d81ad1abe1104014802d01a63e4c9d4402d88ee48fc50a8a1909d2020c02b40298b1606b46af82210b0e153c220903b1b0e0ae412a802d085a585401481d501a602f423b94c508be4532014c0290a0905366f6818d029906be31f860f068e06bc39388a724164ebc1d983f9078a0b6c1b98206835f284c1c89315170500be19a81ed048e4884017847a80cf402c74c8ed1037e019cb6e8fa2832708bc8d74177a02210fc3b888351b460a44626817724b2138c3d6882b08da06d44bb84a682fb36847b882931f0105de3b89259106a02ec2718d911896364c6d1846d08ea5bb205ec58707fa02f43b98e991b0e0c3c2c18ed1201605dc8c38f6f1ed605f46c98e5d0176235492c4177a016160c768858707fa02f43b98563061e085c9a088a7241622ac41787d9079e19440d7817703263e1c02d92eb06b2466a0bbc3fd017a1dcc46a84271186443ca5b80bb06fe05dc30085ff030a0a942d984a683273a646c39249022e064c0e483971af6169c6b041c99d32357c2d390168327361c9248fe1032506be2c382c7053208420bed00b0b063b442c383fd017a1dcc2b1830f042e4d0445687af1d32361c8c390cf1eea3dac0d7856f02f906be74c819d1b421ba41eb8187830e4de20bec3cf036a05f405d86c3145106a68d1842b00e239120d3c05b032640d446141939b0e1dc49248835206e36e405d84e082fb361c7b78b19118649620bbcdc51ba601dc7ba416d8092141207ecc252af102c69e08187120a240434c890e815b0b2c28240a980921674a868553240501262b685830a92153405880fd02da02a402482f903fa0e6430b81c90b524f8c0f688c70a1102a605880fd0112154c0b69149273616142a685490b0615b405680d901525b4c31e8401003213fcabe824102ca0e7c00e84b703ca093a058c5850b06452412a81770aa6530c05896ad02fa4b2c0ff93f282fb3f4c256978108ee213c92541778b0a160c0bb80d929ea3c5a0bbc5830b0a156c8f984690ada45240c480c6816305b42c2854d0a9615242c1856d0ae245242a994c302ee05f422b92cb257656ac0d28d831a8e3bf48b0819302f602c46cf41a580de57e4193417da9863f4c06c839707b20bbc121800d01e619bc00c8fe504060464181417780920ae419d82f903fa185c965830282db16142c19149273603f413e94c31026052642b843b020a5394ad140ada2924e6c2c1858501fa530c7e980890a9602b4074800d0cde3f941e986df2f1103f68a4939b0b0a160c78b94f501f904beb418240821b3f14a8f40c3a73649d494f40b1872e090204bcdd7004741440d2400f8046003c7ad816d2d5e0afc010814b044e025c8fa950c812f04bc04b80b1035638440be8cb4816335440be8c84812f37740d58edc812b367c0fe401b8186052470181a91e01003e011931f02da0afc00d80950162043404b9149020651748b791752812041493a81771da2069c0398701001e38c48db95811dda06bc0fb821f05764eec10984d7006a000423e91a0821b0434011816d057e006c0588553012a4524081945d22de45d467c826b06c60ac49c8410d804605b415f801b0162025419791750206) (ReplayFast.packedGroup 6 0x5940b38247057245c416e8553044645d403693a9279e0fda01fc2551aa251748b78ed100ce37246dc8ddb0256378201bc02100ae162c8a4800907a20eec32b8037016a4ee401f40378632091c1d3802100ae160c2c3858b0ada158c2e1801d0572452400483d10776195c12a805928ba0e146b5855b0c2a00dc17e8271046602ac7688d6119a200fc821809b05363b347e880431b4e08c40ce95d924b233243be80b908ee029201bc55b080a51746bd8d871ad60b7409a936906aa119c7688d612a6e087cb0a806125fe42ec6b384e3006e48ba030d45d2a6e58546bd8d871ad60e142d486b906fe0d740968061231202c414a807b052605f46c7803502ed0186b0a8d69037e10cc22291ed0abe250202bc557229200241e886572596025402b83bb00c2517425740958042195c0a24093821e068203cc10f00b3008400483bb0262018402b85830a09015e00e800921ca15542ab80e90c2a0e5c017403f80c21214a2e8d3901360a0a014c2b9048e0e5c8b8966105e10086000914900120f4432b843b0052567c9b58159004205440a5803f0b12047c9348f4b04fa09dc90a80571e623a8c7a78f2500f238aa02bc17304bd00fe32b80090876155a014d6fd0e91007612d914900120f441dd85c30632195c12380570ac615b404983a700525bf43a480bf0ee6016400e91c7001a09c40d740298126096c00483d10776170c32b849b001a007489d803e803b081405f8773003a0b6c01440938012096c03ec3970001015e02b855680b302fc3b980a301be54ac023405784b6452400483d1072e4b2c0b280570b32024c75e40578936016201fc02102a201b424193a9072e4362014c4ed076500765248a132a560e42004d149003a0a340048319048e0ea42e1865700520f3c11f807d200a00fc0dd96af2b3e42c400881592e0e015c1b18f67289a2efc5988917041241cc2c58152807f195c2e180090632007414682d1048e449c1d48029047e01f480283cf007e07c40a6846f16625174151827d20e500fe32b8247224e0c641d4815f0012007414682d100520f3c2e1823f00fa401404a825b05724d0445687af04aa154c2c3858322e2059c13381350582361c01f80991bd6115481d8db501760a8c48b8e73166100fe0af8057036206cc01f8fb31ef63ee44a2813b26cd02661e7825502f205ec04c8d530a9e357c0d680d322de110413e81a901221294b0a8035028502660bc83cf02be0484a2e82a30372494c7388e531cb6010c5df8bc5128a14e40a1409590264cbca2e90c302f239e203ec657048e0c641d4801d00520f3c2e18009047e06fc02b8651051a057c03e959f2162004401097071ece04cc1b18367039e0824360965327d2229c45682cf05b60b5c3d087af091a0264a86817f030647d411c803300ee162c85c81b522ba42ca03ec31907520f3c11f81bf00ae1944146815f03ce3eec12d82511f6a594c9f49285115a0b3c149836f0f5e3db403b81b31cf604842a9944d026a245c1df40778ad20282014c23f003a002418c82470752170c32b802906a20d2c0df83c300ad00a600e8009048e0c641d485c30cae00a40df83c300ae30745a889351006482c27792f117dd015e18c828d05a202ec6cc8df12b3e42c4b83858b0b265134215802a80530c6400e828d05a2091c1d4865700ae00a4b57845480af170c004855f042900a632b85c30632091c1d48009003a0a341688bc9017640144ab89591676449c12a96671c06355412d85870b06162c2a98111038637fc6d18c7b207604d41339381087e09f4151821d23da370200ec01d0012195c123802900ae01dc20c841b071e23641f0407780ae007401482470cae07ac03b8ae907c21b0c2604077803a015c0148247078e0f840e5828080af007401480090632091c1d4815f0cae01dc02b807d012a0f1c0df829f0f621da40d984bb2a4d01f602b8009003a195c014807703d62b8c574856b2f421b0c2af973715c20b048e340578012007432b802900ee0c6416882470752170c02b807d15c62ba42b597a10abe4fba03ec07d012b15a42b5823f15f901f61e381bf02be095414f87a90f621da40da81b32a4e0fa4067812106de087c167836305d2245c3ee848d013205fc0ef84a51ffe162c80140778832106c1bc86af071d015e57f81cb00ae106420d88d9071d015e0f5861f25be015c7f4807c80af172c44a91030c3e0f1c94696b909da303a014c20f0052195c2e1856f0ac607ac4cc84530c3e304cb9b92df1fd21b241e38bd6805326640048319048e0ea40af91270b86195c01485630ada10a4229856f18261c9c455885b00ae0e041c983952cf60d9202bc25b037e0f1c9f4932f059e16240f08094805300a44a99676805300242e1865708a6266412d8029072a0fc41e3856b218900a66098029060a0e041c986bd0ad630f42e788ab11520cac42d884b28760d92014c3c711b2431411f8114803b002412383190752170c32b816502ce00745668aed06e22c841b981bf00520ae41f082d1160e015c2b69171161e0b0458b8413111a173403b858b25e20b5457d855f08a901de03b959f2e0e12a203bc0f105463e6a02bc01d0b86091c32b802907c22c1c02b8567047e2c3a02bd1b10632007412386570b86002401483e105a22c845768acd06e60dc48e38afb0abe006c840903d2906)))) (q (q (ReplayFast.packedGroup 6 0xb43c086b70a02046c2c3803d07b20b641ae8299042245cc2ad85a9063e0c8201ec071002a0c3c2c5802d0b0e4524004808d01e600f41e892ca807b452400a82bd0236156c19080410c221854202833d1d6a0ab4127402d801e45d400482970081006600a8021000e007c18782170b16161c251804d0012023400c9175005900660108007003e00f400c831b03e60efa026c3d905b208b2016c2971a29007e18782170946048c00a858b0ada01d4039806d08ae00b428294e7003e05740078009011a0a5c68a82251dda154c1cf86e9026a346a016c01500da115c039807500aa4a7c9d48c8d003e04740078009052e0132003c021002a15b48a4802d000e167402582372572204c030d4e70a09001e030950d002a15b4b83914900421624084805d005a128c02885050a020544975956d082207f4006826d00ee00248ca85a9003a001c7f9900709520f6c5e496a51a6101de08585a90919018600a805d005a15b4105806121b900b600a802d0b1201dc03e855b09060f8c056c1512ad901f603e8077005a00542c484a32a1a031416590d880fb00b400a8589094603b41f1855b018a000203bc02d002a1624010856d048201f42ad80ad01da0f8a02ec01501c2115a016c107004200542b691490b3a00b4120800900fa078c0208f1706be0972016c02f0aa659848c696ad072e003c67c833d089a0efa010c54b002a16042c285830ada452401682d90042036402592bb085d012e105802f0481008600a85830b0200b4239802100f600e42ad403b8236463201cc43d000100b600a85810b0a160c8a484a3004e0f8c015802101b100ae8a492cb0ab5008600a85830b02128c2c2802100a1009e8d2805101b2008604c8001018a3c5a00eca89010e0c7200dd78126a236ea00ac01d004215542ab804b004e164409889b32d5e08fc2aa8069003a00848fa95450946155c0258027061e11a409890b102020b2c0769149084a543430a86112e0e3d74130803b03de56fc127835d03f20d4c00d8015007200ac0168772807308044e883db200a04dc4e7846504b236ba015c02b079e0f1c571402b898a0d2a00ac02b002a017401c8a2c80bb1734192970300ee2f0421a8c0f06022a6a025c58f2eb2141200ec01d0096152c4d9404b8aae007401085550a96141413080ef0a661844b5786f303de16b200ec021003a003c12d810b293a00960f0925c803b47d400e80210012123c2e185572e0e452404a825b05420094006804b07a2295c2188479081e073452a404b8012123c12d949d03c2017200ec0212e560254b9592bf03a24524b508171017e012c00e4095801e002412d829c80a302540074021847e00848a4855727364aec2aa8051025e003c1db81f52bbd01462ab914902ea008605e8021017a499c6c5843d072e014413e8148818b10f41cb847307b101466c5931f048235240828050817b539c2ab94bf0a09017677e805d1b3d02e61288569036a45fc39540b18012003c02485050b3a0cf40f093cc815f045c0e0837d017e0eac04340ab897e021a052c3f101760e3a051c515036d00be07d813f23e50086017802080f71844029807a8143021c1ee4099829e5cac1af94f6812b002414e4083a7ee003a03dd2ab07c501e612d881280cf5c1c030958729ea486c1d240618296071c07397070902090202cc4cf10ca3aba017c19b005d015e6b680d6806f354c804402f831a35940cc8eac804304346f6401d8146011c1be8a208013452400483d10776170c010802f006e085ca1182af1616229c905801d141e0ecc885913b140900762e180370042085c017942300120eec1e89149055e2c2c45787691152212c1a38657017e007402b83f906e65b241f285cd059e155c2ad85870809015e00483d100421dcc8a48657017e170c017803728460d1c10b83bb055e2c2c453920b00ae02ec455882f0fb2194400e81eb25da4c6c43a86010bfe4c6433384a701ba10cc27188330f8a158202bca29075e442c9788a14806f00241e880210ee6170c32b80bf003a45241dd8037017628b451483af140e1944361938910ea325c1b9808307cd00de18c8247005e0e9c0108657017e00748a4800907a20e2402b96fd006e520c1a680c4806f0c6412383a707a20e2401b8909018d00de01b8d8c80af02fcacf936b1b1a00dc0a89759007f55b41f1855a806f0954a298d571b6203e413e8271192241bc00697050ef2058a017c009072e000432b8145001245241e892cb072e008400e8657005e5174a04916f22ea01cc0368037007e15542cb90e504924c5a01fc2b9048e45c42a982f505820b741119067017900de75e859d07be00a2017c009072e000400e82b9048e00bc17a824905fa45c42438596805f00241e880210ee6170c10b865102ce05948a492cb072e057c32b801d05720eec1238287005e0cd430a82c105e60b7448b87f503520abcbb988ad0f5e00dc01f819302da165a01fcdb3201600fc0909571036606e40d380bb1fc2281a01fc0bd24cd00de09980af26a2383a010c01d0572452400483d10b86195c1238255004201e402b85630ada162c2c38583006e0e5c965816722e2154c17a82c105ba53b41118d870352245c6d9805b007e016473680610442019c11481bd0161019e03082931c9d01866128e5480b3195c004801d0042015c2c18037072e) (ReplayFast.packedGroup 6 0x2ec43128bc5140e0234282855f013e539c8ea9344805b18941e693450abe281a010c00b000e00542b6830f04a2158cb2188a7241600840c584ef05da5bcc5b14021802a001c2b6830f04a2590c453920b0c9e0064005856300120074ad7864f0ac6007e7f48a0e803b56bc4348fe9002500660058007002a15b418782510b06162c2b19149078e1cac453920b00320074004808703f61d7c15985050a02539c975801f037e13bc05383d115ed007e3b9829906e900761e3872b114e482c00e4019802a158c003856d061e09441e3872b114e482c00580190012007606083c709de2d8c1764019802a158c003856d061e09441e3872b114e482c005914903f621a45f5855f1451002e00a830f000e158c8a4800b05fe0e041f892c31156229c3e8912100320de400e840700120b4cb0083ae803b58ec1d74019a292002c1c08007002a158c18783f1258622a4425856d07fe09442c185870032101c00e82d325ea0eba00ec2d90572090c24f91710b9a1414b6483fb2aaa11fa00cd1490702005418783c70ada0ffc1e8837526b60bdca32815f075e06fc05a80b88017001c00a856d061e09442c385632292193cb2188ab105e0074005841f08b6129c2068445003243fc20d40198582193c41784a7081a1f641e780190012108411d8f11059e0dfa00cc3832ede2242005c015000e15b4187800b0ebe006422c845b0ab613a4172815f001226a41764019800e0054005875f003a00642b6830f04a2590c454884b115620bc3278563094e103400f800905be104c16682c100425274183402199e21734065401f800e193c00a85630ada0c3c1289643115620bc00e84a7081a002c14688a72242160c2c584a307b20f1c282818b29ce06fcb1d80a707d9002e00a8007078e007400c856d061e0944b2188af0ed2229c89088a90fd222ac417864f0ac6452400f802d094e00840058333086e194ca4e81dd01ee1062005c0150ada0c3c00f80070c9e158c1289643115620bc00e88a722420f1c01684a70042103400c88a91096216c2c1858722920b6400583ed0ca60b7c87f824b0486127c1b585cd0b721414b6481f906165214142400b802a15b4187801f000e193c2b182512c8622ac417801d114e44841e3802d094e00842c1858b0b0e452420683c72c8622b43d7850529ce002a010c40d09d20bec2098020805b116422d855b05f60bb40af833b10da0b9200fc015000e0f1c00e80190ada0c3c1289643115620bc32785830b16161c2b1914900121414280808d29ce4bac00f84a708b2116c2ad84e9075a057c0df80b8803f193cb2188ab105e22b43d783c7003e00b4274841507720b7c26a81bf013e06dc9f48a7319ce087c9c1402d878e590c45687af0826002c010d0ff05cd002e209800b037e43fc1d8400b836e265c28a800a803f105c17d82e30ee6116c04f81bf094e028c673401d802a001c2b68583003a008400f8061002a06fc0cb80bb0b16161c2b6802d0ee60f440c5402d816a01642a7401f802a15b48a4801e804300748a480150ada161c2c1801f0a0a539c05d841b083e064405a80211de235a477984770aa632ec19d808c804302ec20d90ff0889007600a856d0b06162c2c39149003a3f2c24c8fc1003f4bac280401d802a02ec05a856d061e160c2c585872292128c00e841b05b2007c28092eb0042002419d824b065a41c403440218766107c210808d013e339424c8ce2803b005400c80070ada0c3c12896431156216c00a83c70b06162c1878563003a003c004829700823e7453981130aa60e7c09a401d802a02ec05b8043016a160c2c585870ada4524282850129ce4bac7578781293a53947c886e9003a105444c8184803b53947c883771da246248cf949d29ca0d747c886e906ee226407a841d05fa0b740a083d12ce60eda00cc015000e15b418782512c8622ac417864f0b06162c2b1914907e60e5422d83c7003a128425380b5014a0b6400c850529ce007c08d850125d63f0c7d7828f08ee1e042a9917319c60d7415b8118803f114c007401980320e5200ed149002a15b40038587061e162c2c1825107e60e5400e82b3081a112428a801f21fe029200fc015072a0f1cb2188ad0f5e158c00c81b6803b007400c8fd4803b002c00cc1bf07f1002e7e5847708e2339c7de939b25d65ba2003c007061e00542c580210ada007c28294e7005a046c00582f505ee0bf4029801922e6156c234810080334a7c2a98489012d002e01080070a0a006400f830f042e128c00a858b0b0e15b4a73802d003a00f422b8455253e357c02293a907b6002ca628090807b00542b691490a024bac08d832329ce128c064804d273600f42a992cb0e020a34aa8833b298a0cf476880552d4a011468282eb1a1901560df96f92052391c11893831c6501165de855f06a100f61058d1508a20f2200ec0150ada4524187858b003e00b428092eb0236539c10b8587094600f4026939b003a082c2ad83211c420edc308861903da0c540ea81d8803b0c3c10b80150b1645249cd8cff0ada539c25181230b0e154c9658701051a0934aa8833b026a531419e801d193a3b447bb8d1f213e05ec0df80451a4a255c4a5404d81e64a7caad8657018500f600a856d29ce452422b84550a9e4a7c9d480d308ee05ec7578bee80330084003801f0a0a006400a84a3061e)) (q (ReplayFast.packedGroup 6 0x3347769069044a1ba40c3400dac2a117c0028297087a0e6c12e845d027a015c01b8d5f0a9e04d4971833706a646140198fe72465001e000800902ca154c0018005000e0a5c21e800d0b3a52c4007918d02ce556ca2d944f07aa007c09e400f800a01e4a2d918c801b000409440078002001406a957d0003001400480030ada003c00093d72292154c14b843d06720c8ca4e801b216248942c2903302a255b42159615000e078400684a8800f113c003401b852e527419e843d27ae45240b3859d2f3a0554adf80f0801f001412d800b054e102c2484009802a000c00792750012004612d8018801300141db801b00120052007c00f000a0edc00a914900fe040c004c58b02150016002801100520024007972b00420a8c9eb933c8043008c00880290012001400d8023002200a40048015000645242a98021000a096c00582b9067612f400c965f0792030c1fa903a80470054002822680430014ae18082802300140089361010500460029223000a00442ab83c907b25e8c7994011a29200149ad800f0022155cb9580211a2a552c2c585890456078486c80ad125100869cd935b001e001401080e904e609ec75c833f0552241a010d39b0042408499b4021af0e4d6c010902120e100869ad803080234d6c0078243000a092c1de82d9002212cca42835d00d20cea008c24307c10016014800504b600441218020802300a4002825b0022155c251858b0b0e15b400483d907921d9ca73929f27720062008c029000a096c15c8009001e128c0038015000645242358497073a09bc1aa84612cbe0d5c2c585830f0212f413b827d232249d44be82dd0a9e40ec1e480cd1abe09fc013845f25c6585475794cf044255da002c029004a001400880090946003c03283d9002a000c8a4859d25960362008c0090946003c03283d92e564c7c0088067002a000c3c086df041a0d8c8b395fd01ce008a002c0250052002400785570ada128c01780670b1211cc1ec802d000a3a4a012c025005600a40048031801e01a42ad402d87b20f2486e95691a7d009601580290012003c36f8025005d00ae0148009002a003c3c080030dbe02c2014c4b924f6003a013c033006a38b472581971a9d008e15c8411227d007649481fc801b00340688efd1b3e351c02d81390062519a00dd6ad24ea55f200bd1f12922008a009c23f0482005c9788012802f08fc12080170b860e4493d8028802f08fc12080170002006c1cb801d07560624040401d802e08fc12085c3003a284c000801b072e01449ad87730a9612d200dc23f04820c6411f82410b860074509802b002e006c05f805107464ebc2a5889d096a216c3b986d51332499451f85cd0c82051a00dc23f0482170c155801d1426005c9808081003602ac12682e1075200341359351010a204c0718456803b00749788026805708fc12085c3146e282400ec017003900a61d984c30012045a013d149008d005e12d84b9001e005c00483190a96055a00bc027017e00ac1be80290ee64ebc44e88510fa21c244dc82970f2e23dcbab80170b9a076c04e95e9140900ae0c78094805310240074027801e170c261839080430fbc005401f8b3a07f40ad81d324d500760578000803702844dc40038b0e162400d801d003e463404480eb22be0e5cad2800f062e000c1a78342803f15b400d801d072e5694a90800f0ae2161ca8485810b124f5ca629275067a007c01084ad251e0b3c7689615006205ec7238fdb226a5c4c7e440218b1222fa00fd509095a5e042a9817b072e003448a8279087900762c380008037161ca84858900364f5c409401b8b02587c2c385892319006621c800a800f005400385850026002c00790390a0a042c85881512626046c15c82f9048a44fa003c0190026002c00380150ada062c017801b2cc202a4046401b89465ab48c69311102611441ec40198026002c00380150ada45249cd807b00ba156c047818b001e00ec0b440138026002c003801b003e141400c805d05960f1c1e780ed0796106a00dc0010a9600542c28051003a0e5c04c855b00f6006a00ec0150b0216142b691490096036495d801d03f9006600980150016001c2b685632292007c0dd85890212094439588ad0f5e141416580ed00a210441f181fd0ab614040af92eb0b5206d40108397003221ac1ff402186261c7c1d0401f802a002c2b6859d046e115c030801500163c5c40980290071004e00580070026041c0008015078e15b42b1825100121cac04388a9114e0c04313883d24160acc38881d70d4e006429b85850b021474090801b08ae007407181fc8037036c06c4019802a15b48a485050a02539c08e92eb02a60e5c2ad86110c2a01ec78b956d0651004e00580152292128c00c85850b02152c2a6801303fa013c0134013800e00542b680190a9609442a48581009215342c285370016158c8a485cd0036007406c83bb0e5622a442597a50026283a00ec549002a16042a6807b046a00ac16c842e80371734ad7870b18f21c5c00d82b317722f14542939b046a473422d864f1a860034453825722190066005801901ca1c0a00cc0150016001c2b6856304a2002400c864f2c86229c905801d001256bc00f4019801245245d88a7d140e0234345400b800e00542b6856322920c3c2c58583001600640108bc5176200b45b8800914fa) (q (ReplayFast.packedGroup 4 0x55b400e8009293a0f4a004c0010aae001c2c58589000600140a8803e800b00042ab80070b12162c0028009023e4db407391672b46022c92a85a9175207f2004c3112bfa15e41a0935b076d001e00080070e9200042ab8007000a386c1db829700120d2470f935b1106067c3d28d21043e516c0b780cf0ada096c2c185871c4a002c0d1876706be53dc03680b322aa11ac2218e870bba1ba40b5400ba292155c2c38e25000a386c1db82970692160c71e8e1f26b6220c0cf87a51a42087ca2d816f019e0c8c2b6921b0416002c1ad846b08c20a9c231849d026a024c02d84e3106a1fb41bd81bf1c5e0a4c1144009800a00042ab80071c360a5c18883231106516c0b782691c1605cc0bc8e8d0012096c2c1858700be3c647129385087e124c131878d259a2084270806b092a14f46b340078002155c2b6800529ce001c1db8d1528b60492003c001000a001ca2d91f30002155c002800728b64d6ca978010800f000400296a7000d0026000802e800f00042ab856d29ce09a404d82830536067479080010aae096c2c380188003000400a4003800a0a72000c56d00060024002855302ce4524000800704b6002c2c1858b003211ac1ea82a7201a516ca27846300de01b4064935108be585400680fd002e018c1cf807f071604d41c382c11cda) (ReplayFast.packedGroup 0 0x4c01480010aae001c2c58589000600140a89313038e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33192 : (runProg 6 (evenMask 217) (s33192,get4 s33192 0) p33192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5963 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h64 h78 h79 h91 h96 h106 h109 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u112 (R u109 (R u106 Z2375 106) 109) 112)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33192 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z7537,(R u1 Z4 1)⟩,⟨(R Z942 u27 27),(R Z4824 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 Z1743 106),Z5703,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2725 53),(R Z7030 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3841,(R Z7727 u110 110),(R u1 Z181 1)⟩,⟨Z1123,(R Z5122 u96 96),Z1123,Z1123⟩,⟨Z1951,Z6716,Z1951,Z1951⟩,⟨Z2893,(R Z7162 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z401 1),Z4189,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1232 u96 96),Z5264,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z6823,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,⟨(R Z3100 u122 122),(R Z7287 u110 110),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R Z675 u30 30),Z4541,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u91 Z1422 91),Z5523,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2485 112),Z6923,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3378,Z7429,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7601 u110 110),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4848 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1803,Z5809,Z1803,Z1803⟩,⟨(R u53 Z2756 53),(R Z7058 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z249,Z3879,(R (R Z7758 u30 30) u64 64),Z249⟩,⟨Z1153,Z5147,Z1153,Z1153⟩,⟨Z1998,Z6742,Z1998,Z1998⟩,⟨Z2911,Z7185,Z2911,Z2911⟩⟩,⟨⟨Z493,Z4303,Z493,Z493⟩,⟨(R u121 Z1280 121),Z5311,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,(R Z6852 u110 110),Z2222,Z2222⟩,⟨(R (R Z3208 u110 110) u125 125),(R Z7306 u64 64),(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨(R u15 Z718 15),Z4708,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1495 u125 125),Z5577,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6941,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3452,(R Z7447 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R (R Z7651 u30 30) u64 64),Z88⟩,⟨(R u53 Z1038 53),(R Z4898 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),Z5872,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),Z7079,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4004 u78 78),(R Z7792 u110 110),(R Z329 u79 79)⟩,⟨Z1175,Z5196,Z1175,Z1175⟩,⟨Z2022,(R Z6760 u110 110),Z2022,Z2022⟩,⟨Z2999,Z7206,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),(R Z4421 u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1337 u122 122),Z5359,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6879 u110 110),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3260 u125 125),(R Z7369 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4763 u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1557,(R Z5603 u96 96),Z1557,Z1557⟩,⟨Z2649,(R Z6978 u110 110),Z2649,Z2649⟩,⟨Z3495,Z7469,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R Z7687 u64 64),(R u4 Z157 4)⟩,⟨(R Z1101 u30 30),Z5076,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z6489 u64 64),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2845 117),Z7126,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4045 u78 78),(R Z7826 u64 64),(R u68 Z365 68)⟩,⟨Z1197,(R Z5235 u96 96),Z1197,Z1197⟩,⟨(R Z2055 u48 48),Z6784,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7256 u30 30) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z602 15),Z4480,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u91 Z1387 91),Z5411,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2370 u42 42) u45 45) u48 48),Z6906,(R (R (R Z2370 u42 42) u45 45) u48 48),(R (R (R Z2370 u42 42) u45 45) u48 48)⟩,⟨Z3331,Z7402,Z3331,Z3331⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4786 u78 78) u96 96),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1623,(R Z5649 u96 96),Z1623,Z1623⟩,⟨(R u114 Z2694 114),(R Z6999 u30 30),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3548,(R (R Z7485 u64 64) u110 110),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7562 u110 110),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),(R (R Z4829 u78 78) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z5721,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u53 Z2732 53),(R Z7036 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3860,(R Z7733 u30 30),(R u65 Z206 65)⟩,⟨Z1127,(R Z5126 u96 96),Z1127,Z1127⟩,⟨Z1963,Z6724,Z1963,Z1963⟩,⟨Z2897,(R (R Z7169 u64 64) u110 110),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z424 65),Z4233,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5281,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z6828 u64 64),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7294,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4601,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1447,Z5530,Z1447,Z1447⟩,⟨(R u112 Z2489 112),(R Z6928 u110 110),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3413,(R Z7433 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,Z7638,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4856 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,Z5813,Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z7065,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z270,Z3883,(R (R (R Z7765 u30 30) u64 64) u110 110),Z270⟩,⟨Z1157,Z5164,Z1157,Z1157⟩,⟨Z2004,Z6748,Z2004,Z2004⟩,⟨(R u57 Z2918 57),Z7191,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4311,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1311 u30 30),Z5335,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2233,(R Z6859 u110 110),Z2233,Z2233⟩,⟨(R Z3233 u64 64),(R Z7333 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4721,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1499 u125 125),Z5581,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u114 Z2602 114),(R Z6945 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3458,(R Z7451 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3732,Z7657,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4902 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),Z5993,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z7085 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,(R Z4016 u78 78),Z7803,Z334⟩,⟨Z1179,Z5205,Z1179,Z1179⟩,⟨Z2026,Z6764,Z2026,Z2026⟩,⟨(R u57 Z3010 57),Z7236,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4436 u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1370 91),Z5368,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6884,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3295,(R Z7384 u110 110),Z3295,Z3295⟩⟩,⟨⟨Z811,(R Z4767 u78 78),Z811,Z811⟩,⟨(R u15 Z1567 15),(R Z5607 u96 96),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2662 u113 113),(R Z6982 u30 30),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3505,(R Z7473 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3805,(R Z7695 u30 30),(R u68 Z162 68)⟩,⟨Z1105,Z5086,Z1105,Z1105⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6537 u30 30),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2857,(R (R Z7133 u30 30) u110 110),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z372 68),Z4136,Z7835,(R u68 Z372 68)⟩,⟨Z1205,(R Z5244 u96 96),Z1205,Z1205⟩,⟨(R u112 Z2064 112),(R Z6789 u110 110),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3072,(R Z7261 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4500,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1391 91),Z5415,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u15 Z2420 15),Z6910,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3339,Z7411,Z3339,Z3339⟩⟩,⟨⟨(R u114 Z894 114),(R Z4794 u78 78),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5654,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u114 Z2703 114),Z7004,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3566,(R Z7502 u30 30),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7576,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z4836 u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1776,Z5745,Z1776,Z1776⟩,⟨(R u117 Z2740 117),(R Z7043 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R Z7738 u30 30),(R u65 Z213 65)⟩,⟨Z1134,Z5134,Z1134,Z1134⟩,⟨(R Z1975 u110 110),(R Z6730 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2902,Z7176,Z2902,Z2902⟩⟩,⟨⟨Z452,Z4252,Z452,Z452⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5303,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2194,(R Z6838 u64 64),Z2194,Z2194⟩,⟨(R (R Z3180 u30 30) u64 64),Z7298,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4613,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1473,Z5539,Z1473,Z1473⟩,⟨(R u112 Z2499 112),Z6933,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3420,Z7438,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,(R Z7643 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4872 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),Z5864,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2783 117),Z7070,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3980 u78 78),Z7779,(R Z279 u78 78)⟩,⟨Z1162,Z5186,Z1162,Z1162⟩,⟨Z2010,Z6752,Z2010,Z2010⟩,⟨(R u57 Z2927 57),Z7195,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4405,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1317,(R Z5341 u96 96),Z1317,Z1317⟩,⟨(R Z2238 u105 105),(R Z6868 u64 64),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3243,(R Z7352 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1544,(R Z5587 u96 96),Z1544,Z1544⟩,⟨Z2613,(R Z6958 u64 64),Z2613,Z2613⟩,⟨Z3467,Z7455,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3749,Z7667,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5060 u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),(R Z6129 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),(R Z7108 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4033 u78 78),Z7810,(R u4 Z341 4)⟩,⟨Z1184,Z5223,Z1184,Z1184⟩,⟨Z2031,Z6774,Z2031,Z2031⟩,⟨(R u121 Z3027 121),Z7243,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4457 u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1375 91),Z5372,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 Z2287 112),(R Z6891 u30 30),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 Z3302 112),(R Z7392 u110 110),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4772 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1590 91),(R Z5623 u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2672,Z6989,Z2672,Z2672⟩,⟨Z3531,Z7477,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3827,(R Z7701 u110 110),(R u68 Z170 68)⟩,⟨Z1113,Z5106,Z1113,Z1113⟩,⟨Z1935,(R (R Z6553 u30 30) u110 110),Z1935,Z1935⟩,⟨(R Z2880 u64 64),Z7140,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4153,(R Z7848 u64 64),(R u68 Z379 68)⟩,⟨Z1211,Z5249,Z1211,Z1211⟩,⟨Z2068,Z6799,Z2068,Z2068⟩,⟨(R Z3078 u64 64),Z7272,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z657,Z4505,Z657,Z657⟩,⟨Z1405,(R Z5510 u96 96),Z1405,Z1405⟩,⟨(R u112 (R u109 Z2430 109) 112),Z6914,(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,⟨Z3353,Z7418,Z3353,Z3353⟩⟩,⟨⟨(R u114 Z903 114),(R Z4798 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1680,Z5675,Z1680,Z1680⟩,⟨(R u114 Z2707 114),(R Z7008 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩,⟨Z3586,(R Z7512 u30 30),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7586,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4844 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,Z5749,Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R Z7052 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z3875,(R (R Z7750 u30 30) u110 110),Z228⟩,⟨Z1141,Z5139,Z1141,Z1141⟩,⟨Z1984,Z6736,Z1984,Z1984⟩,⟨Z2907,Z7180,Z2907,Z2907⟩⟩,⟨⟨(R Z466 u42 42),Z4295,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5307,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,(R Z6845 u30 30),Z2207,Z2207⟩,⟨Z3199,Z7302,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z714 15),Z4697,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1479,Z5555,Z1479,Z1479⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6937,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3428,Z7442,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3694,(R Z7647 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z4894 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1831 4),Z5868,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2787 117),Z7075,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z296 15),(R Z3988 u78 78),(R Z7786 u64 64),(R u15 Z296 15)⟩,⟨Z1166,Z5191,Z1166,Z1166⟩,⟨Z2016,Z6756,Z2016,Z2016⟩,⟨(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),Z7199,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),Z4411,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1326,(R Z5350 u96 96),Z1326,Z1326⟩,⟨Z2250,(R Z6874 u110 110),Z2250,Z2250⟩,⟨Z3247,(R (R Z7361 u30 30) u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4755 u78 78) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5595 u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2635,(R Z6972 u30 30),Z2635,Z2635⟩,⟨Z3472,Z7459,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R Z7677 u64 64),(R u4 Z153 4)⟩,⟨Z1088,Z5070,Z1088,Z1088⟩,⟨Z1871,(R Z6361 u30 30),Z1871,Z1871⟩,⟨(R u117 Z2835 117),(R Z7118 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4040 u78 78),(R Z7819 u110 110),(R u4 Z351 4)⟩,⟨Z1190,Z5231,Z1190,Z1190⟩,⟨Z2042,Z6779,Z2042,Z2042⟩,⟨(R u121 Z3037 121),(R Z7251 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4467 u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1381 91),Z5388,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6901,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3317,(R Z7397 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z859 u113 113),(R Z4780 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5645 u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2684,(R Z6995 u30 30),Z2684,Z2684⟩,⟨Z3540,Z7481,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3831,Z7712,(R u68 Z174 68)⟩,⟨Z1117,Z5114,Z1117,Z1117⟩,⟨Z1942,(R (R Z6697 u64 64) u110 110),Z1942,Z1942⟩,⟨(R Z2885 u64 64),(R Z7144 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4177,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1221,Z5256,Z1221,Z1221⟩,⟨(R u112 Z2073 112),(R Z6814 u110 110),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3087,Z7278,Z3087,Z3087⟩⟩,⟨⟨Z665,Z4520,Z665,Z665⟩,⟨Z1413,(R Z5518 u96 96),Z1413,Z1413⟩,⟨(R u109 Z2438 109),Z6919,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3372,(R Z7424 u30 30),Z3372,Z3372⟩⟩,⟨⟨Z917,(R Z4817 u78 78),Z917,Z917⟩,⟨Z1712,Z5679,Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z7022,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3594,(R (R Z7530 u30 30) u64 64),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z7538 u64 64),(R u1 Z5 1)⟩,⟨(R u91 Z948 91),(R Z4825 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u114 Z1744 114),Z5704,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2726 53),(R Z7031 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3854,(R Z7728 u110 110),(R u1 Z182 1)⟩,⟨Z1124,(R Z5123 u96 96),Z1124,Z1124⟩,⟨Z1954,Z6719,Z1954,Z1954⟩,⟨Z2894,(R Z7163 u110 110),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z415 65),Z4191,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z5265,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z6824,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R Z3101 u122 122),(R (R Z7289 u64 64) u110 110),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z676 u30 30),Z4545,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u91 Z1423 91),Z5527,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2486 112),Z6924,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3380,(R Z7430 u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7633 u30 30),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4850 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1808,Z5810,Z1808,Z1808⟩,⟨(R u53 Z2757 53),Z7059,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z250,Z3880,(R (R Z7762 u30 30) u64 64),Z250⟩,⟨Z1154,Z5160,Z1154,Z1154⟩,⟨Z2000,(R Z6744 u110 110),Z2000,Z2000⟩,⟨(R u57 Z2914 57),(R Z7187 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4304,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1288,Z5312,Z1288,Z1288⟩,⟨Z2223,Z6853,Z2223,Z2223⟩,⟨(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z7316 u110 110),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨(R u15 Z719 15),Z4710,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1496 u125 125),Z5578,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6942 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3454,(R Z7448 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,Z7654,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4899 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),Z5961,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),Z7080,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z330,(R Z4005 u78 78),(R (R Z7793 u64 64) u110 110),Z330⟩,⟨Z1176,Z5197,Z1176,Z1176⟩,⟨Z2023,Z6761,Z2023,Z2023⟩,⟨(R u57 Z3000 57),(R Z7228 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4424 u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1338 u122 122),Z5360,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z6880 u64 64) u110 110),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3263 u125 125),(R Z7373 u110 110),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4764 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u15 Z1561 15),(R Z5604 u96 96),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨Z2658,Z6979,Z2658,Z2658⟩,⟨Z3496,(R Z7470 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3800,(R Z7688 u30 30),(R u4 Z158 4)⟩,⟨(R Z1102 u30 30),Z5083,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1907 117),(R Z6491 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),(R Z7127 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4047 u78 78),(R Z7827 u110 110),(R u68 Z366 68)⟩,⟨Z1200,(R Z5236 u96 96),Z1200,Z1200⟩,⟨(R Z2056 u48 48),Z6786,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3052,Z7258,Z3052,Z3052⟩⟩,⟨⟨(R Z624 u45 45),Z4493,(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R u91 Z1388 91),Z5412,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R Z6907 u30 30),Z2401,Z2401⟩,⟨Z3333,Z7404,Z3333,Z3333⟩⟩,⟨⟨(R Z888 u50 50),(R Z4787 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1627 u30 30),(R Z5650 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u114 Z2696 114),(R (R Z7000 u30 30) u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩,⟨Z3550,(R Z7487 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z7567,(R u1 Z11 1)⟩,⟨(R u91 Z961 91),(R (R Z4833 u78 78) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z5722,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u53 Z2735 53),Z7037,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3861,(R Z7735 u30 30),(R u65 Z207 65)⟩,⟨Z1128,Z5127,Z1128,Z1128⟩,⟨(R Z1971 u110 110),Z6725,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2898,(R Z7172 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z427 65),Z4245,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z5282,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,(R Z6829 u30 30),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7295,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4605,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1469 u30 30),Z5531,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2490 112),Z6929,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3415,(R Z7434 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,Z7640,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4857 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,Z5814,Z1816,Z1816⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7067 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3884,(R (R Z7767 u30 30) u64 64),(R Z275 u78 78)⟩,⟨Z1158,Z5183,Z1158,Z1158⟩,⟨Z2007,Z6749,Z2007,Z2007⟩,⟨(R u57 Z2920 57),(R Z7192 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z523,Z4373,Z523,Z523⟩,⟨(R Z1313 u30 30),Z5336,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2235,Z6860,Z2235,Z2235⟩,⟨(R Z3234 u64 64),(R Z7339 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4724,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1531,Z5582,Z1531,Z1531⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z6949 u30 30),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3460,(R (R Z7452 u30 30) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3743,Z7658,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4903 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),Z6041,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),Z7086,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4029 u78 78),Z7805,(R u4 Z335 4)⟩,⟨Z1180,Z5206,Z1180,Z1180⟩,⟨Z2027,Z6767,Z2027,Z2027⟩,⟨(R u57 Z3011 57),(R Z7237 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4449 u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1372 91),Z5369,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6885,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u112 Z3296 112),(R Z7387 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4768 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R Z5620 u96 96),Z1568,Z1568⟩,⟨(R Z2665 u113 113),Z6983,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3506,Z7474,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R (R Z7696 u30 30) u64 64),(R u68 Z163 68)⟩,⟨Z1107,Z5087,Z1107,Z1107⟩,⟨Z1924,(R Z6541 u30 30),Z1924,Z1924⟩,⟨Z2859,(R Z7134 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z373 68),Z4141,(R Z7837 u110 110),(R u68 Z373 68)⟩,⟨Z1207,(R Z5245 u96 96),Z1207,Z1207⟩,⟨(R u112 Z2065 112),Z6790,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3073 u64 64),Z7262,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z653,Z4501,Z653,Z653⟩,⟨(R u91 Z1392 91),Z5416,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u15 Z2421 15),Z6911,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3341,Z7412,Z3341,Z3341⟩⟩,⟨⟨Z895,(R Z4795 u78 78),Z895,Z895⟩,⟨(R (R Z1632 u30 30) u64 64),Z5660,(R (R Z1632 u30 30) u64 64),(R (R Z1632 u30 30) u64 64)⟩,⟨(R u114 Z2704 114),(R Z7005 u110 110),(R u114 Z2704 114),(R u114 Z2704 114)⟩,⟨Z3581,Z7503,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7577 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R (R Z4837 u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,Z5746,Z1782,Z1782⟩,⟨(R u117 Z2741 117),Z7044,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R Z7739 u30 30),(R u65 Z214 65)⟩,⟨Z1135,Z5135,Z1135,Z1135⟩,⟨(R Z1976 u110 110),Z6731,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2903,Z7177,Z2903,Z2903⟩⟩,⟨⟨Z461,Z4257,Z461,Z461⟩,⟨(R u121 Z1268 121),Z5304,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,(R Z6839 u30 30),Z2196,Z2196⟩,⟨(R (R Z3181 u30 30) u64 64),Z7299,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4616,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1474,Z5540,Z1474,Z1474⟩,⟨(R u112 Z2500 112),Z6934,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3422,Z7439,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,(R Z7644 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4873 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),Z5865,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7071,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3984 u78 78),(R Z7781 u64 64),(R Z280 u78 78)⟩,⟨Z1163,Z5187,Z1163,Z1163⟩,⟨Z2012,Z6753,Z2012,Z2012⟩,⟨(R u57 Z2928 57),Z7196,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,Z4406,Z546,Z546⟩,⟨Z1320,(R Z5347 u96 96),Z1320,Z1320⟩,⟨(R Z2239 u105 105),(R Z6870 u110 110),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3244,(R Z7353 u30 30),Z3244,Z3244⟩⟩,⟨⟨(R u15 Z728 15),(R Z4751 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5589 u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2623,Z6964,Z2623,Z2623⟩,⟨Z3469,Z7456,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3756,Z7670,(R u4 Z145 4)⟩,⟨Z1070,Z5061,Z1070,Z1070⟩,⟨(R u68 Z1862 68),(R Z6193 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),Z7109,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4036 u78 78),(R Z7812 u110 110),(R u4 Z345 4)⟩,⟨Z1185,Z5224,Z1185,Z1185⟩,⟨Z2033,(R Z6775 u110 110),Z2033,Z2033⟩,⟨(R u121 Z3028 121),Z7246,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4461 u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1376 91),Z5385,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u109 Z2336 109),Z6892,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u112 Z3304 112),(R Z7393 u110 110),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4773 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1592 91),(R Z5624 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2674,Z6990,Z2674,Z2674⟩,⟨Z3534,(R Z7478 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3828,Z7702,(R u68 Z171 68)⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨Z1937,(R Z6557 u30 30),Z1937,Z1937⟩,⟨(R Z2881 u64 64),(R Z7141 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z384,Z4155,(R (R Z7850 u64 64) u110 110),Z384⟩,⟨Z1212,Z5253,Z1212,Z1212⟩,⟨(R u112 Z2070 112),Z6801,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3083,(R Z7274 u110 110),Z3083,Z3083⟩⟩,⟨⟨Z659,Z4508,Z659,Z659⟩,⟨Z1407,(R Z5512 u96 96),Z1407,Z1407⟩,⟨(R u112 Z2432 112),Z6915,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3355,(R Z7419 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u114 Z905 114),(R (R Z4813 u78 78) u96 96),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u65 Z1689 65),Z5676,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2709,(R Z7015 u64 64),Z2709,Z2709⟩,⟨Z3589,Z7513,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7587 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4845 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1791,Z5750,Z1791,Z1791⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7053,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z237,Z3876,(R Z7751 u30 30),Z237⟩,⟨Z1146,Z5143,Z1146,Z1146⟩,⟨Z1986,(R Z6738 u30 30),Z1986,Z1986⟩,⟨Z2908,Z7181,Z2908,Z2908⟩⟩,⟨⟨(R u106 Z476 106),Z4299,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5308,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2210,(R Z6846 u30 30),Z2210,Z2210⟩,⟨(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z7303 u110 110),(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨(R u15 Z715 15),Z4701,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1481,Z5556,Z1481,Z1481⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6938,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3430,(R Z7443 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R (R Z7648 u30 30) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4895 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),Z5869,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),Z7076,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z3996 u78 78),(R Z7787 u110 110),(R u15 Z301 15)⟩,⟨Z1167,Z5192,Z1167,Z1167⟩,⟨Z2018,Z6757,Z2018,Z2018⟩,⟨(R u57 Z2947 57),Z7200,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4413,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,(R Z5351 u96 96),Z1328,Z1328⟩,⟨(R (R Z2264 u42 42) u48 48),Z6875,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3257,Z7364,Z3257,Z3257⟩⟩,⟨⟨Z758,(R Z4756 u78 78),Z758,Z758⟩,⟨Z1553,(R Z5596 u96 96),Z1553,Z1553⟩,⟨Z2639,Z6973,Z2639,Z2639⟩,⟨Z3488,(R Z7460 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R Z7681 u64 64),(R u4 Z154 4)⟩,⟨(R Z1097 u30 30),Z5071,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u53 Z1874 53),(R Z6409 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2836 117),Z7119,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4041 u78 78),Z7821,(R u4 Z352 4)⟩,⟨Z1191,Z5232,Z1191,Z1191⟩,⟨Z2046,Z6781,Z2046,Z2046⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7252 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4468 u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1384 91),Z5389,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6902,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3319,Z7399,Z3319,Z3319⟩⟩,⟨⟨Z864,(R Z4781 u78 78),Z864,Z864⟩,⟨Z1611,(R Z5646 u96 96),Z1611,Z1611⟩,⟨(R Z2690 u50 50),(R Z6996 u30 30),(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3545,(R Z7482 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z175,Z3832,Z7715,Z175⟩,⟨Z1118,(R Z5115 u96 96),Z1118,Z1118⟩,⟨Z1945,Z6713,Z1945,Z1945⟩,⟨Z2890,(R Z7154 u110 110),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z395 1),Z4184,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1224,Z5257,Z1224,Z1224⟩,⟨(R u112 Z2076 112),Z6818,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3096,Z7280,Z3096,Z3096⟩⟩,⟨⟨Z667,Z4533,Z667,Z667⟩,⟨(R Z1415 u27 27),(R Z5519 u96 96),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R u109 Z2439 109),Z6920,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3373,Z7425,Z3373,Z3373⟩⟩,⟨⟨(R Z938 u27 27),(R Z4821 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1734 u42 42),Z5700,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2722 53),(R Z7023 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3595,Z7533,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z7548 u110 110),(R u1 Z7 1)⟩,⟨(R u91 Z952 91),(R (R Z4826 u78 78) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5705,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u53 Z2729 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3858,(R (R Z7729 u64 64) u110 110),(R u1 Z186 1)⟩,⟨Z1125,(R Z5124 u96 96),Z1125,Z1125⟩,⟨Z1957,(R Z6721 u30 30),Z1957,Z1957⟩,⟨Z2895,(R Z7167 u110 110),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z418 65),(R Z4201 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),Z5266,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R Z6825 u110 110),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,⟨(R Z3102 u122 122),(R Z7291 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R Z677 u30 30),Z4548,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u91 Z1424 91),Z5528,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2487 112),Z6925,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3382,Z7431,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7634,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z4854 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,Z5811,Z1813,Z1813⟩,⟨(R u53 Z2761 53),Z7062,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z251,Z3881,(R (R Z7763 u30 30) u110 110),Z251⟩,⟨Z1155,Z5162,Z1155,Z1155⟩,⟨Z2001,Z6745,Z2001,Z2001⟩,⟨(R u57 Z2916 57),Z7189,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4305,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1302,Z5328,Z1302,Z1302⟩,⟨Z2224,Z6854,Z2224,Z2224⟩,⟨Z3211,(R Z7319 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z720 15),Z4712,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1497 u125 125),Z5579,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u114 Z2598 114),Z6943,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3455,(R (R Z7449 u30 30) u110 110),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,Z7655,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4900 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z5963,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),(R Z7081 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4008 u78 78),(R Z7795 u64 64),(R Z332 u79 79)⟩,⟨Z1177,Z5199,Z1177,Z1177⟩,⟨Z2024,Z6762,Z2024,Z2024⟩,⟨(R u57 Z3001 57),Z7229,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4425 u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1339 u122 122),Z5362,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2271 106),(R Z6882 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3291,(R Z7379 u110 110),Z3291,Z3291⟩⟩,⟨⟨(R Z784 u48 48),(R Z4765 u78 78),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1562,(R Z5605 u96 96),Z1562,Z1562⟩,⟨(R Z2660 u113 113),Z6980,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3498,Z7471,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R Z7691 u30 30),(R u68 Z160 68)⟩,⟨Z1103,Z5084,Z1103,Z1103⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6493 u30 30),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2847 117),(R Z7128 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4048 u78 78),(R Z7831 u64 64),(R u68 Z367 68)⟩,⟨Z1202,(R Z5238 u96 96),Z1202,Z1202⟩,⟨Z2059,Z6787,Z2059,Z2059⟩,⟨Z3066,Z7259,Z3066,Z3066⟩⟩,⟨⟨(R u109 Z644 109),Z4496,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u91 Z1389 91),Z5413,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,Z6908,Z2418,Z2418⟩,⟨Z3335,(R Z7407 u110 110),Z3335,Z3335⟩⟩,⟨⟨Z891,(R Z4788 u78 78),Z891,Z891⟩,⟨(R (R Z1628 u30 30) u64 64),(R Z5651 u96 96),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨Z2697,Z7002,Z2697,Z2697⟩,⟨Z3563,(R Z7488 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3627,(R Z7568 u30 30),(R u1 Z12 1)⟩,⟨Z966,(R (R Z4834 u78 78) u96 96),Z966,Z966⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z7038,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3862,(R Z7736 u30 30),(R u65 Z208 65)⟩,⟨Z1129,Z5129,Z1129,Z1129⟩,⟨(R Z1972 u110 110),(R Z6727 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2900,Z7173,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z430 65),Z4248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),Z5283,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2191,(R Z6835 u110 110),Z2191,Z2191⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7296,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4608,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1470 u30 30),Z5537,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2497 112),(R Z6931 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3417,Z7435,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3683,Z7641,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4858 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,Z5815,Z1817,Z1817⟩,⟨(R u117 Z2781 117),Z7068,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3885,(R (R Z7768 u30 30) u64 64),(R Z276 u78 78)⟩,⟨Z1160,Z5184,Z1160,Z1160⟩,⟨Z2008,Z6750,Z2008,Z2008⟩,⟨(R u57 Z2921 57),Z7193,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4375,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1314 u30 30),Z5337,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2236 u105 105),(R Z6862 u64 64),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3235 u64 64),(R Z7342 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4725,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1533,Z5583,Z1533,Z1533⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z6950,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3462,Z7453,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3745,(R Z7659 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z5057,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),Z6043,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),Z7093,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4031 u78 78),Z7806,(R u4 Z339 4)⟩,⟨Z1181,Z5207,Z1181,Z1181⟩,⟨Z2028,Z6768,Z2028,Z2028⟩,⟨(R u57 Z3013 57),(R Z7238 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4453 u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1373 91),Z5370,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6886,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u112 Z3298 112),(R Z7388 u110 110),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4770 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u15 Z1569 15),(R Z5621 u96 96),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2666,Z6985,Z2666,Z2666⟩,⟨Z3527,(R Z7475 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,Z7699,(R u68 Z168 68)⟩,⟨Z1108,Z5103,Z1108,Z1108⟩,⟨Z1926,(R Z6545 u30 30),Z1926,Z1926⟩,⟨Z2869,(R Z7135 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z377 68),Z4143,(R (R Z7839 u64 64) u110 110),(R u68 Z377 68)⟩,⟨Z1208,(R Z5246 u96 96),Z1208,Z1208⟩,⟨Z2066,Z6791,Z2066,Z2066⟩,⟨(R Z3074 u64 64),Z7263,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z654,Z4503,Z654,Z654⟩,⟨(R u91 Z1393 91),Z5417,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 (R u109 Z2428 109) 112),Z6912,(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,⟨Z3351,Z7414,Z3351,Z3351⟩⟩,⟨⟨(R u114 Z897 114),(R Z4796 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R u114 Z2705 114),Z7006,(R u114 Z2705 114),(R u114 Z2705 114)⟩,⟨Z3583,Z7510,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R Z7578 u30 30),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4838 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,Z5747,Z1787,Z1787⟩,⟨(R u117 Z2744 117),Z7048,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R (R Z7740 u30 30) u64 64),(R u65 Z218 65)⟩,⟨Z1136,Z5136,Z1136,Z1136⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨Z2905,(R Z7178 u30 30),Z2905,Z2905⟩⟩,⟨⟨(R Z462 u42 42),Z4280,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1270 121),Z5305,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6842 u30 30),Z2198,Z2198⟩,⟨(R (R Z3182 u30 30) u64 64),Z7300,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4620,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1475,Z5541,Z1475,Z1475⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6935,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3424,(R Z7440 u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R Z7645 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4874 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),Z5866,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7072 u30 30),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z281,(R Z3985 u78 78),(R Z7783 u110 110),Z281⟩,⟨Z1164,Z5188,Z1164,Z1164⟩,⟨Z2013,(R Z6754 u30 30),Z2013,Z2013⟩,⟨(R u57 Z2929 57),Z7197,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4408,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1322,(R Z5348 u96 96),Z1322,Z1322⟩,⟨(R Z2241 u105 105),Z6871,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3245,(R (R Z7358 u30 30) u110 110),Z3245,Z3245⟩⟩,⟨⟨(R u15 Z729 15),(R Z4752 u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5593 u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2632,(R Z6967 u110 110),Z2632,Z2632⟩,⟨Z3470,(R Z7457 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3763,(R Z7672 u64 64),(R u4 Z146 4)⟩,⟨Z1076,Z5062,Z1076,Z1076⟩,⟨(R u68 Z1863 68),(R Z6253 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2833 117),(R Z7114 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4037 u78 78),(R (R Z7814 u64 64) u110 110),(R u4 Z346 4)⟩,⟨Z1186,Z5226,Z1186,Z1186⟩,⟨Z2034,Z6776,Z2034,Z2034⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7247 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4464 u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1377 91),Z5386,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6897 u110 110),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨(R u112 Z3307 112),(R (R Z7394 u64 64) u110 110),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4775 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,(R Z5643 u96 96),Z1594,Z1594⟩,⟨Z2675,(R Z6991 u64 64),Z2675,Z2675⟩,⟨Z3536,(R Z7479 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3829,Z7703,(R u68 Z172 68)⟩,⟨Z1115,Z5111,Z1115,Z1115⟩,⟨Z1938,(R Z6561 u30 30),Z1938,Z1938⟩,⟨(R Z2883 u64 64),Z7142,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,Z4156,(R (R Z7851 u64 64) u110 110),Z387⟩,⟨Z1215,Z5254,Z1215,Z1215⟩,⟨(R u112 Z2071 112),(R Z6802 u110 110),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3084,Z7275,Z3084,Z3084⟩⟩,⟨⟨Z661,Z4512,Z661,Z661⟩,⟨Z1409,(R Z5516 u96 96),Z1409,Z1409⟩,⟨(R u112 Z2433 112),(R Z6916 u64 64),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3357,Z7421,Z3357,Z3357⟩⟩,⟨⟨(R u114 Z908 114),(R Z4814 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1698 65),Z5677,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2710,(R Z7018 u110 110),Z2710,Z2710⟩,⟨Z3591,(R Z7518 u110 110),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7588 u30 30),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4846 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1796,Z5751,Z1796,Z1796⟩,⟨Z2753,Z7056,Z2753,Z2753⟩⟩,⟨⟨Z244,Z3877,(R (R Z7753 u30 30) u64 64),Z244⟩,⟨Z1150,Z5145,Z1150,Z1150⟩,⟨Z1988,Z6739,Z1988,Z1988⟩,⟨Z2909,Z7182,Z2909,Z2909⟩⟩,⟨⟨(R u106 Z482 106),Z4301,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5309,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2212,(R (R Z6847 u30 30) u64 64),Z2212,Z2212⟩,⟨(R (R Z3206 u122 122) u125 125),Z7304,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u15 Z716 15),Z4704,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1485,Z5557,Z1485,Z1485⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6939,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3441,(R Z7444 u30 30),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,(R Z7649 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4896 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1834 4),Z5870,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),Z7077,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z304,(R (R Z3997 u78 78) u96 96),(R Z7790 u64 64),Z304⟩,⟨Z1169,Z5194,Z1169,Z1169⟩,⟨Z2020,Z6758,Z2020,Z2020⟩,⟨(R u57 Z2950 57),(R Z7201 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4416,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1331,Z5354,Z1331,Z1331⟩,⟨(R Z2266 u42 42),(R Z6877 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3258 u125 125),(R Z7366 u110 110),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4757 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1555,(R Z5597 u96 96),Z1555,Z1555⟩,⟨Z2645,Z6975,Z2645,Z2645⟩,⟨Z3489,Z7463,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3794,(R (R Z7684 u64 64) u110 110),(R u4 Z155 4)⟩,⟨(R Z1098 u30 30),Z5072,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1900 117),(R Z6453 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),Z7123,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4043 u78 78),(R Z7822 u64 64),(R u4 Z353 4)⟩,⟨Z1193,Z5233,Z1193,Z1193⟩,⟨(R Z2052 u48 48),Z6782,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3039 121),(R (R Z7253 u30 30) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z595,Z4472,Z595,Z595⟩,⟨(R u91 Z1385 91),Z5408,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6904,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3323,Z7400,Z3323,Z3323⟩⟩,⟨⟨Z869,(R Z4782 u78 78),Z869,Z869⟩,⟨Z1612,(R Z5647 u96 96),Z1612,Z1612⟩,⟨(R Z2692 u50 50),(R (R Z6997 u30 30) u110 110),(R Z2692 u50 50),(R Z2692 u50 50)⟩,⟨Z3546,(R Z7483 u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R Z7717 u64 64),(R u1 Z176 1)⟩,⟨Z1119,(R Z5116 u96 96),Z1119,Z1119⟩,⟨Z1947,Z6714,Z1947,Z1947⟩,⟨Z2891,(R Z7159 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z396 1),Z4185,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1229 u96 96),Z5259,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2079,(R Z6819 u30 30),Z2079,Z2079⟩,⟨Z3097,(R Z7282 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z670,Z4537,Z670,Z670⟩,⟨(R Z1418 u27 27),(R Z5520 u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u109 Z2441 109),Z6921,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3375,Z7427,Z3375,Z3375⟩⟩,⟨⟨Z940,(R Z4822 u78 78),Z940,Z940⟩,⟨(R (R Z1736 u42 42) u50 50),Z5701,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u53 Z2723 53),(R Z7026 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3596,(R Z7535 u110 110),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R Z7556 u64 64),(R u1 Z8 1)⟩,⟨(R u91 Z954 91),(R (R Z4827 u78 78) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1749 106),Z5706,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2731 53),(R Z7035 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3859,(R Z7732 u64 64),(R u65 Z202 65)⟩,⟨Z1126,(R Z5125 u96 96),Z1126,Z1126⟩,⟨Z1962,Z6722,Z1962,Z1962⟩,⟨Z2896,(R Z7168 u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z421 65),Z4208,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5267,Z1235,Z1235⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6826,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R Z3104 u122 122),(R Z7292 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z678 u30 30),Z4552,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1446 u96 96),Z5529,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2488 112),Z6926,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3412,Z7432,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,Z7637,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4855 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,Z5812,Z1814,Z1814⟩,⟨(R u53 Z2762 53),(R Z7064 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z254,Z3882,(R (R Z7764 u30 30) u110 110),Z254⟩,⟨Z1156,Z5163,Z1156,Z1156⟩,⟨Z2003,(R Z6747 u64 64),Z2003,Z2003⟩,⟨(R u57 Z2917 57),Z7190,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4308,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1310 u30 30),Z5329,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2232,(R Z6855 u64 64),Z2232,Z2232⟩,⟨(R Z3232 u64 64),(R Z7328 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4713,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1498 u125 125),Z5580,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u114 Z2599 114),Z6944,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3456,(R Z7450 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3730,(R Z7656 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4901 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),(R Z5989 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),Z7084,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4013 u78 78),(R Z7796 u64 64),(R Z333 u79 79)⟩,⟨Z1178,Z5204,Z1178,Z1178⟩,⟨Z2025,(R Z6763 u64 64),Z2025,Z2025⟩,⟨(R u57 Z3002 57),Z7235,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4433 u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1368 91),Z5364,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2274 112),(R Z6883 u64 64),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 Z3293 112),(R Z7382 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4766 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1563 15),(R Z5606 u96 96),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R Z2661 u113 113),(R Z6981 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3500,Z7472,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R (R Z7693 u30 30) u110 110),(R u68 Z161 68)⟩,⟨Z1104,Z5085,Z1104,Z1104⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6533 u30 30),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2848 117),(R Z7132 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4134,(R Z7832 u64 64),(R u68 Z371 68)⟩,⟨Z1203,(R Z5243 u96 96),Z1203,Z1203⟩,⟨Z2060,Z6788,Z2060,Z2060⟩,⟨Z3068,Z7260,Z3068,Z3068⟩⟩,⟨⟨(R u109 Z645 109),Z4497,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u91 Z1390 91),Z5414,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u15 Z2419 15),Z6909,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3337,Z7409,Z3337,Z3337⟩⟩,⟨⟨Z892,(R Z4790 u78 78),Z892,Z892⟩,⟨(R (R Z1629 u30 30) u64 64),(R Z5652 u96 96),(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,⟨Z2700,Z7003,Z2700,Z2700⟩,⟨Z3564,Z7499,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7574 u110 110),(R u1 Z13 1)⟩,⟨Z970,(R (R Z4835 u78 78) u96 96),Z970,Z970⟩,⟨Z1770,Z5744,Z1770,Z1770⟩,⟨(R u117 Z2737 117),Z7042,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3864,(R (R Z7737 u30 30) u110 110),(R u65 Z212 65)⟩,⟨Z1130,Z5133,Z1130,Z1130⟩,⟨(R Z1974 u110 110),Z6728,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2901,Z7175,Z2901,Z2901⟩⟩,⟨⟨Z440,Z4249,Z440,Z440⟩,⟨(R u57 Z1254 57),Z5284,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2193,Z6836,Z2193,Z2193⟩,⟨Z3158,(R Z7297 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z709 15),Z4612,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1471 u30 30),Z5538,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2498 112),Z6932,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3418,Z7437,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7642 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4871 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,Z5863,Z1818,Z1818⟩,⟨(R u117 Z2782 117),Z7069,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z277,Z3886,Z7776,Z277⟩,⟨Z1161,Z5185,Z1161,Z1161⟩,⟨Z2009,Z6751,Z2009,Z2009⟩,⟨(R u57 Z2922 57),Z7194,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4388,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1316,(R Z5340 u96 96),Z1316,Z1316⟩,⟨(R Z2237 u105 105),(R Z6865 u110 110),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3237,(R Z7349 u110 110),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z725 15),Z4729,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1535,Z5585,Z1535,Z1535⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z6956,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3465,Z7454,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3746,(R Z7666 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5059,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R Z6061 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z7097 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4032 u78 78),(R Z7807 u64 64),(R u4 Z340 4)⟩,⟨Z1182,(R Z5222 u96 96),Z1182,Z1182⟩,⟨Z2030,(R Z6769 u30 30),Z2030,Z2030⟩,⟨(R u121 Z3026 121),Z7239,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4455 u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1374 91),Z5371,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2284 106),Z6887,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3301,(R Z7391 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4771 u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1573 15),(R Z5622 u96 96),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2671,Z6986,Z2671,Z2671⟩,⟨Z3528,Z7476,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3826,Z7700,(R u68 Z169 68)⟩,⟨Z1110,Z5104,Z1110,Z1110⟩,⟨Z1928,(R Z6549 u30 30),Z1928,Z1928⟩,⟨Z2878,(R (R Z7136 u30 30) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z378 68),Z4144,(R Z7841 u64 64),(R u68 Z378 68)⟩,⟨Z1209,Z5247,Z1209,Z1209⟩,⟨(R u112 Z2067 112),(R Z6792 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3075 u64 64),(R Z7264 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z656,Z4504,Z656,Z656⟩,⟨Z1394,(R Z5509 u96 96),Z1394,Z1394⟩,⟨(R u112 (R u109 Z2429 109) 112),(R Z6913 u110 110),(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,⟨Z3352,Z7417,Z3352,Z3352⟩⟩,⟨⟨(R u114 Z899 114),(R Z4797 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u1 Z1663 1),Z5662,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2706 114),Z7007,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3585,(R Z7511 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7579,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z4840 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1788,Z5748,Z1788,Z1788⟩,⟨(R u117 Z2745 117),(R Z7049 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R (R Z7747 u30 30) u64 64),(R u65 Z219 65)⟩,⟨Z1137,Z5137,Z1137,Z1137⟩,⟨Z1982,Z6733,Z1982,Z1982⟩,⟨Z2906,Z7179,Z2906,Z2906⟩⟩,⟨⟨(R Z464 u42 42),Z4293,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1271 121),Z5306,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,(R (R Z6844 u30 30) u110 110),Z2204,Z2204⟩,⟨(R Z3183 u30 30),Z7301,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u15 Z713 15),Z4693,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1476,Z5554,Z1476,Z1476⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6936 u30 30),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3427,Z7441,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3692,(R Z7646 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4875 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),Z5867,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7073,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u15 Z290 15),(R Z3986 u78 78),Z7784,(R u15 Z290 15)⟩,⟨Z1165,Z5189,Z1165,Z1165⟩,⟨Z2014,Z6755,Z2014,Z2014⟩,⟨(R u121 Z2938 121),(R Z7198 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4409,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1325,(R Z5349 u96 96),Z1325,Z1325⟩,⟨Z2242,(R Z6873 u64 64),Z2242,Z2242⟩,⟨Z3246,(R Z7359 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R u15 Z730 15),(R Z4754 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5594 u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2634,(R Z6970 u64 64),Z2634,Z2634⟩,⟨Z3471,Z7458,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3784,Z7675,(R u4 Z149 4)⟩,⟨Z1079,Z5064,Z1079,Z1079⟩,⟨(R u68 Z1864 68),(R Z6309 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2834 117),(R Z7117 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4039 u78 78),Z7818,(R u4 Z347 4)⟩,⟨Z1187,Z5230,Z1187,Z1187⟩,⟨Z2036,(R Z6778 u64 64),Z2036,Z2036⟩,⟨(R u121 Z3036 121),(R Z7248 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4465 u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1379 91),Z5387,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z6900 u64 64),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨(R Z3312 u96 96),(R Z7396 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4779 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u91 Z1597 91),(R Z5644 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2683,(R Z6992 u30 30),Z2683,Z2683⟩,⟨Z3538,Z7480,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3830,(R Z7704 u64 64),(R u68 Z173 68)⟩,⟨Z1116,Z5112,Z1116,Z1116⟩,⟨Z1939,(R (R Z6565 u30 30) u64 64),Z1939,Z1939⟩,⟨(R Z2884 u64 64),Z7143,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4169,(R Z7852 u64 64),(R u1 Z389 1)⟩,⟨Z1218,Z5255,Z1218,Z1218⟩,⟨Z2072,(R Z6805 u64 64),Z2072,Z2072⟩,⟨Z3085,(R Z7277 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z663,Z4517,Z663,Z663⟩,⟨Z1412,(R Z5517 u96 96),Z1412,Z1412⟩,⟨(R u112 Z2435 112),Z6917,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3359,Z7423,Z3359,Z3359⟩⟩,⟨⟨Z911,(R Z4815 u78 78),Z911,Z911⟩,⟨(R (R Z1706 u105 105) u113 113),Z5678,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2717,(R Z7021 u64 64),Z2717,Z2717⟩,⟨Z3593,(R Z7522 u30 30),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R (R Z7596 u30 30) u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4847 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1797,Z5752,Z1797,Z1797⟩,⟨(R u53 Z2755 53),Z7057,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z248,Z3878,(R (R Z7755 u30 30) u110 110),Z248⟩,⟨Z1151,Z5146,Z1151,Z1151⟩,⟨Z1995,Z6741,Z1995,Z1995⟩,⟨Z2910,(R Z7184 u110 110),Z2910,Z2910⟩⟩,⟨⟨(R Z487 u78 78),Z4302,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),Z5310,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6850,Z2220,Z2220⟩,⟨(R (R (R Z3207 u110 110) u122 122) u125 125),Z7305,(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨(R u15 Z717 15),Z4705,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1487,Z5558,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6940,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3451,(R Z7446 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R Z7650 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4897 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),Z5871,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R Z7078 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4000 u78 78) u96 96),(R Z7791 u110 110),(R Z328 u79 79)⟩,⟨Z1172,(R Z5195 u96 96),Z1172,Z1172⟩,⟨Z2021,Z6759,Z2021,Z2021⟩,⟨(R u57 Z2953 57),(R Z7205 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4417,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1336 u122 122),Z5358,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2267 u48 48),(R Z6878 u110 110),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3259 u125 125),Z7367,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4759 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u15 Z1556 15),(R Z5599 u96 96),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2647,Z6976,Z2647,Z2647⟩,⟨Z3493,Z7468,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3797,(R Z7686 u64 64),(R u4 Z156 4)⟩,⟨(R Z1100 u30 30),(R Z5075 u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1903 117),Z6457,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),(R Z7124 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4044 u78 78),Z7825,(R u68 Z361 68)⟩,⟨Z1195,Z5234,Z1195,Z1195⟩,⟨Z2053,(R Z6783 u30 30),Z2053,Z2053⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7254 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z599,Z4477,Z599,Z599⟩,⟨(R u91 Z1386 91),Z5409,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2368,Z6905,Z2368,Z2368⟩,⟨Z3324,(R Z7401 u30 30),Z3324,Z3324⟩⟩,⟨⟨Z885,(R Z4783 u78 78),Z885,Z885⟩,⟨Z1614,(R Z5648 u96 96),Z1614,Z1614⟩,⟨(R u114 Z2693 114),(R Z6998 u30 30),(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3547,(R Z7484 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3837,Z7720,(R u1 Z180 1)⟩,⟨Z1120,(R Z5118 u96 96),Z1120,Z1120⟩,⟨Z1949,Z6715,Z1949,Z1949⟩,⟨Z2892,Z7160,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z398 1),Z4187,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),Z5263,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 Z2177 106),Z6820,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3099 u122 122),(R Z7286 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z673 u30 30),Z4538,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1419 u27 27),Z5521,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2444,(R Z6922 u30 30),Z2444,Z2444⟩,⟨Z3376,Z7428,Z3376,Z3376⟩⟩,⟨⟨(R Z941 u27 27),(R Z4823 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1738 u42 42) u50 50),Z5702,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R u53 Z2724 53),(R Z7027 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3613,Z7536,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33192 ok33192)
