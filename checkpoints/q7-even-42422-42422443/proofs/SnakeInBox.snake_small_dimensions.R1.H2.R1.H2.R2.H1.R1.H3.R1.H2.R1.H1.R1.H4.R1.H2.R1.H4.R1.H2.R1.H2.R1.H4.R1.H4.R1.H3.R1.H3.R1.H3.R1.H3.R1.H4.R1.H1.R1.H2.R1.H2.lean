import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s22854 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1135030260460388448) (lf 155655) (lf 155655)) (node (lf 1369121227842846736) (lf 9298167921729048674362) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9224371956933029675210) (lf 124809469722718) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260675)) (node (node (lf 42334217805837) (lf 981897974504865820) (lf 42334217805837) (lf 42334217805837)) (node (lf 13624713411) (lf 119854821228628) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 693632412101591054) (lf 123709622460577) (lf 123709622460577)) (lf 3260743)) (node (node (lf 14429642899) (lf 8053751852) (lf 14429642899) (lf 14429642899)) (node (lf 1679437) (lf 1022398488668962828) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 8191075029336124031002) (lf 2056363) (lf 2056363)) (lf 3375485)) (node (node (lf 11476983971) (lf 963872580610506806) (lf 11476983971) (lf 11476983971)) (node (lf 15101206673) (lf 1022425977802244128) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056518695862450) (lf 990899682778054716) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119855693643830))) (node (node (node (lf 1335443) (lf 138546787581957) (lf 1335443) (lf 1335443)) (node (lf 12685041813) (lf 1135019264605585484) (lf 12685041813) (lf 12685041813)) (node (lf 53332690034767) (lf 6936651388628737638412) (lf 53332690034767) (lf 53332690034767)) (lf 3260687)) (node (node (lf 7600842263877932630150) (lf 1135024762163740700) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 1044956069359321102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359063)) (node (node (lf 12550627475) (lf 125352379449388) (lf 12550627475) (lf 12550627475)) (node (lf 8117504253868195217548) (lf 138003474382860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 990888685782564896) (lf 8523735143) (lf 8523735143)) (lf 3342721)) (node (node (lf 95668720124038) (lf 8053751862) (lf 95668720124038) (lf 95668720124038)) (node (lf 12544308436063486623764) (lf 1022424878693253158) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 1044956072983199812) (lf 8523800679) (lf 8523800679)) (lf 963872583764852794))) (node (node (node (lf 581639) (lf 119852807585820) (lf 581639) (lf 581639)) (node (lf 33539064487963) (lf 1135019264605880396) (lf 33539064487963) (lf 33539064487963)) (node (lf 17114603743) (lf 7969714092754625363980) (lf 17114603743) (lf 17114603743)) (lf 3326241)) (node (node (lf 10805715085) (lf 138546787581980) (lf 10805715085) (lf 10805715085)) (node (lf 5436416071) (lf 8486511200076538052698) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 747678906165018644) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3514795)) (node (node (lf 10478020867438799962132) (lf 837765196256067630) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 122609573945543) (lf 1022413882368851988) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906513073) (lf 990906277968871456) (lf 15906513073) (lf 15906513073)) (lf 139646432673799)) (node (node (lf 11745452171) (lf 1144037459110920246) (lf 11745452171) (lf 11745452171)) (node (lf 135804250415255) (lf 972880880249536572) (lf 135804250415255) (lf 135804250415255)) (lf 1024123) (lf 113258624122958))) (node (node (node (lf 1646737) (lf 117653515976732) (lf 1646737) (lf 1646737)) (node (lf 1548475) (lf 1008919574282502222) (lf 1548475) (lf 1548475)) (node (lf 53332689952801) (lf 882782497342472204) (lf 53332689952801) (lf 53332689952801)) (lf 3211569)) (node (node (lf 10403111059) (lf 1008908577555300396) (lf 10403111059) (lf 10403111059)) (node (lf 14564335817) (lf 1035951067651424352) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 6936669408524805292054) (lf 909387) (lf 909387)) (lf 3506539)) (node (node (lf 122056529363086) (lf 9298122879135705120814) (lf 122056529363086) (lf 122056529363086)) (node (lf 12396576851988690042896) (lf 1022405086678351898) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 936839987327385638) (lf 811091) (lf 811091)) (lf 981880385338818606)) (node (node (lf 34637770711055) (lf 9371873833230728282170) (lf 34637770711055) (lf 34637770711055)) (node (lf 103972048137830297584074776) (lf 1022439174357893188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2089087) (lf 1035945571099918422)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953267681312868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450129) (lf 9371972912422530613306) (lf 1450129) (lf 1450129)) (node (lf 9224371956382669815962) (lf 5903597691702104670220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3383707)) (node (node (lf 918813498284261508) (lf 1135020364117164060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1613893) (lf 1035951066443415636) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 7305631307199385174030) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440973)) (node (node (lf 5972893719) (lf 117655797940268) (lf 5972893719) (lf 5972893719)) (node (lf 12249124497688531386436) (lf 1022407284762116108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 7969840201240773361690) (lf 8389501029) (lf 8389501029)) (lf 3473789)) (node (node (lf 55528357404707) (lf 1144016568389681206) (lf 55528357404707) (lf 55528357404707)) (node (lf 5704933443) (lf 124809335013408) (lf 5704933443) (lf 5704933443)) (node (lf 8121131093) (lf 999920076172542012) (lf 8121131093) (lf 8121131093)) (lf 125353251864630))) (node (node (node (lf 1089541) (lf 139646433427461) (lf 1089541) (lf 1089541)) (node (lf 1351829) (lf 9298122895628379537484) (lf 1351829) (lf 1351829)) (node (lf 69825498701903) (lf 6493947545257412608012) (lf 69825498701903) (lf 69825498701903)) (lf 3211543)) (node (node (lf 3288473615) (lf 1135026961187029020) (lf 3288473615) (lf 3288473615)) (node (lf 127008023060679) (lf 8486511197877514797142) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 693635710636474388) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490135)) (node (node (lf 14698373275) (lf 1135033558256893996) (lf 14698373275) (lf 14698373275)) (node (lf 8707854109071898083468) (lf 1022407284896333838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 7969840204539308245024) (lf 8523735087) (lf 8523735087)) (lf 112159246352412)) (node (node (lf 1035923583015338118) (lf 1008923970718318646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232775721031) (lf 124809335062566) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 990910679236673616) (lf 7986798647) (lf 7986798647)) (lf 1026922978548154426))) (node (node (node (lf 1630343) (lf 139646432804892) (lf 1630343) (lf 1630343)) (node (lf 94905178115550791936065562) (lf 1135020364117213262) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699612367) (lf 6936723446222775697420) (lf 140202699612367) (lf 140202699612367)) (lf 3211559)) (node (node (lf 14027071633) (lf 837765192095219756) (lf 14027071633) (lf 14027071633)) (node (lf 5973286981) (lf 1026940569861783642) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738633) (lf 7231970434992514236436) (lf 66527500738633) (lf 66527500738633)) (lf 3506533)) (node (node (lf 10805797015) (lf 9298077843139431333934) (lf 10805797015) (lf 10805797015)) (node (lf 122609439695047) (lf 124809334915092) (lf 122609439695047) (lf 122609439695047)) (node (lf 1071986469257216176) (lf 999920074293493792) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 102263507337260)) (node (node (lf 33538124898341) (lf 1135033558256894006) (lf 33538124898341) (lf 33538124898341)) (node (lf 9076798002144061571222) (lf 138003474776124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072827) (lf 117656670355540))) (node (node (node (lf 1812062219) (lf 139646432886812) (lf 1812062219) (lf 1812062219)) (node (lf 34638576148527) (lf 9298185947122674466894) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288929) (lf 120955674804236) (lf 6510288929) (lf 6510288929)) (lf 3473719)) (node (node (lf 14161240211) (lf 1144016568389681196) (lf 14161240211) (lf 14161240211)) (node (lf 5302231115) (lf 1144037459111116896) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 990883187553255446) (lf 614443) (lf 614443)) (lf 3391859)) (node (node (lf 1297054836503805968) (lf 9298140893534214635566) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 123709085573325) (lf 1022431474957811738) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 7969885243834116915238) (lf 2023669) (lf 2023669)) (lf 1135002772535476270)) (node (node (lf 91277957943850287122137102) (lf 1144016568389894202) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564376776) (lf 124809335324742) (lf 14564376776) (lf 14564376776)) (lf 1148555360443678942) (lf 1144031962022789206)))) (node (node (node (node (lf 1597573) (lf 1135032459483644004) (lf 1597573) (lf 1597573)) (node (lf 3959840803) (lf 1135009369001230394) (lf 3959840803) (lf 3959840803)) (node (lf 1135030266232520908) (lf 5682263784414951669772) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3260681)) (node (node (lf 9961448974183116652550) (lf 125351037141020) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 112713432342723) (lf 125352379449428) (lf 112713432342723) (lf 112713432342723)) (node (lf 811075) (lf 990883187016384526) (lf 811075) (lf 811075)) (lf 3457359)) (node (node (lf 1269787) (lf 119854821228588) (lf 1269787) (lf 1269787)) (node (lf 114912724082829) (lf 1022420478901846028) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 120956614328346) (lf 8389500973) (lf 8389500973)) (lf 3383707)) (node (node (lf 15369281699) (lf 963883575726948406) (lf 15369281699) (lf 15369281699)) (node (lf 14430134467) (lf 1044959918857977888) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 972891874627551294) (lf 16980549861) (lf 16980549861)) (lf 9060679734))) (node (node (node (lf 565253) (lf 1144052852273938437) (lf 565253) (lf 565253)) (node (lf 34638307680295) (lf 9371927886321861476428) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364418639) (lf 7969687071156861091852) (lf 69825364418639) (lf 69825364418639)) (lf 3162395)) (node (node (lf 5435957261) (lf 1135030259721961500) (lf 5435957261) (lf 5435957261)) (node (lf 127008023109831) (lf 8486529212276024311894) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 8191048004439824875540) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359067)) (node (node (lf 33537319477275) (lf 1144052852273938476) (lf 33537319477275) (lf 33537319477275)) (node (lf 52232238784583) (lf 1022424877082640398) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958095) (lf 120957016981536) (lf 1958095) (lf 1958095)) (lf 125353386082332)) (node (node (lf 3288670245) (lf 1144031961552699446) (lf 3288670245) (lf 3288670245)) (node (lf 103367511432038939215151174) (lf 1022431476434206768) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781975) (lf 1135009369739460666))) (node (node (node (lf 335897) (lf 95663149137948) (lf 335897) (lf 335897)) (node (lf 1126003273486385306) (lf 8412679181188222074958) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17114587351) (lf 7674638245168773726220) (lf 17114587351) (lf 17114587351)) (lf 3375405)) (node (node (lf 1543675923) (lf 1144009971319816236) (lf 1543675923) (lf 1543675923)) (node (lf 7047159881) (lf 9298194960918998990938) (lf 7047159881) (lf 7047159881)) (node (lf 15638257865) (lf 972858889278570516) (lf 15638257865) (lf 15638257865)) (lf 3457383)) (node (node (lf 14966595735) (lf 9298086850338686091310) (lf 14966595735) (lf 14966595735)) (node (lf 8191291231262545068174) (lf 1022413882503069718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974965) (lf 7969876235535350530084) (lf 974965) (lf 974965)) (lf 9060679724)) (node (node (lf 33538393350157) (lf 8265060181606887161914) (lf 33538393350157) (lf 33538393350157)) (node (lf 1777753) (lf 118753900298302) (lf 1777753) (lf 1777753)) (lf 2072701) (lf 126452763508820))) (node (node (node (lf 13624254603) (lf 1144016568389681180) (lf 13624254603) (lf 13624254603)) (node (lf 1548465) (lf 1135020364117508174) (lf 1548465) (lf 1548465)) (node (lf 123710025212113) (lf 7969930265536739541004) (lf 123710025212113) (lf 123710025212113)) (lf 3440955)) (node (node (lf 46731190542357) (lf 1144026463994478636) (lf 46731190542357) (lf 46731190542357)) (node (lf 6107553867) (lf 1135032458745413732) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 990900779739562006) (lf 1941707) (lf 1941707)) (lf 3252619)) (node (node (lf 1297089471455625232) (lf 9371954891426951331886) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15101206735) (lf 1022407286104293408) (lf 15101206735) (lf 15101206735)) (node (lf 2007219) (lf 972874282441359408) (lf 2007219) (lf 2007219)) (lf 102263507337270)) (node (node (lf 97318524477583) (lf 9371909862027747311674) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696389844703002698) (lf 124809335406672) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1148555360443678942) (lf 119855828107354)))) (node (node (node (node (lf 1597575) (lf 1135033558861054054) (lf 1597575) (lf 1597575)) (node (lf 12550824099) (lf 9298086866831360507980) (lf 12550824099) (lf 12550824099)) (node (lf 138553297944780) (lf 7231790286609372577804) (lf 138553297944780) (lf 138553297944780)) (lf 3244301)) (node (node (lf 11745239183) (lf 139646433132572) (lf 11745239183) (lf 11745239183)) (node (lf 8412634141899923931268) (lf 1144040757645852756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 972855590743687182) (lf 1859779) (lf 1859779)) (lf 3375445)) (node (node (lf 50031738707987) (lf 1035951066443415596) (lf 50031738707987) (lf 50031738707987)) (node (lf 130306155323533) (lf 1022431474018287628) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 999920073890840602) (lf 1941709) (lf 1941709)) (lf 3506559)) (node (node (lf 88858040197222780681601030) (lf 1135020364117164086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972369429) (lf 1022435873675477028) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 999917870841004094) (lf 8523817079) (lf 8523817079)) (lf 139647037456438))) (node (node (node (lf 1613957) (lf 3624239132) (lf 1613957) (lf 1613957)) (node (lf 11437512784544503578662) (lf 1026932873280389196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025162959) (lf 6936696424625011425292) (lf 123710025162959) (lf 123710025162959)) (lf 3178785)) (node (node (lf 9731956877) (lf 1144039658134208540) (lf 9731956877) (lf 9731956877)) (node (lf 8486466157489772093574) (lf 9371981935014948159574) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288167) (lf 7674566191972782178324) (lf 135805324288167) (lf 135805324288167)) (lf 3490139)) (node (node (lf 18143888187405) (lf 1135002771930923054) (lf 18143888187405) (lf 18143888187405)) (node (lf 43435743043599) (lf 124809334865934) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 8191237162221244547104) (lf 16040911023) (lf 16040911023)) (lf 138547391594524)) (node (node (lf 3959791659) (lf 1144034160575987766) (lf 3959791659) (lf 3959791659)) (node (lf 122610110881991) (lf 1022424880169648188) (lf 122610110881991) (lf 122610110881991)) (lf 8121131113) (lf 1135019265344110668))) (node (node (node (lf 1187975) (lf 1035923578652311580) (lf 1187975) (lf 1187975)) (node (lf 33539064438813) (lf 8265123242996786741326) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690018385) (lf 7674692288364302270476) (lf 53332690018385) (lf 53332690018385)) (lf 3408175)) (node (node (lf 10134659219) (lf 8053506092) (lf 10134659219) (lf 10134659219)) (node (lf 15638012103) (lf 9372081016405773746266) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 8191237155624174780436) (lf 1007725) (lf 1007725)) (lf 3359083)) (node (node (lf 14966513807) (lf 1135002771931168814) (lf 14966513807) (lf 14966513807)) (node (lf 8781650092016033906830) (lf 1022435872735952918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974947) (lf 846767993571999782) (lf 974947) (lf 974947)) (lf 139647037456428)) (node (node (lf 1433647) (lf 8043708259921224646714) (lf 1433647) (lf 1433647)) (node (lf 66526426882073) (lf 1022431477776384068) (lf 66526426882073) (lf 66526426882073)) (lf 1139548161054703836) (lf 139646903238740))) (node (node (node (lf 11476885643) (lf 112158239719452) (lf 11476885643) (lf 11476885643)) (node (lf 12617908384) (lf 117655797940308) (lf 12617908384) (lf 12617908384)) (node (lf 123710025113761) (lf 7231790287708884205582) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 1237015) (lf 1144027563506122796) (lf 1237015) (lf 1237015)) (node (lf 14698520779) (lf 1144040757646000230) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 720660606935629850) (lf 1958091) (lf 1958091)) (lf 3449251)) (node (node (lf 2617548835) (lf 9371981913024715604014) (lf 2617548835) (lf 2617548835)) (node (lf 15101206733) (lf 1022420480244023328) (lf 15101206733) (lf 15101206733)) (node (lf 2056419) (lf 936852081955291196) (lf 2056419) (lf 2056419)) (lf 113258757996598)) (node (node (lf 1071953480082833550) (lf 9371927876426256826426) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 104576584825607806998102042) (lf 124809335472216) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8389599329) (lf 1144034161180262490))))) (node (node (node (node (node (lf 155659) (lf 1144037459580928096) (lf 155659) (lf 155659)) (node (lf 1369121227708629008) (lf 9371954898024021098554) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9224371956933029675162) (lf 127558584336488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3416479)) (node (node (lf 80999653353768227677749252) (lf 1008919572671741980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 13624729795) (lf 1135026961187029076) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 7969687072256372719630) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293511)) (node (node (lf 117657878806662) (lf 138546787287084) (lf 117657878806662) (lf 117657878806662)) (node (lf 44535388921925) (lf 1022399588180606988) (lf 44535388921925) (lf 44535388921925)) (node (lf 1663147) (lf 6936723453919357091866) (lf 1663147) (lf 1663147)) (lf 3391869)) (node (node (lf 12013854883) (lf 1008908577555300406) (lf 12013854883) (lf 12013854883)) (node (lf 8265082710607389065360) (lf 1022431475360464928) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 990900782289698876) (lf 2007157) (lf 2007157)) (lf 119855827861558))) (node (node (node (lf 1597587) (lf 138547391594616) (lf 1597587) (lf 1597587)) (node (lf 1548453) (lf 1144026463994544204) (lf 1548453) (lf 1548453)) (node (lf 69825498701915) (lf 675616914080448524) (lf 69825498701915) (lf 69825498701915)) (lf 3195157)) (node (node (lf 1187857) (lf 1144031961552699420) (lf 1187857) (lf 1187857)) (node (lf 56630687948871) (lf 981902374564741206) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 990874391325884436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408215)) (node (node (lf 14698111123) (lf 1135032458745249836) (lf 14698111123) (lf 14698111123)) (node (lf 8707800064226900869260) (lf 1022439170599796748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 846764695037116448) (lf 7449927759) (lf 7449927759)) (lf 8925921287)) (node (node (lf 1035923583015338118) (lf 138546787287094) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308434414017740820) (lf 1022425978204897318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800663) (lf 990910678565584966) (lf 8523800663) (lf 8523800663)) (lf 963872583899070522))) (node (node (node (lf 1171591) (lf 123151745122332) (lf 1171591) (lf 1171591)) (node (lf 94905178124558541550665770) (lf 1144026463994839116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245099727) (lf 990879888347234316) (lf 122610245099727) (lf 122610245099727)) (lf 3178789)) (node (node (lf 11879456909) (lf 139646433427484) (lf 11879456909) (lf 11879456909)) (node (lf 5973286983) (lf 1008926171352268890) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 990883187419037716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 10478020867438799962124) (lf 9297996778346138517550) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 114912858267791) (lf 1022420479438716948) (lf 114912858267791) (lf 114912858267791)) (node (lf 15638077617) (lf 8191291205416773091360) (lf 15638077617) (lf 15638077617)) (lf 139647037456412)) (node (node (lf 12550758563) (lf 1035953265466703926) (lf 12550758563) (lf 12550758563)) (node (lf 122609976533143) (lf 1022435875286089788) (lf 122609976533143) (lf 122609976533143)) (lf 1040507) (lf 113258758340686))) (node (node (node (lf 109960827551876) (lf 123151745204252) (lf 109960827551876) (lf 109960827551876)) (node (lf 16980091067) (lf 9298167932724164952142) (lf 16980091067) (lf 16980091067)) (node (lf 6510338081) (lf 891789696731430924) (lf 6510338081) (lf 6510338081)) (lf 3260721)) (node (node (lf 12013723795) (lf 1026922976333217836) (lf 12013723795) (lf 12013723795)) (node (lf 15638077641) (lf 9298194964217533874272) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 693636810148102166) (lf 909355) (lf 909355)) (lf 3285391)) (node (node (lf 122056529330318) (lf 9371909855430677545006) (lf 122056529330318) (lf 122056529330318)) (node (lf 12396644407632502259728) (lf 1022413882771505178) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 972868784883220518) (lf 811059) (lf 811059)) (lf 1008901982968873006)) (node (node (lf 91277957943850287122169894) (lf 1008908577555513402) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709622509769) (lf 1044959921273897028) (lf 123709622509769) (lf 123709622509769)) (lf 8523735135) (lf 117656670634070)))) (node (node (node (node (lf 1138821) (lf 125353252028516) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 1035930176930496570) (lf 1466419) (lf 1466419)) (node (lf 123709890977997) (lf 6493893502061884063756) (lf 123709890977997) (lf 123709890977997)) (lf 3178761)) (node (node (lf 112159649513604) (lf 1144027563506122780) (lf 112159649513604) (lf 112159649513604)) (node (lf 55531042021443) (lf 123153356161108) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013430876934635680) (lf 7674566188674247294990) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457357)) (node (node (lf 2214797333) (lf 1135024762163740716) (lf 2214797333) (lf 2214797333)) (node (lf 12249124497688531386380) (lf 1022408384273760268) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 990895282449776666) (lf 7315693645) (lf 7315693645)) (lf 3506557)) (node (node (lf 55528357437477) (lf 112158239719478) (lf 55528357437477) (lf 55528357437477)) (node (lf 5704933395) (lf 138003474546720) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 999906875724562494) (lf 8389566565) (lf 8389566565)) (lf 126452763508790))) (node (node (node (lf 106501) (lf 139646903238776) (lf 106501) (lf 106501)) (node (lf 2007205) (lf 9371909871923351961676) (lf 2007205) (lf 2007205)) (node (lf 52232909938767) (lf 6936669403027247153164) (lf 52232909938767) (lf 52232909938767)) (lf 3227927)) (node (node (lf 5435957263) (lf 1144034160575987740) (lf 5435957263) (lf 5435957263)) (node (lf 118211393151171) (lf 1008923972329013334) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 7231817312605183361044) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178841)) (node (node (lf 981886983751221386) (lf 1144040757645852716) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1695823) (lf 1022408384407977998) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 990895282852429856) (lf 7449731119) (lf 7449731119)) (lf 9060384796)) (node (node (lf 2751782949) (lf 1035945568885194806) (lf 2751782949) (lf 2751782949)) (node (lf 52232775720983) (lf 1044959919260631078) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 8191327260602071187536) (lf 7986667575) (lf 7986667575)) (lf 1035930177802911802))) (node (node (node (lf 204817) (lf 95661135872028) (lf 204817) (lf 204817)) (node (lf 94905178124557991190806554) (lf 1144027563506171982) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967070927) (lf 747674508118507532) (lf 14967070927) (lf 14967070927)) (lf 3227943)) (node (node (lf 14027202705) (lf 1008901980485435436) (lf 14027202705) (lf 14027202705)) (node (lf 7047028805) (lf 9298185953719744233562) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 990895282047123476) (lf 66527500738601) (lf 66527500738601)) (lf 3359079)) (node (node (lf 10805797007) (lf 9371864819434403758126) (lf 10805797007) (lf 10805797007)) (node (lf 122609439662223) (lf 1044959918052671508) (lf 122609439662223) (lf 122609439662223)) (node (lf 130857723101360) (lf 8560036937906308562980) (lf 130857723101360) (lf 130857723101360)) (lf 123154362794028)) (node (node (lf 24741897609229) (lf 138546787582006) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076770979996205891734) (lf 1044959920737026108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089211) (lf 119855693643860))) (node (node (node (lf 9597722763) (lf 1008908577555300380) (lf 9597722763) (lf 9597722763)) (node (lf 69823216705591) (lf 1035941172046774350) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510223393) (lf 999876089398935564) (lf 6510223393) (lf 6510223393)) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 1008918473160097836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5167996995) (lf 9372081019704308629600) (lf 5167996995) (lf 5167996995)) (node (lf 109412288176133264657432618) (lf 990895282181341206) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424627)) (node (node (lf 10625756950164750401552) (lf 9371927869829187059758) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027448525) (lf 124809334964250) (lf 14027448525) (lf 14027448525)) (node (lf 2056437) (lf 846773491130138672) (lf 2056437) (lf 2056437)) (lf 1135002772669693998)) (node (node (lf 91277957943849737030778894) (lf 8265105217603160948794) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159866687688) (lf 1022439174492110918) (lf 123159866687688) (lf 123159866687688)) (lf 140204511772910) (lf 1144031962157006934)))) (node (node (node (node (lf 1138823) (lf 1144039658604183652) (lf 1138823) (lf 1138823)) (node (lf 3959840787) (lf 1144016568390189114) (lf 3959840787) (lf 3959840787)) (node (lf 123160135155916) (lf 5903624713299868942348) (lf 123160135155916) (lf 123160135155916)) (lf 3293449)) (node (node (lf 9961593089371192508422) (lf 126450682986524) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 125907840311491) (lf 1135032458745249876) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 990888684574605326) (lf 811043) (lf 811043)) (lf 3244369)) (node (node (lf 32437539397651) (lf 1135026961187029036) (lf 32437539397651) (lf 32437539397651)) (node (lf 121510062301381) (lf 124803965501452) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 990899680496353306) (lf 7315497005) (lf 7315497005)) (lf 3408255)) (node (node (lf 125355399856260) (lf 981897974504865846) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430134419) (lf 1022408385884373028) (lf 14430134419) (lf 14430134419)) (node (lf 2072821) (lf 120960238354494) (lf 2072821) (lf 2072821)) (lf 138547391594550))) (node (node (node (lf 1155205) (lf 1144052852743716988) (lf 1155205) (lf 1155205)) (node (lf 34638307680279) (lf 1008918474770874444) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025195735) (lf 990876589812301836) (lf 123710025195735) (lf 123710025195735)) (lf 3244315)) (node (node (lf 3288604689) (lf 1144037459110920220) (lf 3288604689) (lf 3288604689)) (node (lf 7896134315035445444742) (lf 9298185951520720978006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 6936696429023057936404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835)) (node (node (lf 15944730714125) (lf 927837185984872494) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535523106831) (lf 1022425976594284558) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958063) (lf 999887084515213344) (lf 1958063) (lf 1958063)) (lf 126452897726492)) (node (node (lf 7046766629) (lf 1008926169741606966) (lf 7046766629) (lf 7046766629)) (node (lf 103367511432038939215151126) (lf 1022435874480783408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139654554501334) (lf 1144016568860000314))) (node (node (node (lf 598057) (lf 963865983540641820) (lf 598057) (lf 598057)) (node (lf 9224218816401005428890) (lf 963883578008715342) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587343) (lf 990888684440387596) (lf 17114587343) (lf 17114587343)) (lf 3440941)) (node (node (lf 1812111379) (lf 102258474139692) (lf 1812111379) (lf 1812111379)) (node (lf 13490512069) (lf 9371981937213971415130) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 120956211675156) (lf 15638241481) (lf 15638241481)) (lf 3506535)) (node (node (lf 14966595727) (lf 9371873826633658515502) (lf 14966595727) (lf 14966595727)) (node (lf 8781587041621250719886) (lf 1022424877619511318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958563) (lf 990899681167441956) (lf 958563) (lf 958563)) (lf 138547391594540)) (node (node (lf 33538124849165) (lf 918836586618650682) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332287348821) (lf 14764761150) (lf 53332287348821) (lf 53332287348821)) (lf 8389566573) (lf 8926462036))) (node (node (node (lf 10403045515) (lf 1008918473160097820) (lf 10403045515) (lf 10403045515)) (node (lf 1548449) (lf 1144027563506466894) (lf 1548449) (lf 1548449)) (node (lf 123710025212065) (lf 990910674673270796) (lf 123710025212065) (lf 123710025212065)) (lf 3473723)) (node (node (lf 10182728842672787832836) (lf 1008919572671741996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 5302214667) (lf 1144039658134372452) (lf 5302214667) (lf 5302214667)) (node (lf 1941675) (lf 990910675344359446) (lf 1941675) (lf 1941675)) (lf 3375481)) (node (node (lf 10625756950164750401552) (lf 1026916380605972526) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027448465) (lf 1022408385615937568) (lf 14027448465) (lf 14027448465)) (node (lf 2023651) (lf 120958090723376) (lf 2023651) (lf 2023651)) (lf 102263641554998)) (node (node (lf 792729753094504590) (lf 8265123232001670463546) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12765696389844703002650) (lf 1022439175163199568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 8523849849) (lf 1135026961791287386)))) (node (node (node (node (lf 1204363) (lf 1135033558995271782) (lf 1204363) (lf 1204363)) (node (lf 12550824083) (lf 9371873843126332932172) (lf 12550824083) (lf 12550824083)) (node (lf 138553499295948) (lf 7674512144379207122956) (lf 138553499295948) (lf 138553499295948)) (lf 3260685)) (node (node (lf 13892722831) (lf 981902372551442460) (lf 13892722831) (lf 13892722831)) (node (lf 1026930679425286276) (lf 138546787582036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 120955809021966) (lf 1859747) (lf 1859747)) (lf 3424597)) (node (node (lf 50031738707979) (lf 123153356161068) (lf 50031738707979) (lf 50031738707979)) (node (lf 121509793800333) (lf 1022435872064864268) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 990882088712699936) (lf 16980484325) (lf 16980484325)) (lf 3539327)) (node (node (lf 88859811120682653817520134) (lf 1144027563506122806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734814781461) (lf 124809335046180) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 122060555403326) (lf 8121147495) (lf 8121147495)) (lf 927843786745823290))) (node (node (node (lf 122887) (lf 102258474057756) (lf 122887) (lf 122887)) (node (lf 11437512784544503578646) (lf 9371972922318135263308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862871) (lf 720652910354235404) (lf 140202833862871) (lf 140202833862871)) (lf 3211553)) (node (node (lf 10805715087) (lf 126451891093532) (lf 10805715087) (lf 10805715087)) (node (lf 8486466157489704943750) (lf 1135024762164019286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 7969714097152671875092) (lf 135805189808295) (lf 135805189808295)) (lf 3539291)) (node (node (lf 33537319477269) (lf 1144009971319881774) (lf 33537319477269) (lf 33537319477269)) (node (lf 52232104534031) (lf 1044959917650018318) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718415) (lf 7674737335355692335136) (lf 17114718415) (lf 17114718415)) (lf 138547525812252)) (node (node (lf 3959808043) (lf 1035951066443415606) (lf 3959808043) (lf 3959808043)) (node (lf 135804653084887) (lf 882808889312575548) (lf 135804653084887) (lf 135804653084887)) (lf 8121131097) (lf 1144026464464650316))) (node (node (node (lf 1646727) (lf 95665565057052) (lf 1646727) (lf 1646727)) (node (lf 68723570860077) (lf 981897976518230094) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338137) (lf 7969840193544191967244) (lf 6510338137) (lf 6510338137)) (lf 3440943)) (node (node (lf 10403094675) (lf 138546787041324) (lf 10403094675) (lf 10403094675)) (node (lf 14027399365) (lf 1026943868396666976) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 7969885233938512265236) (lf 893003) (lf 893003)) (lf 3391851)) (node (node (lf 87971266216078) (lf 1144009971320127534) (lf 87971266216078) (lf 87971266216078)) (node (lf 1712209) (lf 124809334931478) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 990895283255083046) (lf 974931) (lf 974931)) (lf 95666437537838)) (node (node (lf 34637904994343) (lf 8265069188806141919290) (lf 34637904994343) (lf 34637904994343)) (node (lf 66526963769429) (lf 1022435875822960708) (lf 66526963769429) (lf 66526963769429)) (lf 1139548161054703804) (lf 139647037456468))) (node (node (node (lf 13624369291) (lf 1135019264605519900) (lf 13624369291) (lf 13624369291)) (node (lf 1597507) (lf 1135024762163740756) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 7305577264003856629774) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 10256632912558071889926) (lf 117653516222508) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14698537163) (lf 9372081023002843512934) (lf 14698537163) (lf 14698537163)) (node (lf 1958059) (lf 7674566195271317061658) (lf 1958059) (lf 1958059)) (lf 3473785)) (node (node (lf 3422855203) (lf 1135002771931463726) (lf 3422855203) (lf 3422855203)) (node (lf 123709085556881) (lf 124805307678752) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 120958896029756) (lf 1859795) (lf 1859795)) (lf 8926167094)) (node (node (lf 1450033) (lf 8412724206189379584058) (lf 1450033) (lf 1450033)) (node (lf 122610379350227) (lf 138003475005528) (lf 122610379350227) (lf 122610379350227)) (lf 211114689265760) (lf 123154228772960))))) (node (node (node (node (node (lf 286731) (lf 1144037459715145824) (lf 286731) (lf 286731)) (node (lf 11879702673) (lf 1026922977675739194) (lf 11879702673) (lf 11879702673)) (node (lf 9224371956933029609626) (lf 1044959923018727518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3449251)) (node (node (lf 81000833945388945089052676) (lf 1026933971449659420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 14161600707) (lf 1144034160575987796) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 6493974567954688507918) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342663)) (node (node (lf 1677910037) (lf 139646433132588) (lf 1677910037) (lf 1677910037)) (node (lf 42336231399437) (lf 1022401787203895308) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023323630321834) (lf 747682204699901978) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 102262634922038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839167571) (lf 1022435873407041568) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 7969930291925018607676) (lf 8389599349) (lf 8389599349)) (lf 123154228576310))) (node (node (node (lf 1597603) (lf 138546787581959) (lf 1597603) (lf 1597603)) (node (lf 1548437) (lf 8486466156383682871372) (lf 1548437) (lf 1548437)) (node (lf 53332690001999) (lf 990874390789013516) (lf 53332690001999) (lf 53332690001999)) (lf 3277077)) (node (node (lf 1140973581) (lf 1008926169741606940) (lf 1140973581) (lf 1140973581)) (node (lf 98530627489893313900199942) (lf 9298140915524447191126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 5903651739295679725588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424599)) (node (node (lf 12550627467) (lf 1144039658134208556) (lf 12550627467) (lf 12550627467)) (node (lf 8707854109071898132620) (lf 1044959917515800588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 7231970441589584003104) (lf 7449927727) (lf 7449927727)) (lf 8925839388)) (node (node (lf 126455045701766) (lf 139646433132598) (lf 126455045701766) (lf 126455045701766)) (node (lf 12544308436063486509076) (lf 1022431475763118118) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800631) (lf 999920076843630662) (lf 8523800631) (lf 8523800631)) (lf 981886982408585274))) (node (node (node (lf 1237127) (lf 8053424156) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 9372081008709192351820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 8191075021639542636556) (lf 140202699612375) (lf 140202699612375)) (lf 3195173)) (node (node (lf 14026940557) (lf 1144052852273938460) (lf 14026940557) (lf 14026940557)) (node (lf 7047028807) (lf 9298167939321234718810) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 990888684977258516) (lf 1908841) (lf 1908841)) (lf 3424613)) (node (node (lf 10478020865789331144716) (lf 9371783754641110941742) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 131406606508239) (lf 1022424877485293588) (lf 131406606508239) (lf 131406606508239)) (node (lf 130857723298000) (lf 990910676015448096) (lf 130857723298000) (lf 130857723298000)) (lf 95666437472300)) (node (node (lf 12550758539) (lf 1135032458745249846) (lf 12550758539) (lf 12550758539)) (node (lf 9076798002144061571270) (lf 120958896332860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007707) (lf 1135020364721520718))) (node (node (node (lf 1006739467) (lf 8053506076) (lf 1006739467) (lf 1006739467)) (node (lf 16980091067) (lf 9371954909019137376334) (lf 16980091067) (lf 16980091067)) (node (lf 6510288977) (lf 936825693676224524) (lf 6510288977) (lf 6510288977)) (lf 3408183)) (node (node (lf 14161207443) (lf 102262634922028) (lf 14161207443) (lf 14161207443)) (node (lf 15638143177) (lf 9371981940512506298464) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 720658407912374294) (lf 811083) (lf 811083)) (lf 3482023)) (node (node (lf 122056126677134) (lf 8265123225404600696878) (lf 122056126677134) (lf 122056126677134)) (node (lf 12396644407632368042000) (lf 1022420479841370138) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 120957419634726) (lf 679987) (lf 679987)) (lf 1026916381478387758)) (node (node (lf 91277957880799342247591950) (lf 102262635135034) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 123159866687688) (lf 1022431477910601798) (lf 123159866687688) (lf 123159866687688)) (lf 8523604031) (lf 117656804851798)))) (node (node (node (node (lf 1204357) (lf 125353386246244) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 9298194943326812946490) (lf 3959873587) (lf 3959873587)) (node (lf 139103322218715) (lf 7305550241306580729868) (lf 139103322218715) (lf 139103322218715)) (lf 3211529)) (node (node (lf 112159850864772) (lf 117653516222492) (lf 112159850864772) (lf 112159850864772)) (node (lf 55531042054213) (lf 1135030259721961556) (lf 55531042054213) (lf 55531042054213)) (node (lf 827491) (lf 990879888481452046) (lf 827491) (lf 827491)) (lf 3490125)) (node (node (lf 5972893717) (lf 1144031961552699436) (lf 5972893717) (lf 5972893717)) (node (lf 12249124496039062568972) (lf 1022413881831981068) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693613) (lf 936833390257618970) (lf 7315693613) (lf 7315693613)) (lf 3539325)) (node (node (lf 10773096719422698307588) (lf 1135019264605519926) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107619411) (lf 999887084851019808) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 972886377069330494) (lf 8389566549) (lf 8389566549)) (lf 126452897726518))) (node (node (node (lf 172037) (lf 139646433427463) (lf 172037) (lf 172037)) (node (lf 2007189) (lf 981896877006602316) (lf 2007189) (lf 2007189)) (node (lf 69825364451415) (lf 693631312589963276) (lf 69825364451415) (lf 69825364451415)) (lf 3277079)) (node (node (lf 2214731789) (lf 1035951066443415580) (lf 2214731789) (lf 2214731789)) (node (lf 127007486173379) (lf 9298167937122211463254) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074083391570215076) (lf 7674539170375017906196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227993)) (node (node (lf 18143888236565) (lf 138546787581996) (lf 18143888236565) (lf 18143888236565)) (node (lf 52232238784587) (lf 1022413881966198798) (lf 52232238784587) (lf 52232238784587)) (node (lf 1958119) (lf 891800691847708704) (lf 1958119) (lf 1958119)) (lf 117656804573212)) (node (node (lf 3288670247) (lf 117655797940278) (lf 3288670247) (lf 3288670247)) (node (lf 48934106488855) (lf 1022424879364341808) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 999920078051590232) (lf 17114783975) (lf 17114783975)) (lf 102263507845178))) (node (node (node (lf 335889) (lf 837765192095219740) (lf 335889) (lf 335889)) (node (lf 1126003273486450858) (lf 8043744299713359953998) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17114587355) (lf 990883186882166796) (lf 17114587355) (lf 17114587355)) (lf 3260711)) (node (node (lf 7674638256168252850316) (lf 95665565057068) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 5973352521) (lf 9371972930014716657754) (lf 5973352521) (lf 5973352521)) (node (lf 13282196222757367775272) (lf 891794094777942036) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408231)) (node (node (lf 14966595739) (lf 927837186387722286) (lf 14966595739) (lf 14966595739)) (node (lf 131405532684431) (lf 1022405086409916438) (lf 131405532684431) (lf 131405532684431)) (node (lf 130857454665904) (lf 990895283120865316) (lf 130857454665904) (lf 130857454665904)) (lf 125353251864620)) (node (node (lf 33538393350181) (lf 139646433427510) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076798002144061472918) (lf 124807723647038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056411) (lf 123154228576340))) (node (node (node (lf 10403029131) (lf 102262634922012) (lf 10403029131) (lf 10403029131)) (node (lf 69823216705583) (lf 9298194954321929224270) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738332016672) (lf 1044912086343729164) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359035)) (node (node (lf 1220629) (lf 112158239719468) (lf 1220629) (lf 1220629)) (node (lf 6107537483) (lf 1035953266674679908) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 120956345892886) (lf 1958125) (lf 1958125)) (lf 3473779)) (node (node (lf 1297089471455658008) (lf 1008901982096457774) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 114912858316945) (lf 138003474497562) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007267) (lf 990895283926171696) (lf 2007267) (lf 2007267)) (lf 1144009971790233646)) (node (node (lf 97318524510375) (lf 963872582892437562) (lf 97318524510375) (lf 97318524510375)) (node (lf 15034163400) (lf 1044959921408114758) (lf 15034163400) (lf 15034163400)) (lf 140204511772894) (lf 1035947770123173978)))) (node (node (node (node (lf 1204359) (lf 1144039658738401380) (lf 1204359) (lf 1204359)) (node (lf 1532083) (lf 9372080998813587701818) (lf 1532083) (lf 1532083)) (node (lf 138553499295962) (lf 6936642381429482881036) (lf 138553499295962) (lf 138553499295962)) (lf 3326217)) (node (node (lf 9961593105863934074886) (lf 8053751836) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 125907840344261) (lf 1144039658134208596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 846754799432466446) (lf 1876195) (lf 1876195)) (lf 3260753)) (node (node (lf 32437539397643) (lf 1144034160575987756) (lf 32437539397643) (lf 32437539397643)) (node (lf 114912724033677) (lf 1022424876948422668) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 7969930273233320935450) (lf 1941733) (lf 1941733)) (lf 3441023)) (node (node (lf 1368103) (lf 1008919572671742006) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 1022420480512458788) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 999913472794427454) (lf 2007269) (lf 2007269)) (lf 138547525812278))) (node (node (node (lf 1220741) (lf 1144052852273938439) (lf 1220741) (lf 1220741)) (node (lf 30239992635415) (lf 9298167931624653324364) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 8191048000041778364428) (lf 123710025195727) (lf 123710025195727)) (lf 3277083)) (node (node (lf 5436088337) (lf 125352379449372) (lf 5436088337) (lf 5436088337)) (node (lf 8486430125394151096454) (lf 9371972927815693402198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 720657308400746516) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440987)) (node (node (lf 33537051025429) (lf 1008901980485500974) (lf 33537051025429) (lf 33537051025429)) (node (lf 52232238784527) (lf 1022431474152505358) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 7674728328156437577760) (lf 17114718439) (lf 17114718439)) (lf 8926461980)) (node (node (lf 1400875) (lf 119854821228598) (lf 1400875) (lf 1400875)) (node (lf 103367511432038389123694614) (lf 124809335144496) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121147497) (lf 1144016568994218042))) (node (node (node (lf 79791760605869320014184452) (lf 981880382318559260) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1126002723126591642) (lf 9298122896727891165262) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9371954918371161194702) (lf 846753699920838668) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3457325)) (node (node (lf 3422724115) (lf 123151745204268) (lf 3422724115) (lf 3422724115)) (node (lf 14027399367) (lf 1135026961187274842) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542600) (lf 999880487445446676) (lf 128108541542600) (lf 128108541542600)) (lf 3539303)) (node (node (lf 14966546583) (lf 1008901980485746734) (lf 14966546583) (lf 14966546583)) (node (lf 8781650092566125297806) (lf 1022425977131155478) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958547) (lf 990888686185218086) (lf 958547) (lf 958547)) (lf 138547525812268)) (node (node (lf 90673421238059478307651596) (lf 9298077849736501100602) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526426882133) (lf 15235514430) (lf 66526426882133) (lf 66526426882133)) (lf 8389500989) (lf 138547391594580))) (node (node (node (lf 11476787339) (lf 1026932871938015260) (lf 11476787339) (lf 11476787339)) (node (lf 12685025441) (lf 9372081009808703979598) (lf 12685025441) (lf 12685025441)) (node (lf 123710025179345) (lf 8191327223218675843084) (lf 123710025179345) (lf 123710025179345)) (lf 3506491)) (node (node (lf 83418980732527781374738436) (lf 113257751363628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13893214411) (lf 9372081021903331885156) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 999920073622405142) (lf 1958115) (lf 1958115)) (lf 3408249)) (node (node (lf 1319057) (lf 9298185929530488422446) (lf 1319057) (lf 1319057)) (node (lf 123709085556937) (lf 1022413883174158368) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 999895880608235568) (lf 2023635) (lf 2023635)) (lf 112159112134710)) (node (node (lf 1071953480082866342) (lf 981886981401952314) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12765696389844702937114) (lf 1044959922079203408) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 8523849825) (lf 1135026961925505114)))) (node (node (node (node (lf 1335435) (lf 1144040758115811430) (lf 1335435) (lf 1335435)) (node (lf 1548467) (lf 963882476215369804) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 990873291277369356) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 11745222795) (lf 1008923970718318620) (lf 11745222795) (lf 11745222795)) (node (lf 1026932878448541828) (lf 139646433427540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 999877188910563342) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 10404368996933625331722) (lf 1135030259721961516) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 130306960629901) (lf 120955675107340) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 990883188224344096) (lf 15906676941) (lf 15906676941)) (lf 3178881)) (node (node (lf 88859811120685952419553286) (lf 117653516222518) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933972254741) (lf 1044959919126413348) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 7969930296323065118788) (lf 8121147479) (lf 8121147479)) (lf 927843786880041018))) (node (node (node (lf 188423) (lf 113254932512796) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 9298194953222417596492) (lf 1531963) (lf 1531963)) (node (lf 15101321431) (lf 7231844329804901122060) (lf 15101321431) (lf 15101321431)) (lf 3244321)) (node (node (lf 11879456911) (lf 1135033558256893980) (lf 11879456911) (lf 11879456911)) (node (lf 1646665) (lf 1144031961552978006) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 990879888884105236) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 33537319477261) (lf 7600896323561772761134) (lf 33537319477261) (lf 33537319477261)) (node (lf 52232104501263) (lf 1022401787740766228) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 8191246169420499304480) (lf 17114718383) (lf 17114718383)) (lf 139646432673797)) (node (node (lf 11745452195) (lf 123153356161078) (lf 11745452195) (lf 11745452195)) (node (lf 135804250415303) (lf 1022425979681292348) (lf 135804250415303) (lf 135804250415303)) (lf 8121032793) (lf 1144026464598868044))) (node (node (node (lf 1187973) (lf 1135002771930857500) (lf 1187973) (lf 1187973)) (node (lf 68723570860061) (lf 9298140911126400680014) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690018337) (lf 990895281510252556) (lf 53332690018337) (lf 53332690018337)) (lf 3457327)) (node (node (lf 12013707411) (lf 139646432886828) (lf 12013707411) (lf 12013707411)) (node (lf 14564270277) (lf 9298185957018279116896) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 990910675210141716) (lf 892971) (lf 892971)) (lf 3441003)) (node (node (lf 999887088542466190) (lf 8265105211006091182126) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 53331750412365) (lf 1022439171270885398) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 882796790993633318) (lf 974899) (lf 974899)) (lf 837765197128482862)) (node (node (lf 26941189316623) (lf 927843785873408058) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526426865689) (lf 124809335308356) (lf 66526426865689) (lf 66526426865689)) (lf 1139548161054572732) (lf 1008923973335646294))) (node (node (node (lf 1155085) (lf 1144026463994478620) (lf 1155085) (lf 1155085)) (node (lf 4765294659) (lf 1144031961552699476) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 990873291411587086) (lf 123709890961569) (lf 123709890961569)) (lf 3162439)) (node (node (lf 10256777027746147745798) (lf 123151745450028) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14698504387) (lf 1144052852273938552) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 7969714100451206758426) (lf 1859787) (lf 1859787)) (lf 3187075)) (node (node (lf 11208532131) (lf 1144009971320422446) (lf 11208532131) (lf 11208532131)) (node (lf 14027432081) (lf 1022424878290599968) (lf 14027432081) (lf 14027432081)) (node (lf 1859763) (lf 999902477678002236) (lf 1859763) (lf 1859763)) (lf 117656670355510)) (node (node (lf 26941189365801) (lf 8486511182484352008250) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610379350171) (lf 1022439175700070488) (lf 122610379350171) (lf 122610379350171)) (lf 211114555015264) (lf 123154362990688))))) (node (node (node (node (node (lf 286739) (lf 1035953267547095140) (lf 286739) (lf 286739)) (node (lf 1450159) (lf 9298185936127558189114) (lf 1450159) (lf 1450159)) (node (lf 9224362949183415074970) (lf 5682236762817187397644) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3514795)) (node (node (lf 79174300680324) (lf 113257751363612) (lf 79174300680324) (lf 79174300680324)) (node (lf 8338874188302428700867) (lf 1026943867054456916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714698912) (lf 7231844330904412749838) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375437)) (node (node (lf 2214797335) (lf 1008923970718318636) (lf 2214797335) (lf 2214797335)) (node (lf 44535388872717) (lf 1022405085738827788) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 990888685379911706) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 1351717) (lf 1135009369000722486) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 120957017284640) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 990910677894496316) (lf 8121131109) (lf 8121131109)) (lf 123154362794038))) (node (node (node (lf 7158066364012550996100) (lf 138547525812344) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2007229) (lf 963882478497087564) (lf 2007229) (lf 2007229)) (node (lf 69825498701911) (lf 5903651734897633214476) (lf 69825498701911) (lf 69825498701911)) (lf 3162391)) (node (node (lf 2214731791) (lf 119854821228572) (lf 2214731791) (lf 2214731791)) (node (lf 98531217821732469624815622) (lf 9371927891819419615318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 6936669407425293664276) (lf 128108474179749) (lf 128108474179749)) (lf 3473751)) (node (node (lf 14698111115) (lf 126451891093548) (lf 14698111115) (lf 14698111115)) (node (lf 8707854107422429315212) (lf 1022405085873045518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 7674692299359418548256) (lf 8523735119) (lf 8523735119)) (lf 8925921308)) (node (node (lf 126455515504774) (lf 981902372551442486) (lf 126455515504774) (lf 126455515504774)) (node (lf 1761367) (lf 1022435873809694758) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 1044956073117417542) (lf 7986798679) (lf 7986798679)) (lf 1008908580038639674))) (node (node (node (lf 1368199) (lf 138546786959388) (lf 1368199) (lf 1368199)) (node (lf 94905178124558541550600218) (lf 113257751412814) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070935) (lf 8560009903114404757516) (lf 14967070935) (lf 14967070935)) (lf 3227941)) (node (node (lf 11879587985) (lf 95661135872044) (lf 11879587985) (lf 11879587985)) (node (lf 5436416069) (lf 9371954915616207143002) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 846758097967349780) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)) (node (node (lf 10478020867438799912972) (lf 918829989548884014) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 122609573945487) (lf 1022435872601735188) (lf 122609573945487) (lf 122609573945487)) (node (lf 130857723297968) (lf 8191327234213792120864) (lf 130857723297968) (lf 130857723297968)) (lf 8925921324)) (node (node (lf 837765199679471754) (lf 1144039658134208566) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8191327264458147414166) (lf 124809335242812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675) (lf 1135020364855738446))) (node (node (node (lf 1812045835) (lf 138546787041308) (lf 1812045835) (lf 1812045835)) (node (lf 2072765) (lf 1026933972792016974) (lf 2072765) (lf 2072765)) (node (lf 53332287299617) (lf 972854491232059404) (lf 53332287299617) (lf 53332287299617)) (lf 3424567)) (node (node (lf 12013756563) (lf 1135009369000722476) (lf 12013756563) (lf 12013756563)) (node (lf 1663051) (lf 1135030259722158176) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 990879889018322966) (lf 811051) (lf 811051)) (lf 3359091)) (node (node (lf 1318945) (lf 981880384332185646) (lf 1318945) (lf 1318945)) (node (lf 114912858317001) (lf 1022424877887946778) (lf 114912858317001) (lf 114912858317001)) (node (lf 111830139851395718072385586) (lf 999890383050096678) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 95666438078510)) (node (node (lf 91277957943850287122169870) (lf 1135009369000935482) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15034163414) (lf 1022435875957178438) (lf 15034163414) (lf 15034163414)) (lf 115457101795695841518534718) (lf 1135024762902249558)))) (node (node (node (node (lf 1335429) (lf 1135032459349426276) (lf 1335429) (lf 1335429)) (node (lf 3691405347) (lf 9371981919621785370682) (lf 3691405347) (lf 3691405347)) (node (lf 139103322218701) (lf 990869992742436876) (lf 139103322218701) (lf 139103322218701)) (lf 3227913)) (node (node (lf 1171471) (lf 123151745450012) (lf 1171471) (lf 1171471)) (node (lf 55531042086981) (lf 1144037459110920276) (lf 55531042086981) (lf 55531042086981)) (node (lf 843875) (lf 8191075022739054264334) (lf 843875) (lf 843875)) (lf 3440975)) (node (node (lf 5972959257) (lf 1008926169741606956) (lf 5972959257) (lf 5972959257)) (node (lf 12249124497688531337228) (lf 846753702403866636) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501005) (lf 972862187813453850) (lf 8389501005) (lf 8389501005)) (lf 3359103)) (node (node (lf 10773348921001831055364) (lf 1144026463994478646) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698602707) (lf 1022439171941974048) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 120959567183934) (lf 7852564565) (lf 7852564565)) (lf 8926462006))) (node (node (node (lf 303109) (lf 139647037456504) (lf 303109) (lf 303109)) (node (lf 1098981675118133396) (lf 9298140910026889052236) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 69825364451407) (lf 7674539165976971395084) (lf 69825364451407) (lf 69825364451407)) (lf 3326231)) (node (node (lf 3288473613) (lf 123153356161052) (lf 3288473613) (lf 3288473613)) (node (lf 127008023044291) (lf 9371954913417183887446) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 990876590349172756) (lf 57731273252903) (lf 57731273252903)) (lf 3342681)) (node (node (lf 18143888236557) (lf 139646433427500) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535523139599) (lf 1022420479036063758) (lf 44535523139599) (lf 44535523139599)) (node (lf 2089199) (lf 936836688792502304) (lf 2089199) (lf 2089199)) (lf 123154362794012)) (node (node (lf 7046766631) (lf 1135024762163740726) (lf 7046766631) (lf 7046766631)) (node (lf 52232641372183) (lf 1022425978875985968) (lf 52232641372183) (lf 52232641372183)) (lf 17114783959) (lf 1135009369605242938))) (node (node (node (lf 598033) (lf 927837185984806940) (lf 598033) (lf 598033)) (node (lf 1126003273486450842) (lf 8265105228598277226574) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967038159) (lf 8560036924712169029644) (lf 14967038159) (lf 14967038159)) (lf 3309863)) (node (node (lf 1204243) (lf 1135002771930857516) (lf 1204243) (lf 1204243)) (node (lf 7047094345) (lf 1035947769116541018) (lf 7047094345) (lf 7047094345)) (node (lf 15638257893) (lf 936830091722735636) (lf 15638257893) (lf 15638257893)) (lf 3424615)) (node (node (lf 10805764239) (lf 927837188803641390) (lf 10805764239) (lf 10805764239)) (node (lf 8781650092566125297862) (lf 1022408384944848918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 129757943038128) (lf 8191201135623248773156) (lf 129757943038128) (lf 129757943038128)) (lf 8926461996)) (node (node (lf 26941055082509) (lf 1144052852273938486) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798001593970114710) (lf 124808529051710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379) (lf 125353251864660))) (node (node (node (lf 11476770955) (lf 1135009369000722460) (lf 11476770955) (lf 11476770955)) (node (lf 69823216672815) (lf 9371981930616901648462) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025212121) (lf 7969876222341210996748) (lf 123710025212121) (lf 123710025212121)) (lf 3391803)) (node (node (lf 46731190509587) (lf 1135019264605519916) (lf 46731190509587) (lf 46731190509587)) (node (lf 5167996939) (lf 9371981942711529554020) (lf 5167996939) (lf 5167996939)) (node (lf 1941731) (lf 7969885235038023893014) (lf 1941731) (lf 1941731)) (lf 3506547)) (node (node (lf 1297089471455658000) (lf 9298167915131978907694) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14027448521) (lf 1044959918455324698) (lf 14027448521) (lf 14027448521)) (node (lf 2007251) (lf 8191201142220318539824) (lf 2007251) (lf 2007251)) (lf 1144009971924451374)) (node (node (lf 97318524510351) (lf 9298122885732774887482) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794139) (lf 1022435876628267088) (lf 1794139) (lf 1794139)) (lf 140204511707358) (lf 119854821228551)))) (node (node (node (node (lf 1335431) (lf 126452763656294) (lf 1335431) (lf 1335431)) (node (lf 1466515) (lf 927853681478058060) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520908) (lf 666609714825691148) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3195149)) (node (node (lf 9731956875) (lf 138546787287068) (lf 9731956875) (lf 9731956875)) (node (lf 918844288368394372) (lf 1135033558256894036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 990895281644470286) (lf 1892579) (lf 1892579)) (lf 3342673)) (node (node (lf 50031738724379) (lf 1026943867054456876) (lf 50031738724379) (lf 50031738724379)) (node (lf 121510062301325) (lf 1022425976460066828) (lf 121510062301325) (lf 121510062301325)) (node (lf 2072813) (lf 990910675612794906) (lf 2072813) (lf 2072813)) (lf 3473791)) (node (node (lf 56628540203047) (lf 113257751363638) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569875) (lf 1022424878559035428) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 120960775290942) (lf 2023543) (lf 2023543)) (lf 139646903238710))) (node (node (node (lf 1351813) (lf 1144052852877934716) (lf 1351813) (lf 1351813)) (node (lf 34638307581975) (lf 9371954907919625748556) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321435) (lf 6493974566855176880140) (lf 15101321435) (lf 15101321435)) (lf 3490077)) (node (node (lf 5436219409) (lf 1135032458745249820) (lf 5436219409) (lf 5436219409)) (node (lf 8486466154191170060422) (lf 9298194958719975735382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 7231844334202947633172) (lf 131407277777095) (lf 131407277777095)) (lf 3473755)) (node (node (lf 33537051025421) (lf 95665565122606) (lf 33537051025421) (lf 33537051025421)) (node (lf 61028331806735) (lf 1022435872199081998) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911055) (lf 7969876233336327274528) (lf 16040911055) (lf 16040911055)) (lf 9060679708)) (node (node (lf 3154485291) (lf 1135026961187029046) (lf 3154485291) (lf 3154485291)) (node (lf 119311441748119) (lf 1022439173015715888) (lf 119311441748119) (lf 119311441748119)) (lf 8121147481) (lf 1135019265209892940))) (node (node (node (lf 1106053) (lf 1008901980485435420) (lf 1106053) (lf 1106053)) (node (lf 1548349) (lf 9371909873022863589454) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 7231970430594467725324) (lf 1843297) (lf 1843297)) (lf 3359023)) (node (node (lf 1812127763) (lf 125351036895276) (lf 1812127763) (lf 1812127763)) (node (lf 14564270279) (lf 1144034160576233562) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 990899680093700116) (lf 893027) (lf 893027)) (lf 3309929)) (node (node (lf 14966546575) (lf 95665565368366) (lf 14966546575) (lf 14966546575)) (node (lf 8781650092566125265038) (lf 1022431474689376278) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958515) (lf 8560081975002093977638) (lf 958515) (lf 958515)) (lf 139646903238700)) (node (node (lf 90673421238057828838834188) (lf 9371864826031473524794) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526963769431) (lf 1022425980218163268) (lf 66526963769431) (lf 66526963769431)) (lf 14020088513050675347516) (lf 138547525812308))) (node (node (node (lf 13624270987) (lf 1035940071326973980) (lf 13624270987) (lf 13624270987)) (node (lf 1450145) (lf 1008923970718318676) (lf 1450145) (lf 1450145)) (node (lf 123710025179297) (lf 999920072951316492) (lf 123710025179297) (lf 123710025179297)) (lf 3522875)) (node (node (lf 10000416900) (lf 1135020364117164076) (lf 10000416900) (lf 10000416900)) (node (lf 13758980291) (lf 1135033558257041510) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 6936696432321592819738) (lf 2056431) (lf 2056431)) (lf 3424633)) (node (node (lf 1843361) (lf 9371972905825460846638) (lf 1843361) (lf 1843361)) (node (lf 14027432137) (lf 846764697520144416) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 7969876242132420296752) (lf 2023603) (lf 2023603)) (lf 113258623778870)) (node (node (lf 1071953480082866318) (lf 9298140900131284402234) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12765696388194831515674) (lf 120960775381080) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 8523817057) (lf 1144034161046044762)))) (node (node (node (node (lf 1597579) (lf 1144040758250029158) (lf 1597579) (lf 1597579)) (node (lf 1466533) (lf 112158239785036) (lf 1466533) (lf 1466533)) (node (lf 53332690034775) (lf 8191020978444014092300) (lf 53332690034775) (lf 53332690034775)) (lf 3244303)) (node (node (lf 13892968591) (lf 117655797940252) (lf 13892968591) (lf 13892968591)) (node (lf 1026932878649892996) (lf 1144052852273938516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 7969876223440722624526) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 10404369013426299748362) (lf 1144037459110920236) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8707854109071898132676) (lf 124809334849548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 7674638256163890004000) (lf 16980484301) (lf 16980484301)) (lf 3277185)) (node (node (lf 127005338427555) (lf 123151745450038) (lf 127005338427555) (lf 127005338427555)) (node (lf 12544308436063486623812) (lf 1022420480646676518) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147447) (lf 8191327254005001420868) (lf 8121147447) (lf 8121147447)) (lf 102263507550266))) (node (node (node (lf 319495) (lf 5637505052) (lf 319495) (lf 319495)) (node (lf 34638710399003) (lf 9371981929517390020684) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321423) (lf 7674566187574735667212) (lf 15101321423) (lf 15101321423)) (lf 3277089)) (node (node (lf 14026940559) (lf 1144040757645852700) (lf 14026940559) (lf 14026940559)) (node (lf 4899528773) (lf 9372081014206750490710) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 8191075026037589147668) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490145)) (node (node (lf 33537050976269) (lf 8264979110216524578862) (lf 33537050976269) (lf 33537050976269)) (node (lf 100949364644900102929465414) (lf 1022405086275698708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 7969930276531855818784) (lf 16040714415) (lf 16040714415)) (lf 139646903238684)) (node (node (lf 12550791339) (lf 1135030259721961526) (lf 12550791339) (lf 12550791339)) (node (lf 119311441649815) (lf 1022431477239513148) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466164312) (lf 113258623828046))) (node (node (node (lf 1646725) (lf 1144009971319816220) (lf 1646725) (lf 1646725)) (node (lf 68723570745373) (lf 9371927887421373104206) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338129) (lf 8191201122429109239820) (lf 6510338129) (lf 6510338129)) (lf 3178801)) (node (node (lf 14161191059) (lf 927843783054671916) (lf 14161191059) (lf 14161191059)) (node (lf 15638012101) (lf 9371972933313251541088) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 8191327227616722354196) (lf 909411) (lf 909411)) (lf 3457387)) (node (node (lf 122056529363094) (lf 963865985822670894) (lf 122056529363094) (lf 122056529363094)) (node (lf 44535523155985) (lf 1044959918186889238) (lf 44535523155985) (lf 44535523155985)) (node (lf 1007699) (lf 891803990382592038) (lf 1007699) (lf 1007699)) (lf 837765197262700590)) (node (node (lf 34637904994319) (lf 9298086856935755857978) (lf 34637904994319) (lf 34637904994319)) (node (lf 103971162662587912732344344) (lf 120959433400388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1139548160517701820) (lf 1026938371845161046))) (node (node (node (lf 42334217707533) (lf 113255335444508) (lf 42334217707533) (lf 42334217707533)) (node (lf 13356277955) (lf 1008926169741606996) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 6125012664882062114830) (lf 123709890896033) (lf 123709890896033)) (lf 3227975)) (node (node (lf 84023517546404981246148614) (lf 125351037141036) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14698504331) (lf 1022395190134030348) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 990879889286758426) (lf 1859755) (lf 1859755)) (lf 3219847)) (node (node (lf 11476967587) (lf 9372080992216517935150) (lf 11476967587) (lf 11476967587)) (node (lf 15101206729) (lf 891800693793931296) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 7969876248729490063420) (lf 1728691) (lf 1728691)) (lf 117656804573238)) (node (node (lf 26941189365777) (lf 1008908579166224442) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510733439179) (lf 1044959922616074328) (lf 121510733439179) (lf 121510733439179)) (lf 3162371) (lf 1135030260326170720))))))
set_option maxRecDepth 524288 in
private def p22854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68602381a0834b011c0d241a9808e06a215bc049056d0aee02482ba856b012415a42b380920aca15cc04905710a0e02482828bdb172c2f645eb8b9617aa2f8c5cb0be1069e02381a6832700dc0c944058b9a1012201c5cd080510262e684088803173420044078b9a101a2eec5c90bb9022e019808a830b126c0c2428789320a1a07bc03501ed028602180a08987125c2614103808a040a044c03301110236019808c8957125425544c1892e130225fc497097d12f624b84bc853300e414c429780720a5a14ec03905390a6e01c829a853f00e414f424d8b9e0932127c5cf049d094e2e78252895b125425645df8b92177a2edc5c90bb517662e485d89d4f17047534ea58b823a920d1c047034536161f484888bff17fc004407780ee1412142c2b709320a142c0439389fe07140e1858107230e441c980269a4f361469384651a51361623584691b093a9e2e285c713ed3a962e285c315b13a8e7518429084e2952751ca6308622ab2750cc6919a604e46984e9f85ae0b741434e9d825a04e46194e9b8a620bd41aa4e99891605342414e978a620dac2a543738a620dcc2a5466d8b8219b271cc26d04d21e5a259c48f0965378e2e08e38896714942d484b28cdb378c33644b3832e12ca304c6090cd93a562c585090baf17042eb46558dca1952749c2f11b6d3a460998b609d1f14c41b8854a99ef0e3421683f28d231b943484c39985630e40998cf6985704b409c8c2a9d1b171c0dd82690485381e27d854a83d314942d481971c0e07a232bc7110cad2eae0d58baa9d1714c41b885449d1314b425f4e878a5e17aa742c533040e151a363c6e50d8d3a0e29084b08c1f1bc430780549d031a5c0b586790c8139fe1b18e579cae015273ec6c50df21c1a733c10f08d20b240b88e6707c139ee35586278dfa189a73cc6d10d6d1ba638286e90acd39960b586ff9cca18aa311c6ff0c4537de2b385d71bee1b9a73bc63d02e139d631e81729ce7034407e4e719ce2107c210842314ad39c67388a6508562aba738c42d085e293a737ca5908622a8252fcaa7084a297a526c42708522932736c38100c539ae13789429cbb261c72e89ce8ccf1be433346eb8df21bac2b346ad8de21ab230ec6fd0c3939a60b58e678d5a3996378863c9c9b39947268aa49ccb10b42188a5c9cc71b443394e6184d2273a353c5a707621a9c25846178dfe185a063c0c700c5397e1358e5d84da24e23abc75704b61eca72dc0c900c5396634c83a09caf183c37886929cab09c42a34e538c3e191e37886469ca3204c40a80629c9f02fc03146b98b4610b41c683f30d721b0433a8719048e138c2f34e4d885e2952725c20900c539260dc825b048d391e29981f69bbf172c6ef4e458cee19ec35d4e438b9616b429a85ea9c5338a42f546a58df21a92720c0cb00c538fe33d86769c7b19a4368c6e50da138ee2208dba9c73162c2eb4e37840e07da6fec5c704d637f271acdd10e0138ce1c6841f07e138162478e049c630a8c2584e27837e389a717c081051e0c32709c36b06a536d616f80629b67173c32882531b6a086410d8e128c631bf431846118c7e184402a46518b9e140c0e181c51b65182630486509c5b14642a24e2b8b9e17ba714c57704993866299854a9c23098c70846df8dbe13aa708c5cf0bbe17742798e188e0714cc0fa46bf8b9e15fc10c821b1c221022301c6030e0509462e781bf04a11ac638886b08c0f181c35f45ef8a5e17ba713c2630b9e09342b88e258a2e176a711c3d3076509562e78254879b173c0948e0a878f0f342ba83c6896b123c25a45e98b5e17a20d1c4970936068a36cc6090db213aa710c43d0911387e2eb84eb0e021c4436c4e1d8b9e094270dc20704f138662b8824c9c2f181c35c4e158e0a1aca709c2ff1c230bf40134dcf9b9e1aca707c6cf0e29383624c849b004d382e1c7844708111a2e372868a9c13027c0df81f69c0f12cc32dc65b0d9f1be436746db8db613aa702c2a309691a9e36886e50d4d380e1fa8e0189d61adc37286de9bff13ec27b824c9b7f36fc2f34dfd841a090a6fdc1bb041a092a6fcc6b11bef1c44380465d8dca1972308c6e30c2137d613f82b481bf0e3c20140dd81be03742c04df3842a09326f8c03500c537be0be819286930d246f782b9056e0d0413f831e9bdf0b4c16a831e86930d241414ded808e018a6f5c2f90a0937a602482d900c5021e01980868c8b1bfc3224de5808e37926f3c04702fa06926f2c1a5001e018a33ec6fd0cf90dd61ba80629bc7182438085d69bc3170433686750c12181c38086b907e60fd42aa84db0bad377e29e85ea9bbb172428d85910bb5376e17180629bb3135c2eb87010c1219b4373824309ce159a26bc4d709ba159c12186eb0df219c2302c28f0b1e020424684a50d8a181432986891b7a375e274830c9bab1a3427586070dc1374e0918127004d3746388866c9b9f180c3894db19b6210226e6c2ab004d36f62898dbc9b7f36fc1234dcb8a3e104a6e4c215045d12a624a84a89b8f173417c84069b8b0a4c0134dc38b9a0e3c22182fb080137062e6838f08860bec2044dbf8e2619be382866e9b7b02040eb46db8e0a1b6a6ddc5cb0bdd36e610682489b6f17141c383f08e1f1c443874db5880e15fc1294db3880e36c61ca8397004d0a0e14182ba9b5f109417482a3067d) (q (ReplayFast.packedGroup 6 0x3bfc12a46bf8afe1afa77fc5030386071426c4853899e12a2427c84f1c56214a724c2f506d63b8a427c84f10a7392442f484f909e214c42cc5af1d0d215628b82651e31213e20e8e4910be1104226845310ae2154427838d1c521ad4352838d1c86216c42c82a31e813926789885d0be6216a2a7ceff1c9115362a784ed0a993df628c83790a891bde24786f68d431a8438046bf88120bfc35f4f7b856216c41e24e758c1e39d27bcc50304a93dde0368e1c9eeb04a41274f7385f2382a7b8c2fb069d3dbe2198e309edb145c2ef4f138b263c4a7b5c4cf0a5a15127b4c52f1c753d9e29785e89ecb16f41cf4f138a2e3c4a7b1c6c70d6d3d8634686c89ebf0b7c14f4f5d84ce177228fc51f1e2905f60be81a09eb710cc1e244b781ee37221c9c2a1050d03962e7839281bb037407b40e3820603940718580865313b427c832286430ca42788320869b12dc1a682b480a713cc281832480a3014c028804d1cd20f7a7acc51509a93d5e23d854a8d0b165425643578d0a18ba1a8c35106ad3d5607d8007033123ee27684f906490c6618c83db07ae23ea18cc90107a62422188c311063214127a9c10d01a20eb407f4f518032018a7a7c6d10db9039e07385809e9b00646da4f4b81e6000c0154f4981b603da1e1c4a705350ace1a083c305653d1e03680889e5b03cc79680fc9e8b0bec22584089b9b04046e64db5807236d27a1c4a7053d3d062ce83d7083e0ec279fc20d0df13cf603480929e772f9c5d384af17fd3ce62cd86f89e6f06ec0f3472185a61c8279ac17901053cce25482950e413cc61c283a09e5f03040464f2d8c4618a2795c287004d3ca605c808c9e4f14a42f34f25837e377c2bb82549e47097c75bc58d1d6d3c861278e1d0aee13ec2f544a58a16129278fc2ed06193c760c3828909593c6e29b85b1056212f278cc5930bb53bae1318dff1dd6176a78bc59b0dd53c562c98f1384ce176a788c4dd0bad3c3e1c383f2894b0a3c2524393842a0e4c6f94f0d9b9e0fd2776c25d022e3bb2785c5b10b013b8e29b8ee29e1316542544f0780d6009a782cdbb09f637ca35cc1170d713c0e1ea83b29e030f541cf4eff8a1e3ae277ec197096638f671e82389df7123c2d486ea9df308541274c2b8a5630aa77bc1c51c3918460df8ee082d318440b44ef5891e16a47664ef3832a130a711c3851c453bc62738ecc9ddf08341224eed9bc20912775c4ed09e61bc26ffc5690ae237fc2f54ee98a7a06fc3784df99bf20fd26d2c3ad1b493b4e1c28ed29dcf0e141cf4e57842a16021b0ce5706c13b9603780869c630be47184ee385620d3a770c2611be51a4e33d86929dbf1b1c2504edd851e142c2c78385073e1a7434c86c70d2a12841d884c5054212f276dc1a102fa12aa76cc27f05653b5e2c3838d07aa37ea75ac40f1d693b5617284bc9da70f541d842958a3a0a542544ed18dd21c4a767c2570bad3b3670b85669bf70a3c6fd4ecb8c061bd2764c2e91c3d3b1e1e885be9d8b07dc0fc81bd03493b0e1c683d51b6e3b061d886a50d693afe0df824c9d7b131c6d8c50b1b6137ee6fd86fc9d771c4c70a86fc9d7337e42eb4eb78a22175a75ac51f0bb1081610280629d670bb43654eb18a7a36ea757c4a1073e1a7c36446ef86ba1bba756c5af1bbd3a0e0dd825d0bae38d41234e738d221ada724c38d1c670bb41f84e318816100270fc5c10376097470f4e2985e20fc26fdc39f1bb31a6c35a4dbf886636e61c784009b630a3c2504daf8376092a67bc68f0d4a0ec2615c1b70dbd0d4627c83508e4309fc15b47118db61b3237ec2ed1b6d1be62e08dd88d4f123c35346b98b8e1ae226cc5cd1b61135e26c84d683d3123c0f446f78b4e38c2378c5cb1c510d2602483488c0b144c30246ef8a4636ba376c13b18551b9e01e8e728dcb123c74146e38b8633da370c5c71c911b2e2e28e32896309a46fd42478b8e091a250c48d094103ce01680f2831f123c258418d805e063a041c02f031900ae0158082810b00ac04240ff807a03fa07ec03d01f903ee01e80fa812300ec04840938076024a04ac03b0129066e01f819a833300fc0cc419d807e067207ac02d01e91b062e38db8854f010415342a580820a9230ac7110c291a8638886ca8d2b1c4435040098dc60022326c6e30c99186e371861a8cc71b8c33146218dc61882340c6e30d2919fe37186808c971bc4325462b8de218aa33dc6f10cfd19ae33d866a8d531b04354469f8d821a7a346c6c10d1918de36086368dbf1b9436f46c58df21bda34dc6f90d351abe37c86c48cf319e435746978cf21a5a36bc6790e411a1633c86848d7b1af436b464f8d7a193a2ffc6fd0bfd159e37785668dbb1bb42b346158dce159a275c6e109d5184e36e84ea80ab185402a460d8c260152305c60d00a91806305805480131804004470584da14a42e18117037636fa33bc6770cf61c6c2f346b38e261c1435983f88487171c121424b8b8e092a122c5c7048909262e382488bcf170c2f343f58b8a0fd21fcc5c507f10fc62e283f087e717141f943f78b8a0fda251c48d0945129624684a49d3f126474f4e878b963a1a744c4971d113a6e1b58e9a9d2f146474b45ef8b9617ba712c5c91c4917a62e585e89d57030c0434df5809237d2704c53f1c11382e2e68e0a81bf173406f4df38b9e37ca754c06d010d) (ReplayFast.packedGroup 6 0x3c0282ec06d0255349608b90349993349409c8cc8a0b7039c09550598caa0752807c4371e82403c6e95001a00240d282bc67120ab0fdc27286eaa0a7412c81a505182660e8a827c5a70dd541361ea83a0a097171c35a86bb0dd638fc273824aa0930e1c17883f6a07f0bb481f436985ea0da2823c685208e12aa781c59d1e05411e16f8296a08b0bd41924deb8a3237aa821c5b11d114106040851303a940fe7009034a07b332c62e81391a5540ee28986dea07304fc69543f985e20fe21b4c36906a914762ca851ca06f095427d85030be215d42045035870e40ce17683f6a063030c0464dc589da13e418f428185020a7228ec51d09523714255502f8322009a816c0711d553b5602482af004d0fa61f48f8b1da940ae27c8408a05338041fb5027818a3aa20cfc19f004d40961c383f6a04701140218162a0432b5c539842b1579407e2e283870dd11afe09484370d7d03d62d5848f054603d42b38237076b1aa41da4dc58322371280ec5190a620bd474d834f1f120b4c191501b85ea146474d8f8906494066036808a896f12dc06d81931b9112de0c984b68cd308e40f1865d0cd13bfe0948efea02f225450f8081120126862cc85a513414056262901383f61532808c5090b16128a807c39505fa10021bdc51905f238c42bd850486eb0dec1ba500d8a6210d41aa500b8a2e3a1c2b485da9f67171c7d94e3d832e38f47bbc4c709653dbe1c78f6e80df022c0378f769cdb0dfc736500382ee09e207ac48f01e9000608580009ea300e47a84ec38b3a3b0a142c04905093f0628e90029dcf16347734e6581ae3992799c51d1e6537ee2c78dfa9f7f0834805401985b6006272dc0451cb53eee0558fc08c9f04243274f5985ca3d6273bc2fb1ced3cd60d58f3485230bdc1484fad825e3eea1a6c2d906991bde29186f69ed714547b542b385aa0aca373c1050dcd1b962d086e48963171c258465f815208047d6865e909b213c4264f8980d63efa03ac0bd00e90b4e1698f889db30b4c76c4df585a637d26f7c0371bdd402e0dc826b04850a562698294a013045c1fa500784fe12f2802c42f07e9400e2678f6b062612a247ec50711fa144478a8a8ca00339141244fff9b9e179a7fec2e507d93fee1e081029ff303140464ff785c20fa27fac22d01b902860d08021020501de05e80a100ea01da7a1c2df1e853d461bc83811ea20a5a7f9cfcd01ed3fc60618ea89fdf13ec28183589fab031418b8f4687872b1c2f98ac4862b3f5407b4025832600941e1429985020a5a00cc039018a0c540318019053102fe05f80a080f701ec03c85049fdb0d1c05f83829fd714c417a85190a09395e28782ed0611173e2e78e569fd30ba41844fe78932125c2bd8573078a3f9616a82b483f318743138093000603ea0f9c1f909f607ca7f1c44108a2293a7f0c45313b53f7e3378eee9fbb096c4354fdb840e391a7ecc52d09793f5e15184c70d4d36e62238db881d3145425540e781d2039a042c065014a02127eac015001a0b840314fc180d23f0201ec1070079022606280889d973b2c2df4fd381fe3f461ab82a69f9f0ff420a4fcd8036021a37fc6ff02e10a6e16f829a9f970b6415b4fc985ca0fa2060c0c1010d09fe13f82d3052d3f1e16082a49ccb041c73280fc9f8b0b8424083ea9f87003400a80628457002c0098062843f08ac10f858090ef185c43b416980c20fb201ec03d02d103d637486cd096901c603780710a09000601681730c7618f4311860f000203d21e1c2df07853f0619980929f7f02e40434fbd8a2a3a2a73bc44b0801193e1d680fc8337193c0cd418d80c20f920bcc1ab02f206320f7c0b31ced01d603a81ef014130460658dda980b01a404846ed8dda30440988c1496cb2d9409e813116092d7e1d68b5e88bb2ffc22e8c0497eb01cc7064b6f979604c45b74bab814e2cd25cecb3f021a2e12165c2cb17c60b1c5fa41af835e2eac5ce4b47821e042c5a34b6596ca04bc5884fbb815a00ae033802a9f7302dc0548b349727036407b4089862e02220d7c1b3035e2e4a7dbc031005e2e5a165c2cf05962f627a5cf4b027604c459e4f4b968604b45b24bfd815a02d458c48778c463d2a43ac877098e21d2233c467162204e45a14467827604f458043b985ae0ee222cc467170a2e3c22c8b8288cf119c5f7845d17e5119e233846117f93ed65be812d16cd3ece36f867304913ec644a8a81022e27927d7c0fd1cf60f7a7d6c61d01213eae24f8b7c9f53041c07e4fa788d22e42448c893098e22427d2c5730af6125c24c83cb07920d0415a4f9997122fc42338bf88d7b3e6435e4fa389d20fda757c50b051e3aba7d0cf9d16f93e7e1c683f29f3b11ac5ec4f9b892a126414d46bd970611945c2460d8d7a18321dcc49709320ee415b4f9988d211ac5f74f93806a3e4a7cbcb1f02722d2273bc60f1ced3e5606283829cdf049c0918e0c97d717847388e6e96bb2fac5fe83ad16b93e4e06d806d1c1917662b685d89f230bc41fa4f8f880e2b0a7c6c4ed09e607da7c5c2d707d13e2613f829a9f0f0bec1aa4c498552018a610cc49046e308210cc219038609327c2c1a109853e0e28e8293095935be06480cb04f1353e62f8d4f039e35ba148c51906ee0a441914f81808a010c0b24f7f82521afe35f8f189dff3bfc1294f4185f2102c2024f198252))) (q (ReplayFast.packedGroup 6 0x1ac42729025022e22ca0cfc449033d03d629180f4833f0e6c0cf826b15d62abc1c2826b04d225c4106859f0b8e16243798ae5209e1c1c22246f38b8e111438386eb091a2b7c28a84cf1d09111687088b2833f067c4df826b04d22bac756896e833f111479c859f041a09ac1348803100a25c422382070de62b94247819f21ba22cc85c8e6f0246049c12e8a650a46274451b850f05d23ecc0dc891e93a314cc1c785cd05f237ac6dc81b5031e398c36046f3840e01e234ac33b0b1228044c185c10b3e1c3422489f3070e14bc2f78fe110b2107411989eb1e060f5435186951c2a1bcc83886fd0b7e276c4e884c517a30dac71646a18d4212ca386d0d9140114fe29f82b11fde38da0cfc38f0812436c06f40798a66111c1c7849709460abc03c841b0802037c28182ff0246067c0fa40798a66173417c8deb1c1601e40de90be894716c4223838f078a3ff425e433b9d4e0cec224c44d0bdd0cee224833b07360f9c2e3859f041a128c4588aeb155a2f4433890e51f7e2472251c5f31e650cee19d839b9e7226fa19dc4491d4e167c106870d15d6437419d8ae3091e148425182450ce619c471f86d10cce1c6c2f3841d072625bc10390b914c63b541cd8a349dab14cc29087ff10020e3c2e682f91b72102409181271cde063c6f543938b3e438a0c7c519040e06f4742854b004e13141898393031d128e87288b086773a9c224870d21ba2bac458820d0b3e162487282450ce60cec51a841b17a6370c5318527073740ec48e433b95d643545318527123a2bac17c8db90b9a125c2968deb036a14641228e3f0e3619d431b86730cba1b1c33885b10ffe20041c785c70bce1074724840914c601ec0918ed512de071c0c08e89098a133c56e848d0a1a128425186eb0dbe0e6c19d8145039e3cda76ac5190a5a081c0de854b1daa009c1898286a1cb096448e470d841a17cc459825d21ba1c3412250e3832e08e2386ce3f0e1a4386791891e9e2319bc3018f110485437e2588e63096543760888e0b2146436e17c841aa1ab110c72450b78222382a799c8b3155e27ee12e906c88933a9c85b89fd21aa280c22283e713d60e141ea8d9708363a1c2f78569083a11244ed852305463f5c3538d8d13f6131479950d58be6280285bca011c864362857c515216d3e8e171838297a316245e84f398be62702753cea721aa3ce450090db13e53ce620a8bd30b123ce44df8ac51162167c1c381170dd6412c3388fa29e7316242f98f3911662704563825d070e3cfa79cc5891c863ce435483871e7e097442c83e7215e227279cc5891366218c4dd838704ba3ce286dcfe121b317cc5014fe1870e162472189fd1e2e1ad442c85ef13d641c47f046a99c86167c2c48ac110b217bc2478aa1083a0e141ea85670d52114c1d882a314b1435686a90d9041a28042f98a0310b20f9c4f590af87aa42ba86cc9bf10c6260c12e905f0e023c8c46a50d7822e3e8e7d1824aa1ab27cc10689b2828702048208145028602cc0788170a077171c0dc8ebd85d240ea5e8c38507aa2f443754db78b123af232dc65b03d5136e70a86031b6e3c3c26d81111d9e3c82869c44d1efd14ee29d84531b75434628684eaa19f081c74b50cd8dd6385c865c4e507ed432603d812aa18f107480ec36b20394116298836b208a0b4c18f50c582221022809c081051e1434363868b0caa36c41879041098a0d6c8094e19840e3862861c4c50b7d430637487130bcd3c766de8f1d073d42fe0918026a17b164c7124e598b120e141ea86151cb142ee0dc86de9ecb0a3c7b28db0a173370c74b841aa16f133c2a350b58a560ba436c50b38d6e191e1788646a0ef0e1c2e08f0f1bc21ad483b8248a163081c0f950af882a365a856c515095142ae1498286a15330ac38450a7837609225e0c589070a0f542ce8bc10dd53b0e1518ec2a14b3c5c35a440585f6112c20250a3888e037a817d08d205d428601b8035045d427e343830c842714b41095007885a3b5a109c4cf200e12a2108c213042217fc3218082a10710bc74946e98b8e19bc374504586d6420c822509d9b9e38a2830c48f05e24182222c5af088a17b284dc6c50b7d17a622285e8a06f11340949036a0370dac80d46e9a0f21ba284cc4cf0a91425e20e8aa11d263f8a822c51906d641127f1c4531fc542561b582f50645416e03d905a984f04fc61350939daa3e12848c2dd053d423e6ea8fe8a0a70e1c829508d807200dc256502fa05e411a845c4211d2537ee1c38dfaa09b0e148265089870a3c0a843c69b073d41660db90590e114216247852305e21b7a78bc48f1e2d420e7c48352a0a31c043589035070e1c1c34d87090d16414478f4f098a2a3c22840c27f095141fe0408c68a0fb13f42c0506d841a16348364f4182523d02807c40b201d41ee2c685c1070a413a83cc4e70ac6090a83bc4e70dd541b61c2906ca0eb04cc6215073851e3fa2838c42b1d2541be17486de9d93143c2958ec88c8f14ac36f46198c8e1864015506d8b561be2835c1172091417e6e886b1070e045c82f5069825a0e82326c0470092130a0ccc1990c9a18b279fc59f1e7d0ed62d3848f05e210ac15183b509d5413e247904e852b165414a4f619ec23c7a833c39f0d3e159a832c48f0a461b7a831c38f0b01418629186d89e8310dc7a0505f87ee13a41234f01870a) (q (ReplayFast.packedGroup 6 0x21740bc89488e9724a4321871304d60834109874b0bce10c43dc49299b96242a3dcc8f702f228623a5c8a111120e1421890c08c8709ac106866f0dd23efc1c2890a822705dc08941798372398c29f41139ede10cc2e6826b041a408c0bc8113044e087439c878514ca130673684c11c3105e681182090c860dfc0bc80628c872b740bcc7b90ea5044e21990231ede0e9c2e684570b12095c2cf8227043a1e143a58643022605e429089288c87167c3db88ef1cda14fc2a684890c8619c20bcd023074e115c2c4859f02f214cc0b781130ea639b4031823b87c61222089c26b041a14fc33886670476044c11c474b86e23a3c260c54d1eb21222109c529098105e6135820d0b8e05e446788f703760ba46fe86730ce2199c1c989290a5a42bc3a5892282f31624135859f041a14fc040851311d619cc338868b0cce1b1410982e906160d6c0bc421392a229a41c985150b2a29b42d88212895317cc2544643898a0f4484d4627881628d226bc4f109f2151a254c26b041a12a42e1859f00a6162431389bb0c8610dc0bb8bc109ae233c48588ef108e17541c283d50926123c49189290b2a145429684cf19d1135e0bb8437178207ec10685c30b3e16241048dcb070a0f5426b87390e7621ec73680630926122445b8fc905ba3c2226bc385037209ac10685c30b3e162429f82590ce619c426b86550d361bac0ea806f02722dda6e5c1b91142372c5144e638c1241025e0c40b1bfd190e02989bb04d6083421b81771bfe102c5e086429cb315347e484889783014c6ff840b04d608342e1859f0b12299429f82590ce2199c11d82391cb22f047e48ff70a9939660898a289c6f146470c4dff890a3fdc24346278952014c4dd86271bfe05dc3aa875315bd37fe7b787b982ee06e40fd8dff0a7e0964339865520821ee43db8ade9bff05dc39c873b15bd372e28980810a7e096430481d48c4f014c7b7843304d6083431381770c87167c2c488cf0eaa1d4c4778e6d0a9a122426283d11dfa16fc49486fb0a5a42bc3638db11245189e0298f6f08660e9c135820d0b3e16240bb8a650a7e19c433386c5047208ec08987b90f6e39b40bcc54d0912131476341138a7e19d431b86730caa09640dc808111d636f40bc86430c8a189c31d86e70286051c0898fa894cb167c2c487390e7621ec42e8e6d0a9a122426283d11dfa16fc45e86fb0a5a42bc3638db1116d13062938950895312a4255c5f313ed12a602985f304d6170c53288a9137605f655289690baa12342478acb15a214542ca84cf1f7a12ac29684a902fa3b642604ce9895605f419d4c61891e3d3c2594a6582ee29925e9ce190a2a14644898acb145e09644754a658fea1fcc21e89bb12d22b7c57187f50fe6167c2c48a65145e39b428c84890a960f4429685bf15a21bec36884b295c71314736854c95bf39b456ec43d09122abe1f18e4a94cb1fd43f9859f0b1239b4244854d07a216fc37d86c70da236c42598acb099e2b4251bc4d10b6214b415484bc946b0de424349bb840e400a249c48d051e419a107c493041e18524cac5150b2a40ba475c53f0372404c33948ad85ea4112402c25d1e7d177613385931e2a372c2ee4801a096415c86b47ff83760c9a3c2c4970c7d1d2e246850b0dbd17560dd820d0b3e16241c286eb0ce212c412181351cb1136e2c48f64864f19b412142318a5a42ba0b6c8050be62002029c16d00a608c442a89be8463014c0b685890462390c4dd8e2b10b2166c20e89a9070a0f5419389b309b61a8c1d882a308a62652193c7870f0a434a118c0531e7101be2c4904c80a705b4130816d043208c4775859f0b12390c7828ee91e4206a420e81110ffe1054029896f158a2b8c2e283871e1e123c0cb86b50dd63594119815519d1014e0b682311dd61ffc20a8f2102223c1420e8ee91c8637cc0da805300de114c0a68f49064e40f42ea825f0b82232c48788eb12323c3c176848f0a4a3802193c5c1114a210c439884f110622b4787851105da14ac2478e0080a708c40b68dff1e4237cc28184f3042a428477587ff082a3c140a682791e923fc4029832705b635bc031874b0e5e274612f903c8fff05b4118844d1e09139614783c38102318214ace15070e0fdc272901e846305b442a859f02da16241e183ef0b8a0e1c14a8aeb082a22cc3088230852b0f0c1f7816d0be627444b7826f082a2f4c29485c504c208546f9891d049e06d427984fb0a06044414a8a350a2640fa14ac7ff100228dc14a8a639c96018c1be854a946f24741f784150b8a411456e8a630a1a42cc84149d18c2205b2118c261123e086412f8f231af62f1438386eb046206846ad43c3878605b4401c261042a3dd2379c2e309a91aa6022804302b50cee28a84cf06751a5617390c48c7f0e3c785453f84b23efa222c5691d0d0e6e0cb86710cce08e219dd0810981067e227809f0a7d05b6789816c82df0264762416d86761a540cf816f073626cc2f78e4310b210744dd89a908a626541788ec2801300240b6439b86761a54106859f02de067c2e385890bde1aa47218859083a0e1c1f3839b07aa114c1c385c7082a2fdc37586b51d260fcc08b888287372aa477a909682df0e6c0cf85890b3e09ac5758445158d05b631f816d009605ba222c4450de63adc48f46f384ba22ca222c387041a171c38387010dd6) (ReplayFast.packedGroup 6 0x2b6417c88c507b616242cf820d1c1604440918127100a19cc33886d10cce1b1403c897f04d2147203cc833106e0be47058e6f024e048c6dc838f0b9a14641038533217201e42828a7515f6148c0c74805841a24c40dc880499d3014c089859f041a171c1f785dd118a20cc41b8ce909461464134897f1c7b38641bb8a629b971b0433890cd0ce91d067b48741022623140bb8dcb119e2b626e5c1130e82167c10684a304d22c744bf4dbb8a1a191a6a7c36b069d2ade10685c7070e390c6dd8ab708a63bec52a86b52115147628c88371066167c2df8239098a065428e8e8520862bd44bf8e3d15f533a61c385890a6214b453a8afb214a422a402c259049114f629e8e3a8e83164c75a4115849204542ff4549892e14b481685488e7b107c08b8f0e823714640898b1d1e2a258c55f8269100904662c98f5c8013045c08d81190e821cf4004451b8a36423262cc28f1b6213142a6835b06e23fa4187808111f12f4e1478b0e97a338d436042b18a6e0ac25e2c433071e0bec6e18f7b08f63b8a17fd01901160bfc7054bc184ce177a5bbc2e9211d2c3e1ae8fe895670bf4705465b832e196c7bb4a6d95ba1532532c20d1d1910ee21d8f66946b03447964a198376090a481c5271d7923be2969098900304247d747558a1e41ba38dc48d0a16161a374c80f102229a4559837115ba07a2332c2fb086a10222c3c5c70a5206ec36f44a3822e128a254c371087e121a251c5c70b120e1c40043699d76179a19dc929085e4272181c0451cd907a61b884891d1e153427881e8848b14b419d41e99dc63d62089c4a30be617dc089817980a62a32089c4a30be609ac0bc8113048a0de428c8e1910ba0c0c2988e971d1607ec262843f06d2023c0f4901d099e22f2181c1bb0a5217cc25188a904d6167c10685c70b0e222438a871305e2199c1c988bd1ed622dc423848d0a1a1b6a122c4a3022609141b88177087e09fe20c8486848b17cc2518179022622a443d826b0b3e161c4448713085e385437e8896822705e425185f30bee044c11e83ef0952225a0bcc17904b2128c2f9826b0b3e08341228a35022e09fc1b887530eaa240c2c4838720a6412c47786e302ee3a5c56e890a84ff091451a8117094617cc135859f041a0c0c1bc85191c3209fc258895912a216241c3904b20d509fe51a811704fd0c0e51a84a30be609ac2cf820d04fe092c2748303125210bc7864303943229242c4905284ff28d433a83031c2e2c3a122c17904b2128c2f985f7022608f41f784a9120505e60bc84a30be617dc089826b0b3e083411e88970b1212a41c383ef0dd2199438981771376161c42e8371087e0e4c24388bd08323dac80e4179848a0de428c8e19022617cc251817914da38fc38d86751c2e19c4135859f146a299408b827f070e432a587c561219529b61358eef1bfa045c0dd8b76848b05e425185f3022609ac1068419178a28d408b82450ce219d4181827f1c2e29b251ac4a30be617dc089823d09522a0a181c4a30be609ac2cf86711c7e1c6c13f8a831252292213fc4a30bee044c2cf820d0b8e08f42c484a9070e1baa0bcc5f70946044c11e83ef095217cc135859f02f2102c7b783790a3229ec70c89590a5206ec6fe8e3f0e36190c2f38a49083a406a0bcc5f3094617dc089823d07de12a42cf89031442171c0dc8fbf146a144c0bc80810ce629240fd865505f610d429883711b7a40341a781871f1209fc6a78b0f18b2315c2f183030dbd2996541895912521c14524841d14c92dde4dd8968894742f4089c5f702250ac615884a2963b0de471b4587911224a4454411384ce044c12b826b0b3e17cc54689031f7e19d471f8e170e36161c5418929149229b621f8a65912e2a0c08b837115061f543eb8177090e10643718e9715be29ea2c3c257022617cc13389031f7e19cc36888970b3e28d45248531086a0dc417d834f054229942c385b915261b947b58a9694cb099c2f981130b3e095c4818897146a29241b88531086a3e1c7df86710d8a19cc32e81b904d6023c1b88177013e12244ac83d10a52079c80a85be946b3efc71f871b0ce609ac293864314f63dbc510903b02f2123424781fb152608c454b49138a2e3a3a475c177119f10dc31348418dba16f476f41138226137e2fb805282fb14c45e8411384ce044c12b85890be609ac2cf820d0b8e05f4454884710820e1c7df87130ce21bac78b848d09be22f445b85e71ed610bc1b8888882fb099c08982570b1217cc2cf820d0b8e299433886751c2e233c2cf85890be6299451a83710ce2199c135820d0b8e244c5e9817d12d210e41c98ad11c923dac51788eb159529961358eef1f7e045c4894a35841a171c33886751c2e233c71f871b0ce61b4413587f30fea297429385e7083a39340bb8adf14ca121c51a85190831299648983791ff21064517903b01022c7251acbd30a9615344b4852d098a12cc568484184d6083433786e91f7e0e1c42049298a4e10bc2f348cf870e1ee608b90548e970a3c351c35b1fd1044e2f982670225190e29384310bcd044e089858904ae190c21b81770c4e05dc72c902306fe0e040318fc30456004439c87530f6e2654475880e8c87167c12b85890226190c351865904d607ec13a8207086e189c494838507aa1d2c17d83710a6240341a7808f05420ec42f18f37119e)))) (q (q (ReplayFast.packedGroup 6 0x12444bc44a38d8a145470c8e85098a162421b8177204616fc1ea87e91cd9124614488528717083445184e720da175c134870710be41ec1038231117d0e0611d8515030e0e2408980790bf2014c3de87bb10fa28ac12e906d04d2252c7368e188477061c1c4811300f217e402980090b12167c10685c70476143c122825d0bae1c2438387010d8e1a2c34d8dd114ca0e044b1897707aa0a3c7734381840e10dc0bb8e5906fe0e0462c8e50848b228c12288b88477171c43e8a3b145609742468509070a37da0c3c389022601e400485890716097411d85150922128c28785d70e121c0432a8dd114ca165446881b91b7a061c36044a389220e241c5825d022601e42c4820d129609a40dd83270a2223c2248c23b071217e402985151c320dfc4dd82231ea21a1211dc3890716097408980790bf2014c00485890476124428785d70e121c04363868b1ba229944bb828f1b6e25e45e2895305d20c3404088d08923083451d894b0a1209a43ff423b87120e2c12e80090bf2014c21981130b9a16244dd84910a1e175c38486c70d1608ec24b821d044e18fa11dc1772046081c299816f0946204c7288e6d0475128e2c48c58892300241c485f900a610cc0bb9023040e26ec08980790b9a1eec10e82270f0a13021c5c389022601e42fc80530b1221f4287838b1172145427385d70e121c046e88a6510be081c1188e8f117e222c2478523207621221c5c389022601e443e850f0bf2014c0048589041a0e2c42f82690376139c193438b851e143c2c482071376095c2eb87090d8e1a2c6db8db1117e13145e2854d0d46222a1c4c18f060711240044245870a124a0c7c00900f21624089859f041a171c08a805307b63c4c4628a45083609141818af50a2a24c40dc851307122afc1f3838517ee16540c743898e7a370c6dc90a315f629d41738111091e148c7d94303841a167c0898009022a014c7898079148a106c2e38493070a2afc6e18a750a3a13c46dc4245918a050e12c8930822b1244089820d0b3e231441a883100f2291422b85fb0e3a24c408a8af50a2a09640dc86d70c8200242c485c70b2a050c55f838507aa063c2478afb0462133c12282071db5050e2ca851504b206e421b8a4508ae0c0c33986750caa18dc6de8143030f061c0888ab3208d0c0e28a817710660834532824912fe044470c830302bd045612c81b90b12171c249860520260e2c1c481890ce60452248c0090233103408c439b841a0e6c532418f8dd6159c329869f1e3900260c785f900a63da4004420f8b5a377a004c009031e17e402980790ba210642c481130b3e28c43fc87f71156143c12e85d70e0e1c043628dd114ca25ac0bb82070baa2b8c2df4009831e17e40298f690b3e16240c7820d0012097447d88ce801308342cf81130b1201e40c783870bf2014c2e884190b8e21f4287817709ce175c38387010dd61ac41078491170e002481a418f900a063c251868f1ed22012251c87b1009063e40285890b3e08342e383870946210408b85ef083a063c7874841900a21042978a2f10f701e42978e3b1d0e104c2b48f5c908301e42efcf1310f5128e1c3880500f2162410685c704ae14bc2ef81171c8621642f7900b083a3c3c35a8f17094628f22efc8050a5e095c03c88410bbe28be42c84a39c76128a420c87b0bbf145c2ef85db082617b62b484410bd9201608988051e262b62402c5890226167c1068805119e23ec78988c4900b0e1c03c81130b3e08342e382571082124c4028259217a24c247dc3870b8e045c6928ef12001233e1c380790b12044c2cf820d0b8e23c443e81b9022e372a420c8f104b221f2402c8c51bba22e23a0ce6d0a951a3e2cf807900a60f6c42c83e70b1208342e38a2f154a10441c28bf70dd61a3c72185ef15a2114c3778a5c8a3b29142c4850b17a61a243578db11b6e131428e8afa8e7b1454267851c8deb06e449845d587a20f54242843d086e2a9a251c05307b60fbc03c8411070e16242cf820d0b8e0f9c2518ab68a3b16c428e44938b12124a28ec52d1e36151c2a284bd04120aa41c144a397ee3b347594493891a124c147850b10810c867be805285ef0de4192832111f60bdc14d8f7c82370de42a5407980f217e40298f6902350a567b48052823717e40298589022605dc08d8b1d052a233c455896b154e0974134906c852b146458e837902ee08347b787f911561fdc4b58adf04ba09a42a5854d1e2214b426286cd09662b4a08dc5f900a61624089859f041a0e1c1bc8b1d0a320a5428e825d0946045c08d826920ee10742158953203a0bd474d8531069e3dac7c48721212914762c4811310be09a479f84e784b6212214ac38702ee1624089859f041a10f424483d109ce128c08b8269052a408c3b686f515be430c2a644e782ee1624089859f041a171c3a1873f10be2b7c2a5854d0a5a131463088be86931ad435d86eb1c7e139c12440798b12167c3a0805307b601e442c851f1c860f9c28e85190bde114c2268a5d082a2a9456882a30692368a28ec859041a171c1f78387082a2fdc37586b5211614bc2f78ab708a61cf4444418f8d6a1aec3758e3f09ce1b0203cc74100a60f6c08985c70a3e231403c8abf07ce063c4bf82690baa12342478bf715ea2bec2ca8fc0831f146428f8837106614cc71e407982261d0467480530a3e) (q (ReplayFast.packedGroup 6 0x1fc863859303d62b5414a8a9b106a07044bd8529067229c442f892d00fe165480e85930406284414a8a9b106a07044bd852903d62b5419c8a710ada15ac42f892d00fe3fac0e181c505ea0e1c41188270b0615c42b7843f089e2b9c55d83d30b46179c3f4871502221a6c35282cf0742388c1d8828901da03e415080eb1e5501fe2c98a9b070e07044bd8529106a170c4128821052a12342c18a4105620a3c17684570dbe184c36c869d0d5e1a1c1af839f07160e0478f8309021a0b440c5807f1cfd0ce62e1848d05e221ec178842f070e1adc1f841eb8b26080c50881c112f620d42e18a9b052a12342b781eb14820a3c28581291e8a24b453888c101020ba485a909e83d716540f5844b203907ae17c8593040628440e0897b0a5220d42e18a9b052a12342b48a711e820f345738abb1d4624b41e985a3070a124428687170e2a1b7c32e86a507620a84151833915ee07ac2968ef2899b13542a642cf870a1c72158c2950b2629042858a9b051e20d44128821091a160c2b78ae705622b5421182ce86bf0e1c14783a28407164c4e58593106a2a6c4118827052a16542b7820d040629c41af8abb089e13341c38ad51e8a044412586730d8e4074520884107020dc40bb84c514d9133610685a50b2607044bd85c3052a12342c1856f0dd619c425881111e8a2b5408b88c086bf08342d28593038225ec29485c315360a5424685830ade0e1437586710e2a12c42f38111085a3d1456a4203841a16942e1859315360a54246858304062aec1c28ed10921080e2d28593038225ec29488350b862a6c14a848d0b0613342f3892908522b5457385fd1ede1c7c52088c10cc60a3c28582e9216a1b6c361868716ee0c3432c838b07020d7c19a80810366080c79b44cd841a169424687170e2619bc80f84b115aa044470582e705f21c6c52041c1906a164c54d82950ade07044298a710a4e22e456a868f15ce10a446784cd0bce16944e548cf8e2619bc2c98611142224b44e5853f118122e645c8b1d15cd22e653882f10a4e170c246908b0d6e21ee36f885f8a1a24b2429d0cf03811c761e9839e856329042e18ae7108229c4293835d16ed07062c98a41099a0a542858a9b051e184450888350b862094410848d0b0615bc4e585a5041a089c4dd8ae703821c7457b82b1059e179c56a852714e2210620d8e7685632b9c211842708522b5455d82b114e11c7657382070a42179c211842708522b5455d90b914e107062998823104e1c5c38a87130d161bac3378b0f070a092c5388abb02220702266c5930c22284413589ca859f0bb41c3850b051e170c246871d0dfa37ec35b86b50d8e1a2c36f869b07020c341848521074606cc16780b1021a133241ac593125a06e40db8a110c2225ea0c3c25d04d6061a40ac2611ee9204e1138278901b0e0473e85d68bdb230c791892e852b165414a85ed10262b24405880d0ae2112457985f515b610dc40a8f191409205614a8595106a25cc2f688131592112457985f515b609b440a48358b2a0a542f688131592112457985f50fee2b6a40ac5ed0b2a0a544098ac90ade22d412e84371c6228e428785830bae1c046e890791d063b240888f4514cd204e2ca82950bda11145798a911026299c8418e170e16248479188b490270a542ca85ed088a2bcc2fa8adb02ee0fbc2c98805887e1ffe2548741a03a106214ac2950b2a17b422285f315291ba629984c0852b17b42f98294897f0be420442958dd217b42ca85690bf2014c14a88130a5a1d04308826102ee3b8410c82791f0a08240f68de9097d1d062ca82950e791ba641a8295100a17b42e085950ae21ba424785250ffe249428885f900a620544098261049e044477081c509f613cc0da82190252048456680270e8240fc7f8820914760a4472846e9852a17b42ca86e8906b16542f682950be61cf2418c5f900a51ba62f98aee852b1ba414a481184c2093a402c5950ffe20142228976900b1ffc2ca85691bbe184439e47ff8be617b23fbc22713751e1656f82788dd317e42f6c5950b2615a42f68e8715e917b62ca859315e22a4c26f85930b2a2bc454985ed0dd2281c08a89c48dd3164c2ca878515e217b457a85991022203c549857102ee098475f86bf049e27144ba8acb022214a4137838706761ba43f4c42d1ffe1b8a3c2c5950b262bc42f68af50b322a4c2b88437087e2b2c53483870676098475f89c504de25d239ec9c700122822306c70f0921072e0e5830c899b1834266471d8dfa3d8c1c546d785ae0ada351c6d70a2e1a8a36bcf150d47283435189fd0bf2282a351c6a31ed2283a351c5f314151a3e21b8e3086a3018c16b82e106a1007600e802102550706227809f040e07dc0f98165030207046e68fee83db06040f681a08c9718ac3258f548cdb0194048465385a6362a321c381051e3d82320c08b20320714129463f898e065c62745d5871a10ac714451d8a3a1c022b3c11708423e422a7c42b0a9d046e28c811a8a3b171483044e7827240e2260c5cd1bd512961b8900c8947145447744918b46190a1c5c58f09490e2628c90948703163c6d84303898a131c25e8afa847714642a34009860600220c3c66d1ddd00261c485f900a600242c481130b3e08340c3823b0a2a0e04287838b04ba175c38387010d36374453284a312c60f5483d8ee70b2a) (ReplayFast.packedGroup 6 0xa5428485c1091a160c0a0832300fa3e240a2839d1ee63d141f38a731a1234546418261066e0cbc85d8a1282832a7422b835b062e05047b98abd07ce0f4c1c283a1027230c20a0c141073a11b20e5c7010d6211140c38a43005e16540f181cb15ad078e0888a9d21163c3c8638a72839704443808dd1088a01fc0948a1304b606e436089cc839311142c18a9d005e01fc383869b059e2af438486c7052a142425084c50e0237443588187148614642e0848d02fa3a14539897d211630ac56b82e71c1604a44e681110962284a0c3c445153a0a54147807f0a12160c461825f1e46070430287090d16072a017c445005e061c49741c19e46078c3844187888a00bc461807f088a00bc0c38a4304be080a0c3c445005e24bc017844515d22c744be81b705ee29cc54e829500fe14242e0848d0ade17b434787090c8e2b5a017c1c9005e14640e0818714c20dac70c81c9005e07044de818714c216544b68529218e0cb20c3c1c9005e07042938187137a0cb62d285e704de09ac4b6861113fd061e0e4802f03820a5403f85090b0615bc20e842f15860be42048129115e04444ff81871379070603f856f06f2070458e82f711ea291c3e187c1129e0cb420e8e3114b610b4529817715ba265c08d854d110e14b42628f230d4229aa196c32d163a253c29485e70b4a265a196cb1d129e09bc4cb42f78b2a10fc80e41c185ee15bc3478b1d06f207044888967036e2a04293829500fe14242e0848d114e097c79187090e0230ac6e889b50b4a37f42f389f5065a09846bc41c1852a01fc28485831252169421789a110ca236412f81c085ef0f3417b83b0879b15bc34743b1963a259c13789b485ef149c14a807f0a12170424685830ae20bc42178b1d05de0bdc1368957119a096c0e042f793ca23944a09083036e42ca177cee1102206d40888e02856327fc12e88ae805f0ac4017891b15160a54519828f00fe14242ca85930b0615bc457841b04be3c8c0408c5d1b02414480c82811f1d0ac60178a8b052a28cc147807f0a12170424685930b0615bc1308ecf13fe246c457870920a206e44818ac310822982017c02f044e240450f829500fe14242c985830ae20bdc80b85d70e120ac4177901918ba0ff462f85e518a90bbe03f85c1052a12342b8856f05de3dd44f242ef8372240c7a28a468563405c20c8c5d203219047d88d0a805f0a5403f85090b0600bc34e86b70e123b3c15885d705de23b4488884506be04d481a430f881211cc20342ef80fe15c4422825d07610ac603f8f23052a14242c182b106e20b4417788a72106221a177c07f1e4615c47ba886c85a3096c2eb42b180fe3c8c14a85090b06175c03f825b0b260b4418782b1114e0f44177430f8ae20c3a168c2d1086e229a187c7350e6e3bfc43642ef852a160c1c3839f051e21e2158c419090500be0e4802e842324dc1358940805f00bc15841e786b6081c2a6402f805e1fdc46686c7052a0e2c147868b00fe14240f381cb89d2072a0f3c29500fe160c0f1885a805f14a414a828f0d1601fc28485c1091a160c2b8802f04da0844175830f061a13a417781e384be404a017c5290d8e0a541c084c507160a3c345807f0a12170424685830ae200bc10882eb03ce0c3c18681e309d2404a187c08105df24441d8826111c9079e12b825f076224420f1c65d0d160c3c186835b09d20bbc174854d03f6079c0f180ab0126394c79a43b19eea2392175c28f0a123c7c82885d7026e04fc81a8dd906bd084643682611eea204477088a7022206d481f402f8a521b1c14a8381098a197403f85c1091a06ec38d875505da00bc44388a70a620dc421a8f870a9a023c0fd8f36805f0a5438d82eb05de0bb40dd86c707160e040d9802f00fe1424246858304ba0ec419390130fde0842158c29500fe1424246858310f20ac44e9825d0bae1c043fb894704da0ec482f8a2c876309b421b85830ade3a0c34a85868563164c2b882610c22251c4c585290b4a09bc2f382b11eea28b2158c3ef085e106450b81770951072638b871303920ac219cc1b70db50b4620e90830dfa10fc50b41cd955e15320e4c603052a01fc28485830bae072412b8e150d8e0a5403f857105ee073442288ed04ba0e0447284c506723dd416843399d1613cc77041cd8cba1a2c363829500fe14242e0848d04b6097c43688790c22213c147838b10ca14a40db81d3039a09bc48186db03ce3c7c44382e7011e129445341c980fe072417bc89504be24020e4c3790a32095c70a86d10cba0a5403f85950b0615c458e81c904120ce4422825d11ca0ec427d853104a60b44754840b05ed0ec61bc88d9163a23343a787510a32151426284b3124e1344725433983f6146414a807f0a12170424685950ada15ac2b4825b04be21b44268529036e219436d826f05ce078c0ca8197117614b4261850505a607147558322839314243638379163a14642e0848d1d1e046c2a684f9098a40442508289063e102c168825b04be072442688a70c8e221a168c8f521062442158c7130c0601fc54588af1e46246a101c29500fe14242228a9d0b06175c384868b051e24bc80980811bad07ae0dd864683833ae474940eb866a321a03fc59300fe111457e407f8b2607044bd807f04de272a03fc59303d62b540e0897b0a5220d454d82950b2a0ce4538885f125a))) (q (ReplayFast.packedGroup 6 0xe940768227051a35fa076c295051e01f40178595052211f4076873f0e86073412240ed81da04fc1138cc885230a54147807d005e16542b782271b0204fc148847708020aae27884f90a890a46243843304890a3609f81d31091075603e85950ade0b4c140829d053e3a7c03fc56900fe3f6455c41cb80fa390c511802f0396275c004898e839701f42c981cb1c8629120e5c07d0396390c51141cb839601f472187bd14621eec47881d50e021ac4146811102420494812904905ce286c148802703863b82146c57110210756791887c839701f42c985711c861ef43dd81290d7e075412a40f18a161d2a03ec1cb005e164c2b88815055617cc0fe802f00fa17dc02981cb0ade03c420e8e310bc617cc2b888150b860a5424685930fee0ab44ea886f1286142c174828d11cd0ab63fb80f1039615bc20e8e3100fa00bc2e182950b26044c2468867131a24e428582e903761b643438e2f11b5078e0f186a28557072c2b782fb0ae2205403e80f1083a00bc14a85950b2617cc2fb85e500a638c4155811313aa21bc1478531094a0dc4794834f11ce0b4c1e142ab81e210740e5856f005e01f42fb80531c6217942f982fb052a16542c98531094a0dc4794834f11b60b4c4c684e510cd0a4629b85950ade15a415682871ebe12f2146c1b71baa38ba145c9930226276211ac9f70467044c4db41cb805e17cc017807d01e208cc2118053085e072c089841d0b2a164c4cc81770ffd08ce01781cb0226164c4db420386020204320841918b9072e078802f0b26080c0e58177095610bc2f989df05ee1064254420380fa03c420e802f0b2a164c101842d084e10c402981770be61ffc52e420384c203c420e802f0b26072c0bb9023040608cc2f982790fe62b7a119c261039605dc0788203005e16542c9842f083a05dc81185f304f205dc56f87ff0f89080e078841d005e16542c98203085e17cc52a87411bfd080e2f98aa480fb00bc2fb802f0be601f401785930ae2268c08989e70406205454142038b2600bc4d1811313ce09844ac826f0a521f5c3ea80f1083a0a542b88569085e10b45248a7b10223b8410c8121024a06d427d9093004e2a5c155865b011e3fba03ec59300fa1fdc546418993c6044c4cf40f1805e17cc078414785f2374c70540f181e2164c3eb87d5028e00bc2fb8a8d0282279c08989a2828314642b888111dc207140e181ff02423fc427d80270522298a078c147005e164c0a080f10312297417b84de83fb277c0898998831315bc0a3868f031103c60a0802f01e2137a0f1c113139103c60a385930ade1a3c0bb83790fe61fd407881e3154903c62b781470d1e164c3fa87f30a4e00bc14a83d5070a3f5c568852d01e21344725811a83af141477283228283075c017814109be051c2c9817705ee0de43e387c503c72b740ff4141828e075c180802f0b32164c2b885f700a60bdc58e895114aa222410981e30fd209bc0a041e38222045c40889de83af075c1788387005e166419d8e930d6e17dc0298177028e170c14a8593163a07fc0f1843d03fa408c56f41ff82ee204a0fec79304de1da20f1c48d121605144b041d7870e051c01785990b860a5424685930b060cec74986b70d6a17dc35286eb00a642241198b1d1272236c0db8dba83ab106c3284147805e17cc0ea81cb0fee00bc14a85930ae2075c49c8113128620540a341d783aa00bc2cc82950b26160c29481d707aa0e140f1811304da26342f3828f210e1c520f1c1d503ae0e1401783d50a52072c3fb85990b860a5424685930b0615c42b481e304de179c38b871504061a9436286eb07663b4c11a82a10b7e13140fe8fd90d4507f62c985710ad2098440a8ee10432106427d8f85034e35920f1c987131a205480389b683af07540e58177005e0a542c981e303fa09bc4c387930f2a075c4d741fd8b260a5401781d503c614a42cc857103fa28a44f78369102a2a920fec593052a00bc0ea85990a52179c38b8203039607f40ff42038da21b1c7bb8db7131907fe0bb8a0d1032206c0eb41fd839610f40ea81770b2615a4296864d03fa1edc0eb89d483fb14b401785990a52179c38b86c7052a16542b4828f0702131432984bc83c714a42cc848d022609b44c689af0bce142c38b86c70b0e36dc1c082e91392131478d899883ab00bc14a85930ae207520ebc2610f0907562f985c3091a28844d1850b0226279c308881512b22a0c29482ed05dd072e0c4802f0b2601f42fb8a8c8393044c4ce418989be00ba0c3c3db00a5051e4a489690dfa37ec35b85bd0d8e0e020a2c50d185505062c9898d05ee2662078c52d1ef901fe2b785691eb501f62f9802f80fe00bc2fa8445125e01fc2228a9d00fa3c8c46140efa166422a03ec445030e290c0e482890a3200bc38086b1153a01f456b908b14e60bd41b5831f08ae164c20a407d8396072438586370c0e1c1c34d8709088a061c521802f00fe2a7414a85830ade0be420488c3083a05040a2807d06b611b41e98447157901f612f828b051a0a2432a8a430a3220b441485090b821234191807d028e03c41ce80ef08da38644be81b703aa075c0fe81ff03120d843008c2b05e617fa0a2c12d1ee62af41e98f30828301fc22281cb030e290c2b788c304be0be4204841d1b8e0724144870b0c6e181c383869b0e1214640178a9d08ae) (q (ReplayFast.packedGroup 6 0x3b401784c700fa03ac0f280ed052a00bc263807d031e03ac51f8a99098a160c03f8a6f06e222fc2a6892b040e07040db897880ff03b414a802f098e01f40c780eb147e2a64147881f103a2b4c28484c50b060ba42de807f022a36fc55c8ee70d3a1a6c363868b0e0e0e2c18681cd8bae074c495411589e213e42a2854706fe392a075c02f00fa07340ea80eb022a27e400489b8822b15a42628e8904c218440f640eb8a5a03ac08a80eb01da063c0e58295051e16542b4852d098a12f4169864d00fa15bc0f3807f080213c411385451b021d5c73641e783ce00bc075807d13c20906004899a83cf15a4262852d1e360dc40bb83e9091104560c781cb052a15a403e802f083a10cc08a89f1001226c2075c18f039614b403e802f052a15bc2b481290cca16d42de80eb03ce101c204807f083a3b7452b41e78ae2140c113825281d715bc2b884331ef2102203fc02f0b7a03b4075807e83ab07340c781cb052a03b428484c500fa160c0ea8a4b06e222642a689050102097c0fd82070bae41644ad41d5831e072c174807d052a03b428485c1098a12342c189051132020412f85d70e121a2c615830b03ce256a0c7c29501da00bc26384c500fa07540c78a8515a614b4146418f81da0a5401784c7098a01f41208a990a5a063a148c503063d063e7be818e84830a5407685090b8200bc263807d091a160c1c382910a6214b4299881d103e29bc4bc82f10bf216d4029892b18561adc38486dd2092175c12081410d450a46076802f098a0a362fc832083db08640d041d78ada15ac0eb407180e2021a0eac02f052a01f426381d501da0f340f2c5f915c907562b484c51fb2165416982f9098a15ac28c81d50a920c8a0eac379039b03b403e802f1062063e2fc8a8e82fb28540c789ce81db00bc03e8593153e03b40c380530ad20a540e682a1098e2bec29684c503aa2b640be8a750842422c1788dfb0d6e072c34885190a8a151c1ad833f0a56081c4bf417d9e3605f455f8a45083e3b5a0eac07d0b2603b4262856f03aa29d40be884083ab00bc03e8593153e03b40c380530b2a15a414a81cd05a613142638afb1d1214b4419883703aa0abc15481e50a8a1464522828f06ba36740b4806283cb0cac017807d0b262a7c0c382950b2a15b40f28a9f0a8e14644988def148a3e541f6828f18de35dc0e78d5083cb0cac419883701960e0c2608181028d07562b48e890a5a01f42c98a9f005e0a542b68abf084a04540e58519098207b42a3411587aa167476e40ed8ad2164c017829500fa13142638afb1d122a7c076854d03f614b42a284f1126206542ca81cd05a6160c103897f036e131c57d852d098a3df4522850b03aa1b0c36486570d1a079408a41d5836e131c57d852d098a3df4522828f0a16115c264838b03aa1a7434586550cba0a440f28309061a02c40e98bbb051a17ec1b186810e3d079627082ed05d2079456c8a75011e1292148c257208223120eac28f03aa0a3453a8f1b1e022afa146c1b70a16123417490b50d0e045671788c481db0a5403e8593005e0de4522850b06e229d41ad8a9f091a03b483986890d0e1abc34d81d5022a25fc140c1b72169045603e8593153e00bc4e781150c2228520eac55f09b503b603e8593126103ae180859507a211ec84880eb052a1314147830100fa164c07688c50a9a24c48188081044e315a076c2e9052a0a3c28585830bae1c24383868b0d3603b418641cd898e2bec296830281d711f4237847b052a00bc26384c5051e0c0403e85930ade03ac4628afb0a9a14b42a284f1081224c48188f49010230f409d8c1881d711f4237847b052a0ba4147850b00fa03ac344830d20e603b434e86c70716074c424813f026e04f414040eb852a1314147830100fa160c34d83a51dce03b40e6813b187a34d469c8f2901d5073639f8743039a228a03fc295005e131c262828f0a160c0403e8583051a0d6c23f90730d121a2c34d8709074a3b9c2eb807f03aa012469b813b0e7e39b2146c295005e131c26282e9051e142c1808583051a175c38487070d161a6c18680ed1dce0752146c2e9052a0a3c285830100fa160c146830d0d121a6c1d28ee703aa36746378f29193e0cd46cf8473086634dc09d88a2851b0a54147807d0b2a15a414688bf109214b474481d3097a37bc1698d50851b0a54147850b060216542c1813f026e04f41d2869d0d1641cc14082d3053a008c07b8cbb19b611cc1988cde850315b42b585691fea32dc655847319b20cd40a58c78848b160c14a802f051a0a3c28583810d921a3483982e9061a1a7c18085950ade09147af80d51c5e0a4414083a3044e04fc6c042918b060a541c086c90d3e0a3c285807d0b260e9409f880d12610a362ad85b71d5d035614a828f0b2a0c042b7850b07021b243469073048a3d7c5ef835b05d20c3405886c70df61a7c361802f091a160c2b6856b0ad20a3475783a307a20f74113821f1b02354c0e9861501aa03cc312861b00563a64689428d805e160c2df8281873208b466b424586b636841698281053a0a7c6d38e9f0666120c2458153194103b614a85090b06170401780ed0d5e1c1c2eb828f00fa16542b484c5098e16d42de839f074a159409f873f0e8622fc122854d0a5a082462484bc81db0a54147807d005e160c1c0838b09b613142da85bd0aca) (ReplayFast.packedGroup 6 0x2d041ce8bac81ab125c24c80d4866f125424d8192865f2e6c24f8bdc865b03845fa42fb85f6023a190c2e305190c36186846b08d236a2186cd4508ca3502184c4f309f6151a072d0a101c90c0e1f68ffd06030b842a642fd8bee014c2f98a8c85f7014c54742f785c2393a179cd1b1a42073c62142ef80a6023a175c05b07c90b9e298804900860bd470942d38a6a16b432642d18a220ce207ac2d10b7603d2168c52305461a9c2dc80f4859f011402483ce80fb04a481b85770afe01f2158c2f10d960abe73c81fe855b144412f85d6855309ac836429f8272315214ec5f5011d08e6134820d04710a6e1c683f8811f023c7898ae685030b5415b408f811e2b0c2248280840706e419341ff8b4e07fa0e6c5cd20fa10220bdc5a10bcd051e2d4839a811f023c57383ef0bb9023e48d808f039a27fc4de820d028e22bc776841d0bdd051e0bd808f95d207344ff825b028e385c10181e714c20a6c27082ed14663a5c0fd820712da09b437086731bc2197420e8f37011e3a6a14dc51104b606e41fb83f50aaa15942f28326852b15842a985590ac61be2146c497092a1352140cae9051a0a5414d82810b1a2a2a14dc1cd13fe09ac4de4295839a0ac2146c1cd13fe06e448d4281923614440e689ff064e08344de41479236051c5618f1315ce07344ff88af04c7096c28881b90cea1c2c08b85d70aae0922122c50b1bc5070624685c7037243420a3c70b039a27fc48d814715b614347898262828f07041408a330a323a1426282f9048a298410385330da61ff43fd84950462130457081bd0dee2aac2f4838f15d21b9415090ab028d0a060e0824514c20a040e689ff123606e410385c70a260ba411384eb15b6123c1188ae08503149c2918ae9041e2b82122c1cd13fe246c0e082070e163a5c5198513048a145428b8adb04c72b9c2c582d0848b070410387fd0ff638641b9836f00c5070633a81cd13fe25b44de820d04d2070448d42438a220b42113c48d0a160ba42754203839a27fc08b88ae82f707340bd89fe839b07340f2c2611df107360e6820315d20fbc1308eeb15ce246c457825f03ca10546bd420387de080c113822d8a3e104a113ce110407080c2178a61083a0fbc20a901b115e079448d8a33203241fa101c8af0222079448d822715ce098c28f8ddd14662b6c28982ed04061a1c7178a8a844f079448d851104be080c38085d70aaa15441f986111c2e25b438c8f2684071ac438783f507e613842ad85e683ff148c70241e58c2225b410a891b03ca2b9c28885c1102a2b0c4de826f15d23a1c71585ad083a114c5708a61091e148c17882ee83db0e3437541e985fa0a1a0f3c2f1200907967758ae91c4e25b413789bc83af14bc37841d580da009a0e6c1291585072e2e69062838306e4121825704b600bc7128ae6831f15942ad826d0cee36ba0bdc5c71c8605ec570841d091e113442c845315862aac53082f1071a148c4de820d01ea063c57385d31c521adc85d891a831f148c15185a7071a0bc424785c7123606e40c78613076a1b3c11b84b4831f141c78a417b9d6225b413489bc828b39c452f41419c6a092208ac5231fad03be17a8d4e81db26bc00489ee80ff14bc716407da05617c2017c44500fa00bc2c9807f153e1f643ed80ef144617e4547814100fe01f42c98a9f005e03bc51185f9151e2c744ad82f71496226414a8509091a160c2b789e901da1a3c54240ef80fe01f4482807d0b2601fc54f889901de09842b8825f102a080a077c07d00fe27a444c807d00fe00bc2c98a9f0bf22a3c0bb807d00fe241403e859300fe2a7c14a85090b0609742eb87090caa06e482081fb102503ae2968f8481ab0b6415a4083891a051203fc02f0106014c2fc802f0106061c029807f00fa0a5424685950b26160c06a8ea515b20e1c7578a450a32273c0048a150c223b8420a897f126222b40da850d01de29d206ac07d0b26273c2c9807d005e15c400488151429020e03e85930106273c06a82f70ade1a3c14a8509010601f424685830fee03ac4c4893b1372266c43480ed85e214ac70f40eb80fa1e5c3cc814081ab0a54284808300fe01f42c1898f10d2203412f88dc810701fc03e802f052a12342c9800901aa28543d987b50b8214240bb87f7128a03ac4eb838101061b0c4f8843d15be07a4474828113c103ae017800901aa01f42b7868f13f20bdc4f082f10b2628543fb8945052a14242e0848d10e223a48548f2281ab00bc2ca80eb03fe3b8410484f309f6140c06a8379051a075c7a6829a81ab15c403e802f01d605dc130881103fe3fc411688150b3e01fc2c98419095203b44e8887d01aa222a076c07f00fa23e412288f081d715c440a807f00fa0a542c9858315b20e1c0758a450a160e0432182ed0d861b24358869f07ee0d7c09988c481d701f42c98833106e0502041c07f052a00bc2c183d5070a3aba03fc07d0b060a5401780ed00fe063c07581cb010617e454787d905da15a429684c50c9a0fbc28485c1091a16542c987f702ee256c4828115149630ac35b85d514fa39b4536411582ee2012041c28f070e14242e084cb0b6a16f4249839f0d3a1a6434d86c70d161ac4383838b05d6395c78f90350bae05ec05881d30c32020a075c509098e28fc54c8387051e16f41cf869d0d361b1c34587070716073478f407f852a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d14049847108de2f645ed82cd016a033c0158b4504523edc5cb803d044a2ee201ec06908ae04c4732803d01fe0672049c02b168a2e4c5f0809301a6059c5a980f30c5e19e45f08b5308022f6c0348457092a125c244820107c216f43798be28127034c034845700562d1423d80f717b2024c05a86fe81a700ac0698b4482d715cc2bd804500920f2a08fc0431e0d041617083e481ff125c24c83a7075a3f2c5eb406980d22df407f808f1f3a11a40f840ff80d22df407f8105023e2f5c22383e717b6061c5ee802b168a2e4c5a983ad111a05ac53b411f81fe041427a84ef056a0b6416a854480d308b407f828107de041424b84990896054c0a68151088e0aec5988b67179a2d4c5eb806901ae0acc5dc823f023e18cc31a862b0c42193c7dd8bdb1f8a2f62159c105179a054c598801909ea13fc13a8bad03ee17dc0ef805312a90a0607f810509ea13fc2be84ef092e1264225814d088e0aec5b38255179a2f5c140823f177209d4142c5470642152a140c6a313da0a8c4ee422d81fe113408241f197b6075617083ec836717dc2f988b08357125424b887482d7059c0b58b151f4206a618b8ff882d700ac5a2812f074103fe07f8bdc821713bc2ec4105820a2f7206dc04301b5041e24b8499050104160158b450ae615ec2be856d1e92073407fc22d082903ce06b840101f9034e08380cf97262d4a049c02b168a033c06c8b5308023ea2042c3df030e0f82036c49b093200cc0ea402d83e2068a015c02d06420e0c03683e9005600b409c8b151faa2f72036c02b00da3fc458a406d80da03fc19b8b9704ee2df4085887703a60aca036c0ad07d100ae0498b7d01fe185c5b38085162a04cc0158277175900ae057806d0055024e5b38085162a03fc30b810b1f5a05ac0368093177102165b380d301fe188c0428b7d1f6a042c0794085820a02140b5c0d301fe188c09a80f2820b00b4019810d020a2f6c5a982e11cb5024e1388bac805b00b41c5408584e62ee2036c4950936073c222402d805a0fa2032c473089d00b60d98b3100da2c5403280ff080e2e84142803f03522f6430b802d02160cdc09c8b97010a06ac307863d0c3e024c1ae816a80db09c407f862317723aac0368b6701a604d4079810b07d106ce0358407174203fc3228337172e2c540d982b384e22ee20d9c1d31e6906a615e81a8833b06cc5f140ff880e18a40168ba1007e06745a9810508860acc30580ff050b0a145ec40ff833a2d4c06880ff0c520b8416a8bdb0c9e2f5a142c0b7016a0fa45d640ff974206745a986290ae615f42bc84970ada03fc5ed8fa5050a2f5c1628f5281ff2e840ce8b530c5203fc1d3840117c211d41f240ff81a2041407f82c5846e2f32159cb53092e126415e81a906422f8c1628bd7056e0e9c3734201857a15cc2be8579092e15b45ed82c31f4a0e020d4c495092e06a20cec19d179906a626a82ca833b06740d48b31040200642f2815917c108062b984f50bd506765d0819d175a06b427a86610ae617ac00c85e517c2056459880a9040106762b984f5033a17ac00c419d9742192431d84ff0afa125c24c85e517c209dc1388b7d17720934085813b08860f0c2a182b3033a2f8a1e1cbd9016a0f0a0cecbd7095e067413586a2889f2f845e6857309ea0dca222c193172d110e0d58337172d10061d3849709320eac1d78bdb0dae2f5a1f4c27716f90f0e0b38fa102e501ae0358eaa87433d245b34381850a2f5a1b9c5f10bca00620d4c497093607640f081a917410d8605380b316590d7e034865e81b700d424d849900e6036c013434f841a080a02ac4ef1e2900661af805500322f2c1b0827717220d3c2be84ff049a15b427785db06d30d94424417d82fa2a7a00cc05509ea13bc2a3835f0032015427a857d092a13bc24b856d2142151410482e11c960da4728436189de015427a854686bf01541d240198ada015427a84ff0afa1254277849709360e942a285471d0a07ec065824d032600641e1837f07d208ba00cc49b092a015427784f50a8e064c2be83a509fe093413b85450742110c1c0836106e6074c222840100320e84221849f06be11a45ed437386e62f0a222cb0708d22c6a221cfa717fd0fa62038df100920fa2209cb8116e612bc5c84407892e126c0d242b5892e126415b84430569100639e8af286c3125424b836115290fe61af8b9087e304840928e0c873f163c1cf433986722eca1f4c497008a1e6440f876f1f4a065c3f58ba7169e0eb45d143a1973211a45b84055892e125419084d507623c4c17282d9057a0e8424d81a509ea13fc2be84ef0a96064c13b86bd049a01521eec98f1446290c00489d680ab01541e6c3651262212412e88e886cb0f3450a825f10e101567db8b7917862efc5ca8b9f177a043c05a803f0356015473f869706660d945978f8907450f3612d825911890f0e047891f15ca280c4b889c10b3608340dc8525032e09a4334439b87360ed609c812f16790e0624a8497070224921d9c4ef09ea15121d8c4f509de09c42a543a589ea13bc72a43a1892a125c1d043a396222ee41838bbe87430b7c26a439f8a1220321cdce91167d0e66172828c871713d4277854a870713d42778546870324bc263892a86e711a45bc4369903e131c41743619532131c54e435f9f562dc21a7c25702762dbc7a48b4a8673) (q (ReplayFast.packedGroup 6 0x6663a781150fa600440cd8eb70e0237443c78fbf0331066e08a825b033318443d641159e261f544118611023d041e28a84ac81eb32f483a8cfe80231844008810681573054659812f194d0046308801100be02ac3e9879f0ef6171c106853d07da1f347568eb1089a1f24721841d08a61f2c1eb87d1056e1efc1c682a301ea3632055c0ab022a14f40474115815614f402940ab80be115c1f6819b0402066408a80090eee02ac107878a815710941c283db015504561c283db0f36109472187ab015704542fc80aa8333066475687a0833300240cc420188a63ac20cdc78f00ba0034008805f1d62377c72185af1bca205c15b81030fc60f4c22987c1054635a467782371b190666756877c823f1e4c00487ae8157047c00487a901561eba08fc78901561e4a083c7970fb220ac00487b281e7144410140db9f1a3862069c0111329033e2f987d28157164428d40a380da06cc2fa88c080db0bbc447404d8226219a025c41b097e1052003c00700963fe418b8f8900da09dc5da80a91671012e0368007009a012c13b8fb9165a02ac5d8406d800e028c7548007009a012c0ad404f86820b12026c00701463f32025c0330936126408f400780da02bc06780f3033203440838007175e2d440578bb3075a00ac13e80a5165a01ac5ba857309ea15ec2be856d0096036c5b180d702a60af40698bb6809702bc0528b2d00d62dd4015828916820ce4446813302962d8a003c06b000e101c13b8b4d16e608dc5bd400780da02940358007005a09dc59340078332150c07980d1020e01ac025804f009a00ac1008277170a2dcc2098b8104fa0eb41538fd30d06001c0cd420180d609dc5a640d18ae615ec06883ca833301b405780b100d606645c141af89ea13bc146854481e701b405880f300d62e0c057819984ee2ec2079c0cf00da02bc05282e101e6066459682cb0ae615ec1f58153079d066613b80f385c201b405780a500d6028c0158289092a125c5938b7500860b2c2a1802d0826018c01b83f9100d033e036806b019e03cc240847b171103ce058806b0ae613d45c1847717e617c400c85e5179d033e2b984f50af613bc06783cb079210e416280d50a89033e036806b019e03cc1bc81af03322d3423f8b5a835f2e1423f8bf88333115c05780a500d6012c027802b092a125c0cc8b2716ea2e042a1802d04fa0eb420982a7144a2ac433e828f0d560f7a0ccc57309ea11e423f85f10032041660085e517a903ce067806d015e0294058806b17062d5c5f28b3517622fbc01683ad174a13f42bd84ff0afa052c5e7825516d20c3c11b898110c2045c4d340cf80da02c4035810702ee2e0a036c06d162e01ac58380cf0772054c57f80ab1632041c068c2d51f49033e591857309ea0dcc589406d960615cc2bd82a101e62c04068806d083a0f3c08283af083a00ac13e82a100d62c1c2b984f50af615f42b682bd019e2bfc0a580d38be207340698018820b0ebc58080d1005609f40358b07057a0cc458c847f163d01b60358b07164601b40a98afe80db2c8c0798b03020a01ac58380a9161a2c04025814d04ea2c140368a34820b02ac58c8b2300d62c1c23c83a7075a041458d40f3960601ac58380f3074e0ebc1d68b23163611dc0cc8aff0156041458c40f3805609f458180f3163202ac57f80db160a035c0d78b2306620af20d7c0ab15fe06660358153160d03ce0358b07005609f4581804b009e03cc57f80a9161a150c59281991646053458280d701fa18b433f82a7095e101c58541998a862c9457f82a1005615cc27a84fd0af6125420e833d079e0d64528849f056903ce0358b07005609f41508b030ae613d42bd857d0ada036c58280d7057a054c59183cf039a2c7c23f80d30be20062035c04f005602b405381af00d62ff457f8543005a2c9458582cb162e09f425780f31606066458280d704020a9c1ab8fa884030b2c58b83a7075e0eb45918b1b08ea04120ccc02b05962c5c13e80db02ae2c0459183af1fa21b9a079c0ad00d606bc5fe8543164a029c57f802d16160b2c58b84af0332010c19680f2833300ac24a8497006e201c24f8b0881e702b403581af014e2bfc0168b0b17fa150c59282cb162e12bc015857309ea13fc2be8495092e0cdc584849f1626095435181590be203cc4e1406b833206bc03582008333101c053819906862cdc16f8b33005606bc2a18b3b093612540c98b29093e125c59584af15da150c2de8b3a8687029c0cc82df166600ac0d785431676126c24a81931652127c01980a3092e0b842038b2b095e202403142bd8096013c15e42df8146012416a803300c50b2e1a182c5892e12647f242bd857a03f2152c27d0549066603581ae81f7066407d42bd8c5a19fc15241af835e3e241b042b584522c22159c88d11260a8c43f428196d604b45a4422d96d604c45e341af816602b4586403f808200fc5d1409381262fa20d1c1a3035d080605a8baa83e32a242638a86833b2ffc5af8bec81ff035c40040f384d60062069c32b08522faa067cb17067a2c8a049cbf9075a2d6a036c06d026a04cc588406d960204dc5a14069949a2faa032cb5d00ca0ea41d58b5480cb2f9c1d78b58807b0114070806c805700ac01e82db1f3500f60158f9b05be0eca015cbdd00d200ac0328b7c805700f45b3802b1e922d1201ec0690056) (ReplayFast.packedGroup 6 0x309c652439b87362c1c1da8b01025a2c12213c13d1865107e621813719fd0ee66128139194500ce019802286a70ee41a94411883e104465e441fa07a04f409d8c1c8823139c62144018b96039c22690c887f30b5c15c433d826630fa0f6c139181d02de33d81ec8163350c645833d1a7502be05780b3016102be05880b7015e30fa148c4f305210d8610e8580843f118c1b040bd805e13b427b821f095902d602180bc816302c405680b518a102c661b80b11a3d02961fc8c85014a30da05cc0430172018a1fcc0ad014e302a1f8c58b0a9d0fa600d81028307060c6f3818a87cb02a40578c0887c3038408143df9d0a081c7c643d9884e107c455435f83be0d7a145c28b14b50f2627784fd06450f0e620813719f90e8677b8026872702ac09e86ec872304d409b8c12815730e4055400383ba000a1c4c42311350e0e2fc88c283d304ac0f48026859b0e3476085d481ff032401a400b8086002a002c0d7059a03fc0c3800486a713f427a8352870332a467c813918590d3e6988cd3025a3442161c2c3069d060e0c181a486f7227421688a486eb09a4136898e869f0d3c4744373826604bc65a40bd817a018a17ac2f50a6e0d4a14fcdcf125106b60d68c3b1a4604fc65a41ad853e04ec0d6436188d611a46d5435984de21320e9c1d3093e086a1a7c8c904de234a161c2c3069d0d5e1ab8a03138209a44b8435786ae24fc137898286af09b413589348457045c0f340699ce201a20a3c22b1f8604aa0a2c7610f06051c3f6406980d20514563434f91ba09a446842c384da09ac463429f853e331a127c43d0909086e10d892511ae248408985f311c62154491407f898a01fa10dc8d71242086c471800911fd091e0dd826d048d086e42a892304363da448b421b8bf22482090c21b0242093a0d6ccb5027a305a084c5c5205103ee2fc8a42812317e455e4085899e42b2008c10905860eb4042400582120f8473d8010800706b4325861f0122000c00280fa833f09b4793417b869e17dc2fa89cb08461c640bd85f7069e17d457b8357157616942f389290a5229c40cf897a86af108c38c85f7069e17d433a85a30922179c53884e30a5225ec10389cb1182092c7048a108497083408b824a869f145c5e0845707de10541a790bc86a3115c20a434f88ae0fbc133841482f714840bd409b813605d40b14343856e152a19fc17500c5085e137821685ef169c151852308560bc41c68cf7067d0436084810d1945002e00582f68683002c1f84339801629b219bc00b06a10cce0058adc865b002c7bf43278016298a187c00b1ba50c16005900e85df002c1ba42df801639b2168c00b18210b2e0058e6e857b002c1c842058016081215bc00b1c950ad60058db2854f002c26c42a5801637b2150c00b1bd1009e005802680c7002c031427d8a52080210bc197042d08be46f88f704ba20f2108c21104de09b44c2421783fe383c248420f872a0e3c15d420b80160b8472041158a220452101c5c105a1051622b81448313014c0c442018b461fa20f5c5c503d5063e294818e83df1624780414784d2051a0f6c2bf0549073e0538c04833702943364199805e173a0c5c02f045d03f601784b6818f17043aa40798b9a0dea02fc00b05ca031a02ecd43191e0ccc69e40579d6639cc37740398e420e2201bce69010900d60058dda8067077c0ee8d648047324c64881db1935007e00f8023025500a60178217045d004608480fc801f13442a2400b80ae00d402e800b0f6608343cb400b80ba082c01790a104e2004400781a10072127401a8033006e017c72184d5001608343ae87ad03321a8c26381970c7e352c0e78d56801700e43c7805d041600bc8508e430f16131c008875b0a4a00d43b881bb0e8e1c9c391805f093a1354139827104ae1574005858b0a12123401980290bae387c38487070d8e1954362852f10b208ec25090110b7e1df43ba82c9060a062c2fc83d9208207bc623405d801600e42c58509091a170402b80790f2e01742eb870708923a1c42c87810b2e07b43be405d80f20174005825b0e8d01e602e800b0072162c2848057002201e43b68e3903760c9c12e873e80f301e402e800b0072162c28480110336096c0dc83270bf209a47b487628337017400580390b161424008819b0bae1c046e88a650e89066e02e800b04ba1c9203cc05d001600e42c5850900221d9c3c781bb04d20c9c12d874e80bb00d400580570f661eb42fc8f690f4d00e601a80370072017403c87a880bb080400580370072066c342874d04b61e24532820d04d219c4333880b0f12015c02e805f1ca20e4c7218806833700d428a819b10150806008803700721d9403cc5150d09002e01a8f1300221da43d787930402299433986d100f2015c419800b101e080c2d688191eee208a101cf1300ae3a1c41942019e261ebc3a982590e71047e0db82592082182453240799e2600d43d78793104601e43ea40d3889a1042067c19703fd015e78980cf0faa3c4c0678823006a047a006c53106e210d47b8400b80ae003400580d2819f033c10085f30f1d00d601a8037005e09846e442018b1a08042888115041e0984101420f805e00d401b8dc9040717cc3d64201805e00d401b874f022606646e48748833309843a4411584d6096c1a74011802204542f9819883371f3c3c480090f51))) (q (ReplayFast.packedGroup 6 0x1f404783490bde06dc14882490bde1074047807d0b0a014c17e82b51c2e1c2c47e85d6836f06dc0df81571e490ad61c683f302220792124c2910a760a441a48373011e11242cb85ef083a09244f589f313b61a8c2ea82a3065909262c282b5154226a45278117041a0bc46f0824907ea137475c42b58b0a0ad417e81170bae090c6f084dd0d82235215ac7090e021b443588dd1056a1754560819505950dce74382908693390c1484347871a167421582a31c520cb616686b70da216f437b42fd80a629fa165c96514ca26ca15aca59022e3e7a14dc13306150a561788e010ba904a60948f8106590a4678980108503171c1a44255822e0a6a0ffc48f032a0ba43884195840e07fc37b8195098a07d47424251897216020dbcfe315422ab44ae89071552161415681b70a22147210fc585091e3b220fcc2951d91073e18083ea8343385c3858e9483370a045c4417f9e962de20b9ce1704c505c61c08373187604b460b41598af615cc2be82cb039904765638117140501c618e807081af00ac14483c880d301a450e83db144d027e04f80d6813711a404d409f843e027a06bc21f1a8e117c69f40bf817e24c42fc892e817f17dc2fa892c815b134c03140a782fe064a04fc46508b6350a04dc46519f501a61eb83d3143d019e2358d14800b001403382550311019e27280059eda001403380a7015a027c7a4812506f601a4208808707c2026a056c2b502be0dec1da8434814f019c00280bf014e094423688b310c6127442740a780ce001405f81111b12138c0cd409f89c6019a04acb9302bd019e05f81888023023c02982fc800b3db405f801103ca0dac6858d871a56043c04a8f8903c23174459886b015a019c0b986390c62029c22a8159013e0df400240a79a160fbc0ac811d01ae33aa04ac36b1a56361c0878d0b192e029c0b886390c3a073c0ec83571af500460ab8111017e055400884e304321154195819b1b0e34ac6758c971af607e408780a7046e05c46ad86390c3a06840ec80948337066c308834704be243c483891f11aa09f4465419b9166227445288630c2209f442b401182aa0dac6c38d2b19d6325c6bd810f014e05c431c863d0c3a1ab40088d8306ae076404a819b065640647f890271db20a446e281f686d70dac1a5c34b04be0974470434b923a09645004347958a2ab457589bf12de09f6137827c83f3361c695810f1a5633ac64b80a703f205c2002c3470696364c6888d9719da363c1d68004872f25c42f9896e86fb09b442b436b91623f74421434587a6227a188c311112902fe7b680be86230f5c44640c5818a0c4205fc4cf017e115413c836b061a0df41a280cb097e0784188cff91dca0c421becb8b08d22fea1b7c5f50bee2aea1b5c4cf061a02fc1b584551ade0dbc6f8436b899e02fc22a837d06d60c321bec4f106fa0c320fcc1f90c710df60628f46837f06fc7ed40bf861a02fc1be8dc7072e101407b8434880b3db425f437d817e0df47a48f6d1d5213c205fce1b080a141c2828b9301ee006c05f815a880b1014283cf490a0b3db47fc84f089f30b6c16a828689e3104425f417d82fa2bf217dc25b05f5066e62e819b192d13ae4ea84e79482044c4c6404d90de013446044e5971211a45fc44e382520ad226fc1bd0dd1136e2f9808e89b30df41bb8062899f133c22d84631a89133e6d684691a9112de3598928895b12b45004341896e230a12ac4ff0afa0d0412a44cd92fe398450a40cd86fa0332265cb6d171604bc59043b98772339a0f6c1ed191913266268cc302723472026c04d1189130e38685f3095b12b457540eb8b6203aa260c4c1197e31140998d0083b7130c0ed81df18fd130e64081dd1a0913062608cb1025e307a260c139025a30d225bc4b7113112fe25f85f90bee231225fc8c10bea230a25ec301099912de438800910d112ce2998ec485fb0bf4547423595aa08d456c430185ca0c02256c113137d12ae57d823115e912964968a111f7e272a194c519065112862fc817c81e303c42a6449f89e213e42a543298652152a0f5ce950a1207ac384449d84de366a24ccf8902b5124e29c905a89030cd41988c8888f3106c7b9841488531714842435386a60d52077c53101dd01f6226807c864f146419342fb908a20ec08988388313023c0c482fa86ab13f427a835487770eec1e08162884311e4210888b08462202210c421085222aa23cc8b3110610bc452447786620cd463d4211842211dc5098269139911de108897c871340841c4842f085a294a1c4ca5b08622a8a0fac4ed09e607d21bdc37b11660f64451437b86f60f641c4446d9b1234640988d48886b11b421a8cbd026232ba21ac46d027610d2236cccb1a5604b46854427979204c45b640b39fe21042052c0b301490cf619e8cad08da33ea19ec33d08da04bc60d433d867a32e220fc4771a5d06060c081a087cb338411b8d02816702cc1f24391826604d462e41e1884e107c69540f59e26106a019c39101e9008e019802303c235ca23bcc650272333a213c42718ba04bc68544278262109a227c44f1a4111b60968139185d07b60f68c7c889f314c09c8cc4888b13bc27e831e8743086409083a083c307846aa444387fa105a21ac13519fd0ed606c8102872716742cf859b13550a6616e829887233a74657812f183902ae1c980ab0722) (q (ReplayFast.packedGroup 6 0x1e62d2807881df14e40fb400d9e260032076ce5f099903a60b183e102c101be18782a6801b01bc0bc8371087e05dc2548489007210647c5800c807303bc80e8e9b1ed63e2401c409983722f4203cc599135901be0bc8f6902f201bc03c80ed01322afc53a8a1515b210ac12a81170d7638fc4e789bb04ae1bd436040999c9a03c407489ef13be0e343d88207163a275416f8e331c32153406d86b703ea131404c86d1054a1bdc26886a281d303c44dd8207163a095c11184e7005e065407482ed0a4e08ac35d8e171c7e129408988db03822712078caa513ee0abc4db40ed80de03c407689f913e227844dd8257023e284a076c0ed1376081c58e8257044600bc074829b0be6087c4ee83f1140903c6096811701e2097403789bb040e2c74111802f01d2050c4d88a2b121a2ad41068245037205020a1c11704ba0e340d08291143623e40b99032825b03c403789b915ae002454240f181e204b408b825d028610bc2f98de1135a14fc484414394a6044c4c8412d84ba045c35c85f30dc609ac70b826311b103c6037828b1376081c017822301d203c416540e98a6608c4074816f0966010c05640f184ba03c413585f3136903c624887130c0617cc74a8ac880f305e4037807901e228544fb89ef1286277c4c3826f09221c4c70a908313cd03c603c817900de03c44bf8abf14ea2b6415a81170d7638fc25889ce81e339340788117025a29544b08abb05e209b40c78599096d04b672685a3025a0ad470b8719033e07f2096c951045e1c12078c23315a901e60bc806f00f203c44fc89f113c2284c2ea85851c2e1c2c15688e8823f16142ea8e170e163a542a78a0913ae0de47b583470d4503c6076829b0b460e342f989dd04220cea076c5f313e901e6037825d00f203b408b80f112c6295c55e852b05e216140db8ab5025a3b2408f8a2a825b15842ac856305020fda08fc58506f23dac55c848f1c3e144448640f184ba03c42ea842b0d6e385c3688263023e24bc2ce85850a9e23c41bc8f6b12560a8c37b85bd0599047e12e85d51c2e1c2c74a8263043503c6539858501e2090c47c40f183d6266a076c07900de2b5c2c280ed04862452076cad70b0a2a9c0f589b880f3097403c811701da10bc11585f31bc2385c1238263119903b6063825d0b4610b42f98705129d01e6037807901da17cc55140ed81da17cc4b340ed8862168c12e826d033e1c4c3378a190aae180c2f98243122101e62f98a5a80df10dc03780ed00f21ec40bb820e80f301bc0be806f00f22aec08989ae80f301bc07681950a4e01e427385c7086e05dc4dd902304ae089409689cb1346236c0dc851301e207fc16f89c51ed62722078c28f044e1a7c0f740ed80de23ac076897f14ea285452284cd139e0834078867302862862078c2e90b8e06ec4988513023e020c83281fb095503b6475806f01da27bc4ef894313aa261c137821713ce124435187150d3628440f78289051e0aec50340ed842623ac0ca84e701e207240768aba81e307f4078825911b6044c49640f18862168c0cf87130cde1c5c1369079207603c20fec939022625ea0cac1fd14e103c653288da80df080c03c806f1376095c07889f113c227a44eb8a130b1a143c17c85d70d461c24368819481e30a6c103821f0a1e0a0c2f989e50b1a03c42eb8a050e1208c436881950d45080e475806f057225144c489f113c227a44eb85ab0a560ba4509820305f30be43838f2311d10be634d81ef05120a3c50482bb805e0212101c6a3091e0a8c0cb84b50d9a080c47442b98536087c28782830572163415d825f0be6239215dc5f30bae08443068700857317cc4f240f18b1a143c2eb839f0e12131434580f0853717cc4f642838be6277210fc5f313a501be037843702ee408c107c20705be396203cc533086e146417c840b06f201e419281bd1dca0164182412d886209ac2488d3319aa1c4c0968fde83f317cc4cb406f80de07e44b185f312bd07e621b81770c4e083c52b8a2b157a16140fc82691361083e21b81770c4e09b4063820f03f216342c28a78841f17cc51340c78be6294a037c06f018e25f44ad80091275031e12e85f312ae0aa449b406f886e05dc31382b9018e0a6c107828304ba143c174821f0b1a0e1476485d7091e158c38487070e022be4345869b1ba20f5403790a7026641a41858b7f06622e3210fca9d043e2a6214dc25d0506143c17482bb0b1a07e476485d704d2084424685630e121c1c38089c70d161a6c6e88f6b00de429c1ad829a85772a744d2858504d207e2141c2831445031e295843702ee189c0dd825d04da124438b87130be619bc3018a1920f2155c063824311d90ae615c824194e6090452542b984ba17cc52382a9132d0a0e1ba89fb131d07e612e81f8845f0964117420f87f20aec14182b9041e13e424442cb9546044c4d341c9839229e215ac42b04a907ae10685ab04ba1c040f58dd114ca25aa157c11304d629c424887130cde14fc496429184ba08342d5838d022e17542158de10d820a040dc8585125d07ae38086b10e0e17041c687b8836f12340f541a19372266c4e381a10ba905e6036807d9e2601f40bc808e80fb0d2414883730aee06dc12b825f069601f40f28ebf0222241c487891911aa232c715838d032e107422983f3055e23ca124c3ab075233c20dbc2910492) (ReplayFast.packedGroup 6 0x4ce5e38b8902762d22096cc0117e211845c441039e520d4a076cb7116f22c1c0e98b9081c739740768e6a811b3c4c20c407782fe3d2c5b08135167d01c65b2812d160e04dc5b0403588ae10f40064021805e000c0108e2500ce05542268451076a07f2010c06702aa000c046807700ce05540018021172600bc21a807109da176c755801b08f2040a010c067172601dc0338155000610d401a8317005e389423c80e30312040c2d9818b0042128c0c9403580ee000c0338155086a00bc712803480ef019c0aa8003172602aa033c0770932019a097c08f00a607c2052c01501ed02362e485cd082a0292038c0c300e20232052c427171501de0338ff102ad019e001802f1c4a055c10380a50b9614bc42c816f03c20f9c09780670a8201da097c85900f9042625787e0814b000c0ab8207041202940178e2502de07840f281eb08f204bc1f3810900fa019c0b8807508d237c41d682d51a5901de0ad813300ed05b60b6817182e217e42fa882e82e320dc2fb882682df3d240524157800609e2052c003005e38940558fcf082100f6052803d1726066a052cb9301d1022e02d828c8007000c03dc3b106420e9200ec4f509de0a12001c273044a099c001801d0b9611342288213082e02347fc807a803b09c400e4035882e022c22383e8803b00d400180a5003a0c740d48f8904ce00bc2a584f70a5a056c23c85b301c502960b980358006098413380351fe2081c052407b831a01f201ac03500063e24130826700f6391c052c1eb069d01ee1308ea9204e05ba00ec2670835000e133800300f6000c01a826104ce09c400e817103d6071c20a401d87fa110c0ab81f6800700d4019815702aa079c226845104c200cc00e81e71d42390c13881a5089e02940e7800283cf3a84130826704e2391c0f541c78dd2106a0dec5f709410626017857701c505ce1338fce806b140427984fb006a40b406281b482df05a40c4403584e200d2056c20909f613cc15b80ad0a8a0b6c8564035844a00d2099c44b082900d60de8267006a01ee2268414806b099c13081bd00f611e41338261037a01ec0b886a909f61404017807d043a06d418484d903ce0b8c01a84171fda05bc1fd825103e501ee27d850109e600bc1fe844300f6055c82d801d0266071c0f981ed02e611520f6c1a509760bd41b3836d054906de0db85f50bee272a0dec271037a09840998225006504ce22684fb0a0213cc017807b02ae100400e85ad0266071a0dec2250066055c13881ed1d42099c27d84f30a0200cc03d8261005e113c0ef830903ea06f40f98ec5008e12e4073905b004e0e541b042178bf2284a0c6c18d0619084e2978519018a40b42a5412f99ca308c0978ce2841f17d4538420588ce2c1c5bc813f167d03a67cb8b8881371a4c1b140678212349c033809b08ca03a20c4c30d0311080e15f82c917cd07fe2758a44827b152c098c54d0a5a1352084c109078604f40988c3083fb105421a41c1860207041e341258742049401341fb99aa04e46994173803a07cc0b981a483ef03340a3805b06ee15346da832883eb067c1cb808e83d7079c1ab40038772000c11b84c883cf08442fb85f90999072629982051ead05ce2d8817280cf11ac2348c71025e019a0e0c04902ea0a8419f82d50a99043670c810c836f273c4e685f9138106d62798e0682db05b4047419f836a067c4bd41b58bee17e44bf41a19ee6382c6e0849f1f46135a0cfc5f512f904362a5852d034d031e6ac8d6b03ba325203ccc5d018e342a001c079021a0ee40f68003099102c624080b0821334a40848d08831f09044f0418199a204d4687417d9a1a04dc6324173892e124a0a0c139181904ce0d281f2825b2d945bc4109825e316a074c137187d01c60618070818f04cc665406980d2020418c40919c8a159a03cccdd1a8a04e4639407586de024455f403980ea00340bc80f1087e05dc1b884a90072106203ac1791ed200343088075025a00340bc8079157e29d42ea8a7512fe0bc42e286b7106e05dc770826104f213cc27d893101060adc16f8af509a6151203cc3ef1c9a031c52a896105e2079408889af00f20fd4137829e818f084c0bb8ee104c2079413c84f309f6070c0888201018e0adc16f854509a603f2063c76b04de1e5203ac00d0c2204b40068179018e05dc770826103ca09e427984fb00ea0444074841d0282295c4b1890d05e237e40844141871a0fcc35b8e170da21c2c0b9817d11a205044be417d82121d6446e80cf12560adc16f800e82e723e453981418b0a0ab2084c2f10b8a144415681410aaa1adc71440c78b8a3b840f281b50222042403c80c705e2079c35b8e170e161c6449485f302e6257a084c5c5071a168c2f986e30d6e385c385871902fa0bc4293892902e6233428882ad0aa604220b9c26f02e623620bec94f04fa265a0b9c51102830ab42a98c2a825b00340bc812d0c2203c456c896902ee3b8413081e5038a09e44db8eab04de3d240d6412d801a05e409688030281050e1bc8519064905063fc81771dc2098430881e509e6140c0e281c3024209e448a89b90302009c755825f020605040408a3105de0c8c14980fc8283308462a412d801a05e440185f314b617cc0bb8ee104c2184427984fb04f22a8c4b387f1136a0b7c15b82170a8a1344567411f832e357a078c4370251)))) (q (q (ReplayFast.packedGroup 6 0x21644b040cb84ee054c0a685f90196319c2de846518da03fc0be40cb847e07ac4a1844d1c86105c062c1a7004501c609b8d0f1a2e034c0f5405180e20142061c06b04ee0c0419f406b804200d601a885500d502f612e81171a1502ce1f182b6816311bc01bcf13006d0296428884d0012212a01bc2df006d0216138824c80cf098413c40018002019a010c0010041020e00084de80f700040624077800202f2032c0010395016e000819880830004073403d8002037201dc0010b0100de079840b008200dc454803d081622ac2f988a6806f00f402080f300b600dc4378489118a23042cc8897070e2c7442e826d067610fc444403780b60104079806509120e1c03b85f3163a10f401d8037087e0cec443407790e210742c6843f11163a4c70b870b0486212202dc5c5008203cc244841d00ee225c4608b1d109e10fc21e88891142211c1788e930d6e0d1c041805a80ef122402080f300ca10f458e884f083a10fc0528e931c2e1c6404285f300ee24a403d8864810b3a4c35a869b0d6e1b4446188691146033c0f7802f04c2079445f8289010a086407e40a5910e17cc445406580ca2262051c93d129e24cc004894c812704e4631408b805e064408340898b0a163454e407b84d60d6203bc5990b4a2192038c25d04be2392035c457087a00e2032c5f31129016e45e8f6b116d015610c812480a3284412c892c809f078c57d404188ae388401c403d8882122201dc86d04da216a01bc5990b46227a018c1fb18d500b620e80b0805705dc19c401d82ee0cca00cc0b30869001e21582cc800301dc003805b00020fb400c4007803a00b4000802b051205a401b806305c211140008497092a00741cc8c03025e04b45f8802b000e00c40d5828f06ba0c1c4428103163d001e0008497092a00741cc8c03025e05a401d800700620c54096403b8056125443c828f116900c60008169003a2e240038f49006100de00e802b051200dc26c8444806f00b401d8001092e125400e8399180604bc0b48b89006e001c18a8f49006204b201dc01d005a00041cc8c03092a00ac0b4828915220cbc44a8229000d00de24a8497112100c600e8003045900b600e8001092e125401684e5025d00b6016801d180500b6190801d1f3204ec24b849517e200b416c84d4805b0074000808f00a62e245fc810f00d615cc2bd802d14ee0f2c01e8036805b00040478053003a2e245fc810f17d201ac24b8a8901260a8c01e8e8106c500660b5808b0092011c022801d092e300c5d48be901260422000c01d021613d4000802d0ae611d42f88019003a0412016c3b307320002003c01d03363d1c0744001803a1214220801d091600c4242804f08ae00ac00c80011726001c068803917122fe40498e670be62282000c01d09160dc4242804f08ae000401c802c8003007422b802b074e2e240998bf916920e74028800080630074242848b009e115c21f843d00720894016c01d0056125c5f48bf916920e74159401d80aa00b400e857309ea17ac0b6402d805a007402d847f035d00b600e805b005a0fb400e8031005a00ec277856d0bb6000c0204031803a00b4018803b8116012402380450ae615ec24a8497059e0bac03287e50fba1f7c3f084c708ba104a018c02d00e200740098031011200ea038c01d0e76018639b85f90e5d00ee016801d00b2016c27f857d000601c4126803a808305ac0458049008a125424b872d0e6e1cc439984c7033900ee1fe81468063007404583b2805b007402c801300b600b4207840d014a021c01d8205073609940a3402d803a0124022857309ea15ec01682cf006211ec03285f10fca05543f34031803a00b42bd8573059e016c6c2402d803a016c23881ae803b00c401684ef0ada007403d81590bb6105c26c83b2803b010400e8031005a150c14682d900c209dc22c40618ae615ec0304041808200c401685730af60f9c1f682d717260f3a020c04100ef09dc00e404189de15b403d85db00ee01ec0168031040a13d42b985f1008101de018802d09ea13bc0d48f8906aa15142b9857b0732035422c8061878a05e2018c01d04ee01ec277856d0bb6028c0188061009e01dc01681d500f615cc27a8497045206a407685eb003206cc203808f117611a479d40a380f613bc2b685db00c201ec01681a900e21364221407780f6056a030c3b30063007413b801d09de15b405185db051a01842a18399005a13fc2be86bd00ee00c41298ff300e2055a03bcfcf00ee01b2051c01d0a860e64016800304ea1af4036404181460062018c02d1f26035c221400180560e74164806b08d20002016c0c302de032c016837f1be100b6061816f0a8611c423d847f08ae1254277849b026a3a2c1628fe7008200b40b882070326068c0b98fd5040a00c40764173826a13d42b985f10af615f42b681cd00ee00c45c28b8f172216f41c4417184e205be06184f509de0dfc14685468187030c27784f5073215120aac5f3003100c6015803100d639d2061c05502ee055406183b102b715f424a849b0326062a0aac0d701e5030e1c580c31fe503ce2448437083100fe12d80f2807700ac24a8154805b00ec016803e81db00ac24a80ec82af00ac14484fd09de0c8c439836b07450556398872b051e1ca2020c203005500ee020803b166504ee01582c705922fba09acb471739) (q (ReplayFast.packedGroup 6 0x54413385ef03e607aa021c0d101b5005e00b802382ea001c139814f04ee2e4c0c180e7146e03bc0504017802e05d40038149005e09cc0a7815102ee09dc5c980110bde07cc712819f0212031c180845b0301007671281bc802f05442f78277029e00740388175029205dc021801704e60074038814f04ee05d40a8814902ee004402181090046117c22d842106f60f64195806300aa018464c406384ee01846b8405583b607740548d631ac23cf405283bf0c3e357405b8d5e80870a940d38a37014100760bb8011029e054413b8eb11f1a3c5425f4017834202f41f38d631ae2077464c400b801a215401c4005801600140da8df28017002c7a48ef880170854017818b010a02b40534005805e389400e80170016200c0248005004f09dc0738df2800b0314002401d9d0e075c6b785750a06001c27c8054802f37cc0e281c3004e140c02a84f9002e03240034017838a070c013850300aa13e400b8278800b105c002400b85c2085401780070092002c06483eb0776010a00cc27100d6007400b806305ba0b941558019017640c200cc277003a00647a481e080d709dc035801d04ee12142678010803b0074789835100223c4c13b8037016600e200ec27104ee042c09481111e2602542f78207035a005c0f5837f08ae007400641119f123fc413b810f8216058204acf4904ee0254085c001004104266b38d7503ba3272083c1071b2a116c6c8410788ca117c6cc4105872a0a1a071c0e3099903ce2f080f28197108c065410388f603f2079c5f7098502ee28c831e80fb12fc008407981e617dc107406980d217d410b405f836e26fc26d89c0809b01342fa8382809f013c57b404780be011c241403d809a0bec1b440159f1200f40bb81e502a600542f78c3304ee09cc6838d0b1eda074405f836a802b005403c8c69026e08946bd4015802a00f60f0822500f1005603c8153005e00542e684030aea00f200ac153020617940f2817700f202ec03e845b04e609dc00a830118e604dc6c3407d80fa216408e410398ee04dc1398d8880f300cc081827300f20e4409b8c1c820732bc619813f00f209cc01940a5862642446ee841a804b129c012406d81fe02942fc806c814b211428881b9020602942e085d70aa614ec74388870b5a0a5429188ba820706e428887090a7611247218887114e10a445d40ff8206227407f889e8207040c7b488a282073c4c45085f3113d0156090805481ff17e478988a081fb11fc01b40f394e617e453a40ed86f204c408d40c19f1203040ae40eb82ee00da000c4730001034e21e8052817b00440698310801f003c29680bc801f14b41bf800e81cf06d406e830881bf0e3c21980df081211ec24f406787c6005c073817700cd02c61f1801708720dc474b80b104fd03a6789804c81cf039c21d8f13009a17cc1a040e79e26230443680e70b1a10ec4618865022a2112073c0e708762262073c8951e2617cc44b40b1802e244a000c0010161014e000805281cb00040e440b3800202ca05ec001017900de000803680ab000402a40ad800202b206ec00101fd01be000806e81af000419f400580020012062c00109b1021e00081e880c70004105405f8002017a015c001005501860008336803b000400e405980022652028c001064d012600082de808f00041684045800236d2021c00101c9009e00082bc802f000415b4015800237c2009c001004d001e0318001800e05dc0004007800e004c2e8816c8003005403080450002408a00ac0610086011401a8162800f3da42f7841d05a6004c03080450002000c228814d01ae14ec06280150892001c00b80e70d461e8c3ce82b10f49005e0308047008a09741068145022e0f9477640139e26014400980159c56018402281e508820534000401380b2004c043804300a206fc3b58049002e20dc29481e51006098408887f50f2a09bc00a80ed01d608043f3401580c2011c00a8c4b1ab204fc07b8cc080a33c4c00a801300a204ac22480f3106d014678980dd0ed61ec403086a91f0205dc001805105ce1e5407987c704d203a441b40f38f2a1ec40898826800f0b4c29d800681db1dac40d81970f2903a606e876b0092011c169885910361f9c3ca82a3023d039e3518773032e1d7a003c79107261dfc3bc878d0f0e1e0c15183d7000d03760238043216101860308f130e75018603087430be61cda030c52f1c76018206bc52f05a6010c1038ec481ab045c86f40d3830e0d12068c2e3054900ee7fd83b70075032e13585a502f6385c80484e909c219dc1254053806e1212008c08f00a60042062c45102f100460088a8f10b205e2008c5e1018a174400840c59e262a32061c00300a102f616f83428013002441f40a58892229a038c0a510b501a650885f7142901460358277006a01ac0288f13029a3be40a98069089a05b2034c04703e6105c01187610ebe02f43b5405180d63cbc0a9814d006a09dc02880691e26105c6bd8d6d1a16325c03c835f045206c46a64069806a111c03e805100d6030c79790bd083631740348d8680a301ac061814d1df23c4c13b815300a23e3474280ff01b50146028803506d609dc7978153029a032c028803506d617dc2fc807107ae03141b280be818b113442c8e43082e03144b040cb806a09dc0a9814d019630a46168c07186207ac0ef83d70bf2) (ReplayFast.packedGroup 5 0x2e22b800a801303c4004405982ee0164004404d8b56033c0cb86d50cd608e200cc01900a201f400c827700b2013201fc075007e01a2033c06f123d018e00e800880af17cc14e405190b20136002800880970074045403d81ea018a01dc0910495008e21e815e801303fc0048341001203a42f988950096008c004c52f00760e9c0258e3b00da096c0048844807714ec01d8e43007a0a8c2918f69002210942248051009a0f5c1c682f700ae1a9c1ad807f0bbd016603380d2809721b402c8011009617cc7b4887080b321b42fc804a8013002402c408f811e33cc1248cf4811f023c6d683af1b45023e1248da4811705dc13b81ce8113022c0448017049d0226045801108ae005c267845100420222045c08b003a339a045ccf302ce11a4127801080fb3c4c03e404f9e26013a044cf13097d01a6789806880f33c4c03c40879e260652042cf1303fd020e789823480eb3c4c0fa405f9e26017a038cf1300e901be78980be80d73c4c07140519e262302026cf131151012e789886e807b3c4c45e40399e262472011cf13074e00e404783e7009a00fc00c819f0a6600f40ba8023013a052c0a980150096105420d839507fe020c037403d9e26008404f84cf08360ddc02840399e260e9c22b803910ca230c1548f1300790016130800480c7052c00a405991b23c4c02c88dd0be6236a02cc0591ed2235202ccf1311b617e446c403f8ba2115c02f820d03b208f40f585f50ba2022401f80be808f152c7ab80fc8087121c24f8047055500ee7898888805710cc7b7838f08ae0e9c00e812910b2014c1e883e300ce02cc06f8119024e048c7a4803b0aee165c2d883bd0086095c17f80590532424414b8dbf04f6040c0578515005603942628063083e00c403282c10662026c7e340638422038c03185f307b9019669680931999018e287858500c33b2c2eb4059810e022c02484bc80873dbc024818b0056127c26a8f43020a016201dc433003a014c059802f00ca087413c402781b200ec1da400d801a007600e84470085007600e827702ea009c0d3802302a6010a013ca37000d0076139802710b205dc00e80110bee17d478984bf00be01a40658ad4803b00740a68042803b05dc42c834104ee05d478983cd003a0184073870280c33c4c42c827302ee09dc0cf81eb00c2031c0a98d7c80c31074021c01704ee070406b402383e6010c1ef401d811e12b42c2805f0e1a03cc0d0891f023a026415640178292079400e814f04ee008c0f9801702ee216402acf1303d500760a48177029e09dc011801702a201542f781e5005e05e40f9801d042101560a481e502ee053c13b8023002e))) (q (q (ReplayFast.packedGroup 4 0xcc40a084768027087424483e3005e00640c280ed008a3e0c04b815f0202004a00bc017002238740064017802a00d4004800b0032007421a80ab00a606a4046815f07c6146418d811b07820edc03b813c8023005c0bb801909f614042798015002e011c00881b4802b005400b80eb002e005423e800b1726008a00dc0a3031e021c145801b0be6277406a8a6a803707e40434015802e00d400a80f71726006c0604015802a005c0a1803506f2010a00bc1e50019005600b81e1002a09840064015802e078411084cb002a00bc01a800b02ba03e40138088802f00740318015076a0592008c07b0065003602b8019001a1534262849f00be004403480170a323a5c71b854b00f201d402a803f0a5a06ec027803b009a437c04190b700e1005e00880570032003403180170096041c02a803d01b5005e00c8303013d00360088057001a031400c82791ff200e4111802100a2020400b830300fd005e062846301ea0bca006c057003a022c006807102ea005c02e8059000e0b5407a808e80b305d402c405d82ea018c02cc377000d015e29780190bde00840318519047603742a54051810a015c07d402b80a201f40028058801300ac0058008805b00b402e403980ce01bc02b803880ff31d42348c4480db00640864063806a030a006c00d00c5) (ReplayFast.packedGroup 3 0x3d241e88073000a04ac05c80b5008e1534076832909ee131425380410052165c12b80130586084403585850a220182009c003002200dc7a480090206002c04683e3000a02e405a854d0a32011c00f834d098a14b474b80e5000200c420f80650662006a008c0350092121a001c00300223b84007c1770019000e0098003001e00d4243400f801e3e240874003801e3e2400180168027003c7c480171ff20de4001c00302c1003e00b80150066098400781030019003e00b8261001a005419e80170066042c13084c10bde006400880090912002c04680b10652153428c8b1d098a0094007806d1bea004c00d802d066a)) (q (ReplayFast.packedGroup 1 0x3c00680110012002c0468001002600dc1f180030776058c07083b700b6417400c80cd000d004e00880090016023428c8103006e0f8c072802f0006) (ReplayFast.packedGroup 0 0xac002800f00023da401085ee8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22854 : (runProg 6 (evenMask 217) (s22854,get4 s22854 0) p22854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h90 h92 h95 h96 h106 h120
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u90 Z1421 90) 92) 96)
  have u84 := (R u96 (R u92 (R u90 Z1431 90) 92) 96)
  have u76 := (R u96 (R u92 (R u90 Z1432 90) 92) 96)
  have u124 := (R u96 (R u92 (R u90 Z1433 90) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22854 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4668,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5570,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2342,(R Z6690 u46 46),Z2342,Z2342⟩,Z3323⟩,⟨⟨Z248,(R Z4851 u78 78),Z248,Z248⟩,⟨(R u65 Z1692 65),(R (R Z5765 u106 106) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R Z6923 u95 95),Z2498,Z2498⟩,Z3647⟩,⟨⟨(R u79 Z532 79),(R (R (R Z5154 u86 86) u106 106) u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z7304,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3873⟩,⟨⟨(R u65 Z849 65),(R Z5422 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 Z2076 120),Z6322,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2945 121),(R Z7744 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4721 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1320 90),(R Z5670 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2403,Z6754,Z2403,Z2403⟩,Z3386⟩,⟨⟨Z330,(R Z4874 u78 78),Z330,Z330⟩,⟨Z1765,Z5789,Z1765,Z1765⟩,⟨Z2581,(R Z7032 u46 46),Z2581,Z2581⟩,Z3716⟩,⟨⟨(R u79 Z637 79),(R (R Z5180 u86 86) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1972,(R Z6016 u46 46),Z1972,Z1972⟩,⟨(R u53 Z2817 53),(R Z7430 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3892⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5470 u91 91) u106 106) u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2159 u46 46),Z6418,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7813 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4386⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4760 u78 78) u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1453,(R Z5705 u124 124),Z1453,Z1453⟩,⟨(R u79 Z2437 79),Z6788,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3475⟩,⟨⟨(R u68 Z371 68),(R (R Z4901 u78 78) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u4 Z1825 4),Z5818,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,(R Z7098 u95 95),Z2662,Z2662⟩,Z3763⟩,⟨⟨(R Z675 u46 46),(R Z5232 u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z2008,Z6122,Z2008,Z2008⟩,⟨(R u120 Z2901 120),(R Z7475 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩,(R Z4047 u78 78)⟩,⟨⟨(R u117 Z1065 117),(R Z5493 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2225,Z6549,Z2225,Z2225⟩,(R u57 (R u53 Z3110 53) 57),(R Z4542 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4804 u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5735 u124 124),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2463,(R Z6848 u95 95),Z2463,Z2463⟩,Z3546⟩,⟨⟨(R u65 Z424 65),(R Z5108 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1862 68),(R Z5844 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z7178,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3808⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z5283,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R Z2053 u56 56),Z6234,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2926 57),(R Z7599 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4224⟩,⟨⟨Z1146,Z5541,Z1146,Z1146⟩,⟨Z2267,Z6618,Z2267,Z2267⟩,Z3211,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4676,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5576,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2347,Z6716,Z2347,Z2347⟩,Z3341⟩,⟨⟨(R Z277 u86 86),(R Z4857 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1712,(R Z5769 u106 106),Z1712,Z1712⟩,⟨(R Z2505 u128 128),Z6939,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3674⟩,⟨⟨(R u4 Z555 4),(R (R Z5162 u86 86) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1945 u46 46),Z5974,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),Z7357,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3877⟩,⟨⟨Z871,(R Z5430 u91 91),Z871,Z871⟩,⟨(R u57 Z2091 57),(R Z6334 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2949 57),(R Z7763 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4725 u124 124),Z35,Z35⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5678,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2409,Z6767,Z2409,Z2409⟩,Z3424⟩,⟨⟨(R u4 Z340 4),(R Z4881 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1799,Z5797,Z1799,Z1799⟩,⟨Z2607,(R Z7059 u95 95),Z2607,Z2607⟩,Z3722⟩,⟨⟨(R u79 Z641 79),(R Z5185 u86 86),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1976,Z6046,Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z7448,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4004 u78 78)⟩,⟨⟨(R Z969 u91 91),(R Z5474 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2194,(R Z6434 u46 46),Z2194,Z2194⟩,⟨(R u57 Z3014 57),(R Z7833 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4398⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4767 u78 78) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1472,(R Z5715 u106 106),Z1472,Z1472⟩,⟨Z2441,Z6808,Z2441,Z2441⟩,Z3500⟩,⟨⟨(R u68 Z378 68),(R Z5059 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u4 Z1833 4),(R Z5825 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2680,Z7129,Z2680,Z2680⟩,Z3782⟩,⟨⟨(R u79 Z732 79),Z5256,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z2014,(R Z6154 u46 46),Z2014,Z2014⟩,⟨(R u120 Z2908 120),(R Z7483 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4134 u86 86)⟩,⟨⟨Z1081,(R Z5501 u91 91),Z1081,Z1081⟩,⟨Z2238,(R Z6556 u46 46),Z2238,Z2238⟩,(R u121 (R u117 Z3136 117) 121),(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4812 u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1564,Z5741,Z1564,Z1564⟩,⟨(R u64 Z2473 64),(R (R Z6852 u46 46) u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3577⟩,⟨⟨(R u65 Z431 65),(R Z5114 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u53 Z1874 53),(R Z5851 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),(R Z7223 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3835⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5290,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z2058,Z6270,Z2058,Z2058⟩,⟨(R u121 Z2930 121),Z7613,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4246⟩,⟨⟨Z1154,(R Z5550 u106 106),Z1154,Z1154⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6638 u46 46),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R Z3258 u128 128),Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1253 57),(R Z5584 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2395 u106 106),Z6732,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3355⟩,⟨⟨(R Z302 u15 15),(R (R Z4862 u78 78) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1739,(R (R Z5776 u106 106) u124 124),Z1739,Z1739⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6967 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3684⟩,⟨⟨Z599,(R (R Z5169 u86 86) u124 124),Z599,Z599⟩,⟨Z1954,Z5990,Z1954,Z1954⟩,⟨(R u53 Z2762 53),(R (R Z7366 u46 46) u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3881⟩,⟨⟨(R u90 Z899 90),(R Z5455 u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2123 121),Z6342,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),(R Z7782 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4360 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4729,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1352,Z5686,Z1352,Z1352⟩,⟨Z2418,Z6774,Z2418,Z2418⟩,Z3441⟩,⟨⟨(R u4 Z347 4),(R Z4887 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1808,Z5802,Z1808,Z1808⟩,⟨Z2634,Z7065,Z2634,Z2634⟩,Z3733⟩,⟨⟨Z655,(R Z5192 u86 86),Z655,Z655⟩,⟨Z1982,Z6070,Z1982,Z1982⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7457 u46 46) u95 95),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,(R Z4028 u78 78)⟩,⟨⟨(R u4 Z982 4),(R Z5480 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2210,Z6470,Z2210,Z2210⟩,(R u121 Z3039 121),Z4416⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4774 u78 78) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1497 u95 95),Z5719,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2446 79),Z6823,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3527⟩,⟨⟨(R u1 Z389 1),(R Z5072 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1838 4),Z5830,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2698 120),(R Z7140 u95 95),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3789⟩,⟨⟨(R u79 Z738 79),Z5266,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z2025,Z6186,Z2025,Z2025⟩,⟨(R u57 Z2914 57),Z7541,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4180 u86 86) u124 124)⟩,⟨⟨Z1090,Z5525,Z1090,Z1090⟩,⟨Z2242,(R Z6581 u95 95),Z2242,Z2242⟩,Z3158,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4825 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z5750 u124 124),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2482,Z6869,Z2482,Z2482⟩,Z3593⟩,⟨⟨Z453,(R Z5137 u86 86),Z453,Z453⟩,⟨(R u53 Z1885 53),(R Z5860 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R Z7274 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3854⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5297,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u120 Z2064 120),Z6294,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2934 121),(R Z7655 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4314 u91 91)⟩,⟨⟨Z1161,Z5558,Z1161,Z1161⟩,⟨(R Z2316 u46 46),(R Z6658 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R Z3263 u95 95),(R Z4640 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4702,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1279 121),Z5661,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6740,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3375⟩,⟨⟨(R u79 Z315 79),(R (R Z4867 u78 78) u106 106),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1761,(R Z5782 u106 106),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7004 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3707⟩,⟨⟨Z618,(R Z5173 u86 86),Z618,Z618⟩,⟨Z1966,Z6006,Z1966,Z1966⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7392 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3885⟩,⟨⟨Z938,(R Z5462 u91 91),Z938,Z938⟩,⟨Z2140,Z6382,Z2140,Z2140⟩,⟨(R u57 Z3000 57),(R Z7788 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1363 u28 28),(R Z5695 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2432,Z6783,Z2432,Z2432⟩,Z3469⟩,⟨⟨(R u68 Z361 68),(R Z4893 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1816,Z5810,Z1816,Z1816⟩,⟨Z2648,Z7076,Z2648,Z2648⟩,Z3739⟩,⟨⟨Z663,(R Z5220 u91 91),Z663,Z663⟩,⟨Z1990,(R Z6086 u46 46),Z1990,Z1990⟩,⟨(R u117 Z2845 117),Z7465,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4042 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z5487 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2220,Z6538,Z2220,Z2220⟩,(R u64 Z3063 64),Z4508⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4779 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1508,Z5725,Z1508,Z1508⟩,⟨Z2459,Z6842,Z2459,Z2459⟩,Z3538⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5099 u86 86) u91 91) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1854 68),Z5837,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),Z7149,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3801⟩,⟨⟨(R u79 Z749 79),(R Z5275 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2029,Z6214,Z2029,Z2029⟩,⟨(R u57 Z2920 57),(R Z7588 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4188 u86 86)⟩,⟨⟨Z1129,Z5534,Z1129,Z1129⟩,⟨Z2252,Z6606,Z2252,Z2252⟩,(R Z3205 u128 128),(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4846 u78 78) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5758 u106 106) u124 124),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2489,Z6893,Z2489,Z2489⟩,Z3613⟩,⟨⟨Z493,(R Z5147 u86 86),Z493,Z493⟩,⟨(R u117 Z1905 117),(R Z5867 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),(R Z7298 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3861⟩,⟨⟨(R u1 Z814 1),Z5306,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u120 Z2070 120),Z6310,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2939 121),(R Z7735 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4328 u91 91)⟩,⟨⟨(R Z1180 u95 95),Z5565,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2321,(R Z6674 u46 46),Z2321,Z2321⟩,(R u64 Z3276 64),Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4670,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5571,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2344,(R Z6694 u46 46),Z2344,Z2344⟩,Z3331⟩,⟨⟨Z249,(R Z4852 u78 78),Z249,Z249⟩,⟨(R u65 Z1698 65),(R Z5766 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),Z6927,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3649⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z5155 u86 86) u106 106),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1925,Z5962,Z1925,Z1925⟩,⟨(R u117 Z2751 117),Z7322,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3874⟩,⟨⟨(R u65 Z851 65),(R Z5424 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2078,Z6326,Z2078,Z2078⟩,⟨Z2946,(R Z7750 u46 46),Z2946,Z2946⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4722 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5671 u106 106),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2404,(R Z6755 u95 95),Z2404,Z2404⟩,Z3413⟩,⟨⟨Z334,(R Z4875 u78 78),Z334,Z334⟩,⟨Z1782,(R Z5793 u124 124),Z1782,Z1782⟩,⟨Z2582,(R Z7049 u46 46),Z2582,Z2582⟩,Z3718⟩,⟨⟨(R u79 Z638 79),(R Z5181 u86 86),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1973,Z6018,Z1973,Z1973⟩,⟨(R u53 Z2818 53),(R Z7444 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z3915 u91 91)⟩,⟨⟨(R Z966 u84 84),(R (R Z5471 u91 91) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2161 u46 46),Z6422,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3011 57),(R Z7823 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4388⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4761 u78 78) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1469,(R Z5706 u124 124),Z1469,Z1469⟩,⟨Z2438,(R Z6789 u46 46),Z2438,Z2438⟩,Z3488⟩,⟨⟨(R u68 Z372 68),(R (R Z4902 u78 78) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1827 4),(R Z5820 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R Z7103 u46 46),Z2665,Z2665⟩,Z3775⟩,⟨⟨(R Z676 u46 46),Z5233,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z2010,Z6130,Z2010,Z2010⟩,⟨(R u120 Z2904 120),Z7476,(R u120 Z2904 120),(R u120 Z2904 120)⟩,(R Z4048 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z5494 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2233,Z6550,Z2233,Z2233⟩,(R u57 (R u53 Z3116 53) 57),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),(R (R Z4806 u78 78) u91 91),(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨(R u96 Z1530 96),Z5736,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u64 Z2464 64),(R Z6849 u95 95),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3548⟩,⟨⟨(R u65 Z427 65),(R Z5109 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u68 Z1863 68),Z5845,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R Z7179 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3823⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z5284,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R Z2055 u56 56),Z6246,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2927 57),(R Z7600 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4226⟩,⟨⟨Z1151,(R Z5544 u106 106),Z1151,Z1151⟩,⟨Z2273,Z6622,Z2273,Z2273⟩,(R u64 Z3219 64),(R Z4610 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4682 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,(R Z5578 u124 124),Z1235,Z1235⟩,⟨Z2376,Z6719,Z2376,Z2376⟩,Z3351⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4858 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1720,(R (R Z5771 u106 106) u124 124),Z1720,Z1720⟩,⟨(R Z2506 u128 128),Z6940,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3675⟩,⟨⟨(R u4 Z557 4),(R Z5163 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1948 u46 46),Z5978,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),(R Z7358 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3878⟩,⟨⟨Z877,(R (R Z5451 u91 91) u124 124),Z877,Z877⟩,⟨(R u57 Z2093 57),(R Z6336 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2951 57),(R Z7773 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4726 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5679,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2412,Z6769,Z2412,Z2412⟩,Z3425⟩,⟨⟨(R u4 Z341 4),(R Z4882 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1802,(R Z5799 u124 124),Z1802,Z1802⟩,⟨Z2608,Z7060,Z2608,Z2608⟩,Z3725⟩,⟨⟨(R Z650 u78 78),(R Z5186 u86 86),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1977,Z6050,Z1977,Z1977⟩,⟨(R u53 Z2822 53),(R Z7449 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4012 u78 78) u106 106)⟩,⟨⟨(R u4 Z973 4),(R Z5476 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2196,Z6442,Z2196,Z2196⟩,⟨(R u57 Z3015 57),Z7834,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4402⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4769 u78 78) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1473,(R Z5716 u106 106),Z1473,Z1473⟩,⟨(R u79 Z2442 79),(R Z6809 u95 95),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3501⟩,⟨⟨(R u68 Z379 68),(R Z5066 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1834 4),Z5826,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,(R Z7133 u46 46),Z2681,Z2681⟩,Z3784⟩,⟨⟨(R u79 Z733 79),Z5257,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z2021,Z6162,Z2021,Z2021⟩,⟨(R (R u120 Z2909 120) u128 128),Z7499,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩,(R Z4164 u86 86)⟩,⟨⟨Z1082,(R (R Z5506 u91 91) u124 124),Z1082,Z1082⟩,⟨Z2239,Z6562,Z2239,Z2239⟩,(R u121 (R u117 Z3142 117) 121),(R Z4558 u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4819 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1566,(R Z5744 u124 124),Z1566,Z1566⟩,⟨(R u64 Z2474 64),(R Z6853 u95 95),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3579⟩,⟨⟨Z436,(R Z5131 u86 86),Z436,Z436⟩,⟨(R u53 Z1877 53),Z5852,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2736 53),(R Z7253 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3837⟩,⟨⟨(R Z780 u15 15),Z5291,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u120 Z2059 120),(R Z6278 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2931 121),(R Z7643 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4248⟩,⟨⟨Z1155,Z5552,Z1155,Z1155⟩,⟨(R (R Z2293 u76 76) u124 124),Z6642,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R (R Z3259 u95 95) u128 128),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 Z1254 57),(R Z5585 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6733,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3357⟩,⟨⟨(R Z303 u15 15),(R (R Z4863 u78 78) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1744,(R Z5777 u106 106),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6978 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3691⟩,⟨⟨Z605,(R Z5170 u86 86),Z605,Z605⟩,⟨Z1961,(R Z5994 u95 95),Z1961,Z1961⟩,⟨(R u53 Z2763 53),(R Z7373 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3882⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5456 u91 91),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R Z7783 u46 46) u95 95),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4730,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1353,(R Z5690 u124 124),Z1353,Z1353⟩,⟨Z2428,(R Z6775 u46 46),Z2428,Z2428⟩,Z3445⟩,⟨⟨(R u4 Z351 4),(R Z4888 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨Z2635,Z7072,Z2635,Z2635⟩,Z3735⟩,⟨⟨Z657,(R Z5211 u91 91),Z657,Z657⟩,⟨Z1984,Z6074,Z1984,Z1984⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7458 u95 95),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z5481 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2212,Z6474,Z2212,Z2212⟩,(R (R Z3050 u91 91) u124 124),Z4418⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4775 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1498,(R Z5722 u124 124),Z1498,Z1498⟩,⟨(R u79 Z2447 79),(R Z6825 u46 46),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3530⟩,⟨⟨(R u1 Z392 1),(R (R Z5088 u86 86) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u68 Z1848 68),Z5831,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2704 120),(R (R Z7141 u46 46) u95 95),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3791⟩,⟨⟨(R u79 Z740 79),Z5267,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z2026,Z6202,Z2026,Z2026⟩,⟨(R u57 Z2916 57),(R Z7542 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4182 u86 86)⟩,⟨⟨Z1093,(R Z5529 u124 124),Z1093,Z1093⟩,⟨Z2243,(R (R Z6585 u46 46) u95 95),Z2243,Z2243⟩,(R u64 Z3169 64),(R (R Z4578 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4842 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R Z5751 u124 124),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2484,(R Z6874 u46 46),Z2484,Z2484⟩,Z3594⟩,⟨⟨(R Z461 u26 26),(R Z5141 u86 86),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u53 Z1887 53),(R Z5861 u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2741 117),(R Z7283 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3858⟩,⟨⟨(R Z784 u32 32),(R Z5300 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u120 Z2066 120),Z6298,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2936 121),(R (R Z7656 u46 46) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4316 u91 91)⟩,⟨⟨(R Z1176 u95 95),Z5559,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2318 u46 46),Z6662,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u64 Z3265 64),Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4704,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1280 121),Z5662,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6742,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3376⟩,⟨⟨(R u79 Z316 79),(R Z4868 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1762 u106 106),(R (R Z5786 u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7005 u46 46) u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3710⟩,⟨⟨Z619,(R (R Z5175 u86 86) u124 124),Z619,Z619⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨(R u117 Z2784 117),(R Z7407 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3886⟩,⟨⟨Z941,(R Z5463 u91 91),Z941,Z941⟩,⟨Z2145,(R Z6386 u46 46),Z2145,Z2145⟩,⟨(R u57 Z3001 57),(R (R Z7791 u46 46) u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4378⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4754 u78 78) u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1364 u28 28),Z5697,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2433,(R Z6784 u95 95),Z2433,Z2433⟩,Z3470⟩,⟨⟨(R u68 Z365 68),(R (R Z4895 u78 78) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1817,(R Z5814 u124 124),Z1817,Z1817⟩,⟨Z2659,Z7077,Z2659,Z2659⟩,Z3741⟩,⟨⟨Z664,(R Z5221 u91 91),Z664,Z664⟩,⟨Z1992,Z6094,Z1992,Z1992⟩,⟨(R u117 Z2846 117),Z7468,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4044 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z5489 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2221,Z6539,Z2221,Z2221⟩,(R u64 Z3064 64),Z4510⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4781 u78 78) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1509,(R Z5729 u124 124),Z1509,Z1509⟩,⟨(R u64 Z2460 64),Z6843,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3539⟩,⟨⟨(R u65 Z418 65),(R (R Z5100 u86 86) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1857 68),(R Z5840 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z7153,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3803⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z5276 u106 106),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z2030,(R Z6218 u46 46),Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z7593 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4194 u91 91)⟩,⟨⟨Z1134,Z5535,Z1134,Z1134⟩,⟨Z2254,Z6610,Z2254,Z2254⟩,(R Z3206 u128 128),(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4847 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1659,(R Z5759 u106 106),Z1659,Z1659⟩,⟨Z2491,Z6894,Z2491,Z2491⟩,Z3620⟩,⟨⟨(R Z514 u15 15),(R (R Z5148 u86 86) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u117 Z1911 117),Z5868,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2745 117),Z7301,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3862⟩,⟨⟨(R u1 Z819 1),(R Z5310 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2071,(R Z6314 u95 95),Z2071,Z2071⟩,⟨(R u121 Z2942 121),(R (R Z7737 u46 46) u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4330 u91 91) u106 106)⟩,⟨⟨Z1182,Z5566,Z1182,Z1182⟩,⟨Z2322,(R Z6676 u46 46),Z2322,Z2322⟩,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R Z4662 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4672,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1216 96),(R Z5574 u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2345,Z6702,Z2345,Z2345⟩,Z3333⟩,⟨⟨Z250,(R Z4853 u78 78),Z250,Z250⟩,⟨(R u65 Z1700 65),(R Z5767 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),Z6934,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3651⟩,⟨⟨(R u4 Z548 4),(R (R Z5156 u86 86) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1931,Z5966,Z1931,Z1931⟩,⟨(R u117 Z2752 117),(R Z7323 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3875⟩,⟨⟨Z859,(R (R Z5428 u91 91) u124 124),Z859,Z859⟩,⟨(R u57 Z2086 57),Z6330,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z7754,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4723 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5675,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2406,(R Z6760 u46 46),Z2406,Z2406⟩,Z3417⟩,⟨⟨(R u4 Z335 4),(R Z4876 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1787,Z5794,Z1787,Z1787⟩,⟨Z2585,Z7053,Z2585,Z2585⟩,Z3719⟩,⟨⟨(R u79 Z639 79),(R Z5182 u86 86),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1974,Z6022,Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z7445,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5472 u91 91) u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2162 u46 46),Z6426,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3012 57),(R Z7827 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4392⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4765 u78 78) u86 86) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1470,Z5707,Z1470,Z1470⟩,⟨Z2439,Z6790,Z2439,Z2439⟩,Z3489⟩,⟨⟨(R u68 Z373 68),(R Z4903 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1828 4),Z5821,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R Z7114 u46 46),Z2666,Z2666⟩,Z3778⟩,⟨⟨(R Z677 u46 46),Z5234,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z2011,Z6138,Z2011,Z2011⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7479 u46 46),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,(R Z4122 u86 86)⟩,⟨⟨(R u117 Z1069 117),(R Z5497 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2236,(R Z6553 u46 46),Z2236,Z2236⟩,(R u57 (R u53 Z3122 53) 57),Z4546⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u90 Z1533 90),Z5737,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u64 Z2471 64),(R Z6850 u95 95),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3574⟩,⟨⟨(R u65 Z428 65),(R (R Z5112 u86 86) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u68 Z1864 68),Z5846,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),(R Z7193 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3830⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5285,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2056 u56 56),Z6254,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2928 57),(R (R Z7601 u46 46) u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4230⟩,⟨⟨Z1152,(R (R Z5548 u106 106) u124 124),Z1152,Z1152⟩,⟨(R (R Z2290 u76 76) u106 106),Z6630,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u64 Z3221 64),(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4684 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),Z5579,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2377,Z6724,Z2377,Z2377⟩,Z3352⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4859 u78 78) u106 106),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1726,(R Z5772 u106 106),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6942 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3677⟩,⟨⟨(R u4 Z561 4),(R Z5164 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1949 u46 46),Z5982,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2760 53),(R Z7364 u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3879⟩,⟨⟨(R Z885 u26 26),(R Z5452 u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2095 57),Z6337,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),(R Z7777 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4727 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5684 u124 124),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2413,(R Z6770 u95 95),Z2413,Z2413⟩,Z3427⟩,⟨⟨(R u4 Z345 4),(R Z4884 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1803,Z5800,Z1803,Z1803⟩,⟨Z2611,Z7062,Z2611,Z2611⟩,Z3727⟩,⟨⟨Z653,(R (R Z5190 u86 86) u124 124),Z653,Z653⟩,⟨Z1979,Z6054,Z1979,Z1979⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7454 u95 95),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z4016 u78 78)⟩,⟨⟨(R u4 Z976 4),(R (R Z5478 u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2198,Z6462,Z2198,Z2198⟩,⟨(R u121 Z3036 121),(R Z7843 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4770 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1495 u95 95),Z5717,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u79 Z2443 79),(R Z6814 u46 46),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3503⟩,⟨⟨Z384,(R (R Z5070 u86 86) u124 124),Z384,Z384⟩,⟨(R u4 Z1836 4),Z5827,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2691 u56 56),(R Z7138 u95 95),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3786⟩,⟨⟨(R u79 Z735 79),(R Z5258 u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z2022,Z6174,Z2022,Z2022⟩,⟨(R (R u120 Z2910 120) u128 128),(R Z7527 u46 46),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩,(R Z4166 u86 86)⟩,⟨⟨Z1087,(R (R Z5507 u91 91) u124 124),Z1087,Z1087⟩,⟨Z2240,(R Z6570 u95 95),Z2240,Z2240⟩,(R u121 (R u117 Z3148 117) 121),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4823 u78 78) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1568,Z5745,Z1568,Z1568⟩,⟨(R Z2476 u46 46),(R Z6854 u95 95),(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3589⟩,⟨⟨Z440,(R (R Z5135 u86 86) u124 124),Z440,Z440⟩,⟨(R u53 Z1879 53),(R Z5854 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R (R Z7261 u46 46) u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3839⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5295 u124 124),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z2060,(R Z6280 u46 46),Z2060,Z2060⟩,⟨(R u121 Z2932 121),(R Z7648 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4250⟩,⟨⟨Z1156,(R Z5556 u124 124),Z1156,Z1156⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6646,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R (R Z3260 u95 95) u128 128),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5586,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6738,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3359⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1750,(R Z5778 u106 106),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6992 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3692⟩,⟨⟨Z607,(R Z5171 u86 86),Z607,Z607⟩,⟨Z1963,Z5998,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7383,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3883⟩,⟨⟨Z917,(R Z5457 u91 91),Z917,Z917⟩,⟨(R u121 Z2126 121),Z6362,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7784 u95 95),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4731,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1355,Z5691,Z1355,Z1355⟩,⟨Z2429,Z6776,Z2429,Z2429⟩,Z3446⟩,⟨⟨(R u4 Z352 4),(R (R Z4891 u78 78) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1814,Z5806,Z1814,Z1814⟩,⟨Z2639,(R Z7073 u95 95),Z2639,Z2639⟩,Z3737⟩,⟨⟨Z658,(R Z5215 u91 91),Z658,Z658⟩,⟨Z1986,Z6078,Z1986,Z1986⟩,⟨(R u117 Z2843 117),Z7462,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4038 u78 78) u124 124)⟩,⟨⟨Z1023,(R (R Z5485 u91 91) u124 124),Z1023,Z1023⟩,⟨Z2215,(R Z6478 u46 46),Z2215,Z2215⟩,(R u64 Z3057 64),Z4420⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4776 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1499 u95 95),Z5723,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2448,(R Z6839 u95 95),Z2448,Z2448⟩,Z3531⟩,⟨⟨(R u1 Z395 1),(R (R Z5095 u86 86) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u68 Z1851 68),(R Z5835 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z7142 u95 95),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z3792⟩,⟨⟨(R u79 Z744 79),(R Z5270 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2027,Z6206,Z2027,Z2027⟩,⟨(R u57 Z2917 57),(R Z7574 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4184 u86 86)⟩,⟨⟨Z1100,Z5530,Z1100,Z1100⟩,⟨Z2245,(R (R Z6586 u46 46) u95 95),Z2245,Z2245⟩,(R u64 Z3173 64),(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4843 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1646 96),Z5752,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2485,Z6875,Z2485,Z2485⟩,Z3595⟩,⟨⟨Z462,(R (R Z5145 u86 86) u124 124),Z462,Z462⟩,⟨(R u117 Z1900 117),Z5862,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),(R Z7287 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3859⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5301,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2067,Z6302,Z2067,Z2067⟩,⟨(R u121 Z2937 121),(R Z7657 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4322 u91 91)⟩,⟨⟨(R Z1177 u95 95),(R Z5563 u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2319 u46 46),Z6666,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u64 Z3267 64),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4706,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5663 u106 106),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2401,(R Z6744 u46 46),Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u79 Z321 79),(R Z4869 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1763 u106 106),(R (R Z5787 u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,(R Z7006 u95 95),Z2560,Z2560⟩,Z3712⟩,⟨⟨(R Z621 u15 15),(R Z5176 u86 86),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1970,(R Z6013 u46 46),Z1970,Z1970⟩,⟨(R u117 Z2785 117),(R Z7419 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3887⟩,⟨⟨Z942,(R (R Z5464 u91 91) u106 106),Z942,Z942⟩,⟨Z2151,Z6394,Z2151,Z2151⟩,⟨(R u57 Z3002 57),Z7803,(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4380⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4757 u78 78) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1447,Z5700,Z1447,Z1447⟩,⟨(R u79 Z2434 79),Z6785,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3471⟩,⟨⟨(R u68 Z366 68),(R Z4896 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1818,(R Z5815 u124 124),Z1818,Z1818⟩,⟨Z2660,(R Z7078 u46 46),Z2660,Z2660⟩,Z3756⟩,⟨⟨Z666,Z5224,Z666,Z666⟩,⟨Z1995,Z6106,Z1995,Z1995⟩,⟨(R u117 Z2847 117),Z7471,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4045 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5491 u91 91) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2223,Z6542,Z2223,Z2223⟩,(R u64 Z3069 64),Z4512⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4782 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1510,Z5730,Z1510,Z1510⟩,⟨Z2461,(R Z6844 u46 46),Z2461,Z2461⟩,Z3540⟩,⟨⟨(R u65 Z421 65),(R (R Z5101 u86 86) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1859 68),Z5841,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z7163 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3805⟩,⟨⟨(R u79 Z753 79),Z5278,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2032,Z6222,Z2032,Z2032⟩,⟨(R u57 Z2922 57),(R Z7597 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4198⟩,⟨⟨Z1135,(R Z5539 u124 124),Z1135,Z1135⟩,⟨Z2258,(R Z6614 u46 46),Z2258,Z2258⟩,(R Z3207 u128 128),Z4596⟩⟩,⟨⟨⟨Z228,(R Z4848 u78 78),Z228,Z228⟩,⟨(R u1 Z1663 1),(R Z5760 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,(R Z6897 u46 46),Z2493,Z2493⟩,Z3642⟩,⟨⟨(R Z515 u15 15),(R (R Z5150 u86 86) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u117 Z1914 117),(R Z5872 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z7302,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R Z5311 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 Z2072 120),Z6318,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2943 121),(R Z7738 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4334 u91 91)⟩,⟨⟨Z1183,Z5567,Z1183,Z1183⟩,⟨Z2325,Z6678,Z2325,Z2325⟩,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z4664 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4674,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5575,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2346,Z6715,Z2346,Z2346⟩,Z3337⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4856 u78 78) u124 124),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1706,(R Z5768 u106 106),Z1706,Z1706⟩,⟨(R Z2504 u128 128),Z6938,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3671⟩,⟨⟨(R u4 Z551 4),(R Z5158 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1937,Z5970,Z1937,Z1937⟩,⟨Z2753,(R Z7339 u46 46),Z2753,Z2753⟩,Z3876⟩,⟨⟨Z864,(R Z5429 u91 91),Z864,Z864⟩,⟨(R u57 Z2089 57),(R Z6333 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),(R Z7759 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4724 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5677 u124 124),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2407,Z6764,Z2407,Z2407⟩,Z3422⟩,⟨⟨(R u4 Z339 4),(R (R Z4880 u78 78) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1789,Z5795,Z1789,Z1789⟩,⟨Z2602,Z7058,Z2602,Z2602⟩,Z3721⟩,⟨⟨(R u79 Z640 79),(R (R Z5184 u86 86) u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1975,Z6042,Z1975,Z1975⟩,⟨(R u53 Z2820 53),Z7447,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5473 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R Z7828 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4394⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4766 u78 78) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1471,(R (R Z5714 u106 106) u124 124),Z1471,Z1471⟩,⟨(R u79 Z2440 79),Z6791,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3491⟩,⟨⟨(R u68 Z377 68),(R (R Z5058 u86 86) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u4 Z1831 4),Z5822,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R Z7128 u95 95),Z2668,Z2668⟩,Z3780⟩,⟨⟨(R Z678 u46 46),(R Z5255 u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z2012,Z6150,Z2012,Z2012⟩,⟨(R (R u120 Z2907 120) u128 128),Z7480,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R Z1070 u86 86),(R Z5498 u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2237,(R Z6554 u46 46),Z2237,Z2237⟩,(R u57 (R u53 Z3123 53) 57),Z4548⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4811 u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5740 u124 124),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2472,(R Z6851 u95 95),Z2472,Z2472⟩,Z3575⟩,⟨⟨(R u65 Z430 65),(R Z5113 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1871,(R Z5850 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R Z7198 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3833⟩,⟨⟨Z758,(R Z5289 u124 124),Z758,Z758⟩,⟨Z2057,Z6262,Z2057,Z2057⟩,⟨(R u57 Z2929 57),(R Z7602 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4242 u124 124)⟩,⟨⟨Z1153,(R Z5549 u106 106),Z1153,Z1153⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6634,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3237,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1250 57),Z5580,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2388,(R Z6727 u46 46),Z2388,Z2388⟩,Z3353⟩,⟨⟨Z281,(R (R Z4861 u78 78) u106 106),Z281,Z281⟩,⟨Z1729,(R Z5773 u106 106),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6943,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3683⟩,⟨⟨(R u4 Z564 4),(R Z5165 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1950 u46 46),Z5989,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2761 53),(R Z7365 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3880⟩,⟨⟨(R Z888 u26 26),(R Z5453 u91 91),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u121 Z2121 121),Z6338,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2954 57),(R (R Z7778 u46 46) u95 95),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4358 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4728 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u90 Z1339 90),Z5685,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2415,Z6773,Z2415,Z2415⟩,Z3430⟩,⟨⟨(R u4 Z346 4),(R (R Z4886 u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1805,Z5801,Z1805,Z1805⟩,⟨Z2623,(R Z7064 u46 46),Z2623,Z2623⟩,Z3732⟩,⟨⟨Z654,(R (R Z5191 u86 86) u124 124),Z654,Z654⟩,⟨Z1981,Z6062,Z1981,Z1981⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7455 u95 95),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z4024 u78 78)⟩,⟨⟨(R u4 Z980 4),(R Z5479 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2207,Z6466,Z2207,Z2207⟩,(R u121 Z3037 121),Z4414⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4773 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1496 u95 95),Z5718,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2445 79),Z6816,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3505⟩,⟨⟨Z387,(R Z5071 u86 86),Z387,Z387⟩,⟨(R u4 Z1837 4),(R Z5829 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2693 120),(R Z7139 u95 95),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3787⟩,⟨⟨(R u79 Z736 79),(R Z5265 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z2024,Z6182,Z2024,Z2024⟩,⟨(R (R u120 Z2911 120) u128 128),Z7528,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩,(R (R Z4178 u86 86) u124 124)⟩,⟨⟨Z1088,(R Z5508 u91 91),Z1088,Z1088⟩,⟨Z2241,(R Z6578 u95 95),Z2241,Z2241⟩,(R u121 (R u117 Z3149 117) 121),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4824 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1571,Z5746,Z1571,Z1571⟩,⟨Z2481,Z6858,Z2481,Z2481⟩,Z3591⟩,⟨⟨Z447,(R Z5136 u86 86),Z447,Z447⟩,⟨(R u53 Z1881 53),Z5856,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2738 117),Z7273,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3840⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5296,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u120 Z2062 120),Z6286,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2933 121),Z7649,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4252⟩,⟨⟨Z1158,Z5557,Z1158,Z1158⟩,⟨Z2295,Z6654,Z2295,Z2295⟩,(R (R Z3261 u95 95) u128 128),(R Z4639 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4698 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5660 u124 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2398 u78 78),(R Z6739 u95 95),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3373⟩,⟨⟨(R u79 Z309 79),(R (R Z4866 u78 78) u106 106),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R Z1760 u106 106),(R Z5781 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6997 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3696⟩,⟨⟨Z609,(R Z5172 u86 86),Z609,Z609⟩,⟨Z1965,Z6002,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7388 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3884⟩,⟨⟨Z935,(R (R Z5461 u91 91) u124 124),Z935,Z935⟩,⟨(R u121 Z2128 121),Z6370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,(R (R Z7787 u46 46) u95 95),Z2999,Z2999⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4732,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1358,Z5692,Z1358,Z1358⟩,⟨(R u79 Z2431 79),Z6781,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3456⟩,⟨⟨(R u4 Z353 4),(R Z4892 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1815,Z5809,Z1815,Z1815⟩,⟨Z2645,Z7074,Z2645,Z2645⟩,Z3738⟩,⟨⟨Z660,(R (R Z5219 u91 91) u124 124),Z660,Z660⟩,⟨Z1987,Z6082,Z1987,Z1987⟩,⟨(R u117 Z2844 117),Z7463,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4040 u78 78) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R Z5486 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2219,Z6482,Z2219,Z2219⟩,(R u64 Z3058 64),Z4506⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4777 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1500,Z5724,Z1500,Z1500⟩,⟨Z2454,Z6840,Z2454,Z2454⟩,Z3536⟩,⟨⟨(R u1 Z398 1),(R (R Z5096 u86 86) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u68 Z1853 68),(R Z5836 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R Z7148 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3799⟩,⟨⟨(R u79 Z746 79),(R (R Z5274 u106 106) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2028,Z6210,Z2028,Z2028⟩,⟨(R u57 Z2918 57),Z7576,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4186 u86 86)⟩,⟨⟨Z1101,Z5531,Z1101,Z1101⟩,⟨Z2248,Z6602,Z2248,Z2248⟩,(R Z3183 u46 46),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4844 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5754 u106 106),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2487,(R Z6878 u46 46),Z2487,Z2487⟩,Z3596⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R Z5146 u86 86),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R u117 Z1903 117),(R Z5866 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z7297,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3860⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5302,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u120 Z2068 120),Z6309,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2938 121),Z7662,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4326 u91 91)⟩,⟨⟨(R Z1179 u95 95),Z5564,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2320 u46 46),(R Z6673 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u64 Z3270 64),Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z5669 u106 106) u124 124),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2402,Z6745,Z2402,Z2402⟩,Z3385⟩,⟨⟨(R u79 Z327 79),(R (R Z4873 u78 78) u124 124),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1764 u106 106),(R Z5788 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,Z7011,Z2576,Z2576⟩,Z3713⟩,⟨⟨(R Z625 u15 15),(R Z5177 u86 86),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1971,(R Z6014 u46 46),Z1971,Z1971⟩,⟨(R u117 Z2787 117),Z7428,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3890⟩,⟨⟨Z956,(R (R Z5466 u91 91) u106 106),Z956,Z956⟩,⟨(R Z2157 u46 46),Z6410,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3003 57),Z7809,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1450,Z5701,Z1450,Z1450⟩,⟨(R u79 Z2436 79),Z6787,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3472⟩,⟨⟨(R u68 Z367 68),(R Z4897 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1822 4),Z5816,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z7079,Z2661,Z2661⟩,Z3762⟩,⟨⟨Z669,Z5228,Z669,Z669⟩,⟨Z1998,Z6110,Z1998,Z1998⟩,⟨(R u117 Z2848 117),Z7474,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u117 Z1064 117),(R Z5492 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2224,Z6546,Z2224,Z2224⟩,(R Z3076 u28 28),(R Z4514 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4783 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1520,Z5731,Z1520,Z1520⟩,⟨(R u64 Z2462 64),Z6845,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3545⟩,⟨⟨(R u65 Z422 65),(R Z5104 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1860 68),Z5842,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z7164,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3806⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z5282 u124 124),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z2034,Z6226,Z2034,Z2034⟩,⟨(R u57 Z2924 57),(R Z7598 u95 95),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z4200⟩,⟨⟨Z1137,Z5540,Z1137,Z1137⟩,⟨Z2264,(R Z6615 u46 46),Z2264,Z2264⟩,(R Z3208 u128 128),Z4600⟩⟩,⟨⟨⟨Z244,(R (R Z4849 u78 78) u106 106),Z244,Z244⟩,⟨(R u65 Z1689 65),(R Z5761 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z6919,Z2495,Z2495⟩,Z3645⟩,⟨⟨Z517,(R (R Z5151 u86 86) u106 106),Z517,Z517⟩,⟨(R u117 Z1917 117),Z5954,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),(R Z7303 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3868⟩,⟨⟨(R u65 Z843 65),Z5312,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z2073 120),Z6321,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2944 121),Z7743,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4336 u91 91)⟩,⟨⟨Z1185,(R Z5569 u124 124),Z1185,Z1185⟩,⟨Z2326,Z6682,Z2326,Z2326⟩,Z3317,Z4666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22854 ok22854)
