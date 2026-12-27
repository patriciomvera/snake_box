import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s17891 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144008873956327468) (lf 90117) (lf 90117)) (node (lf 6936768500368374268044) (lf 9372026955618059157562) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 189121973256216) (lf 76971719786508) (lf 189121973256216) (lf 189121973256216)) (lf 3440955)) (node (node (lf 13624270987) (lf 1144031963700510806) (lf 13624270987) (lf 13624270987)) (node (lf 34638307581975) (lf 9372081028500401651824) (lf 34638307581975) (lf 34638307581975)) (lf 614443) (lf 3424627)) (node (node (lf 7896026205551422750854) (lf 1135007169977434158) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 891794096724164628) (lf 16980091053) (lf 16980091053)) (lf 2023651) (lf 138547525812270)) (node (node (lf 774711505958748292) (lf 9298239976024551850036) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698504331) (lf 1130506871569350692) (lf 14698504331) (lf 14698504331)) (lf 3260681) (lf 139650862735486))) (node (node (node (lf 1597579) (lf 1035926880945750068) (lf 1597579) (lf 1597579)) (node (lf 11215841098488869093392) (lf 131954281152612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2089167) (lf 675621313871790100) (lf 2089167) (lf 2089167)) (lf 3490125)) (node (node (lf 9961448974183116652550) (lf 1080958476085477420) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925158) (lf 666609717308719116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389533805) (lf 3539327)) (node (node (lf 50031738707987) (lf 1135019264605519918) (lf 50031738707987) (lf 50031738707987)) (node (lf 1144019871287689398) (lf 855766399216762902) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7986667575) (lf 1135006071204577332)) (node (node (lf 8486322021408760414342) (lf 8855355989767643299894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893198023) (lf 1130507971215212582) (lf 13893198023) (lf 13893198023)) (lf 3326229) (lf 1135020364855738446))) (node (node (node (lf 581639) (lf 918836589168787514) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 9371927886321861476428) (lf 1466419) (lf 1466419)) (node (lf 57731273252903) (lf 891797394520850458) (lf 57731273252903) (lf 57731273252903)) (lf 3490139)) (node (node (lf 11879456909) (lf 9297978762848117375020) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 882782499422896140) (lf 12416622745) (lf 12416622745)) (lf 8523751535) (lf 10604019717)) (node (node (lf 12684796045) (lf 8043600170231632674868) (lf 12684796045) (lf 12684796045)) (node (lf 13624729795) (lf 84669039837210) (lf 13624729795) (lf 13624729795)) (lf 1024123) (lf 1135007170716205110)) (node (node (lf 12416524455) (lf 9372080996614564446262) (lf 12416524455) (lf 12416524455)) (node (lf 1974477) (lf 1044931877553332272) (lf 1974477) (lf 1974477)) (lf 3260709) (lf 1144034161180262490))) (node (node (node (lf 1384593) (lf 139650862923902) (lf 1384593) (lf 1384593)) (node (lf 93091568025198314593337364) (lf 1135024762163855446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13282128667113555558440) (lf 8560181054193896308774) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211625)) (node (node (lf 1220629) (lf 9371909854331165917228) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 828740403405979662) (lf 33539064504365) (lf 33539064504365)) (lf 13577312605488510992432) (lf 102263641554990)) (node (node (lf 19327623184) (lf 1135012671294242868) (lf 19327623184) (lf 19327623184)) (node (lf 7047028807) (lf 107758783856672) (lf 7047028807) (lf 7047028807)) (lf 16980590780) (lf 112163072041036)) (node (node (lf 12550758539) (lf 8855364999165921312826) (lf 12550758539) (lf 12550758539)) (node (lf 1720468) (lf 1130512370872401982) (lf 1720468) (lf 1720468)) (lf 3211569) (lf 1144040758250029158)))) (node (node (node (node (lf 155659) (lf 113260301500462) (lf 155659) (lf 155659)) (node (lf 8707709974640019669132) (lf 1080976073640771660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104576584816600607743361050) (lf 675618011578810382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567)) (node (node (lf 1155085) (lf 1144034162723766362) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 137998776426518) (lf 101717107957911) (lf 101717107957911)) (lf 2056429) (lf 3449251)) (node (node (lf 3825410071) (lf 927843783054671918) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 82470016122902) (lf 69823216705591) (lf 69823216705591)) (lf 1859795) (lf 105565196288005)) (node (node (lf 1368103) (lf 7527109351664846848054) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 891802892817186852) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3195149) (lf 112159112331340))) (node (node (node (lf 7158066364012550996100) (lf 837769596852715574) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030833321) (lf 1144040762075234406) (lf 132503030833321) (lf 132503030833321)) (node (lf 1144034166482518174) (lf 792716001010778134) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3490127)) (node (node (lf 927820697673220230) (lf 7896017206044386557996) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9076653868811560468630) (lf 76972457984012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693645) (lf 138547525812229)) (node (node (lf 1270064576834265098) (lf 1080981565829988398) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 106115691421873) (lf 82470016581654) (lf 106115691421873) (lf 106115691421873)) (lf 2023607) (lf 105565331185718)) (node (node (lf 2751782949) (lf 963870382527004726) (lf 2751782949) (lf 2751782949)) (node (lf 16040714439) (lf 1044926379995193382) (lf 16040714439) (lf 16040714439)) (lf 3326231) (lf 981902375571374166))) (node (node (node (lf 1630343) (lf 1035930179480633402) (lf 1630343) (lf 1630343)) (node (lf 12282405043) (lf 9371981929517390020684) (lf 12282405043) (lf 12282405043)) (node (lf 135805726957799) (lf 91265370996768) (lf 135805726957799) (lf 135805726957799)) (lf 3514795)) (node (node (lf 1543675923) (lf 837764095402262572) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 124803965714444) (lf 1531963) (lf 1531963)) (lf 7449927759) (lf 138549069316101)) (node (node (lf 12617728140) (lf 864793395116589108) (lf 12617728140) (lf 12617728140)) (node (lf 13758931139) (lf 124805575901216) (lf 13758931139) (lf 13758931139)) (lf 2072827) (lf 105565599621178)) (node (node (lf 15637749925) (lf 105565599334458) (lf 15637749925) (lf 15637749925)) (node (lf 1974417) (lf 101161714253880) (lf 1974417) (lf 1974417)) (lf 3211559) (lf 131948912345093))) (node (node (node (lf 1646761) (lf 1080976071359070284) (lf 1646761) (lf 1646761)) (node (lf 103915996995749) (lf 1135026961187111002) (lf 103915996995749) (lf 103915996995749)) (node (lf 15638257833) (lf 891809489148756016) (lf 15638257833) (lf 15638257833)) (lf 3342697)) (node (node (lf 1220755) (lf 1080958476085919788) (lf 1220755) (lf 1220755)) (node (lf 106115557187765) (lf 882783598934523918) (lf 106115557187765) (lf 106115557187765)) (lf 16175145137) (lf 113254932529157)) (node (node (lf 11208532131) (lf 9298077846437966217268) (lf 11208532131) (lf 11208532131)) (node (lf 1646791) (lf 15234433056) (lf 1646791) (lf 1646791)) (lf 1148555360443678910) (lf 117660630179926)) (node (node (lf 90673421238059478307651620) (lf 9298122885732774887482) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 107758784020548) (lf 48934106488855) (lf 48934106488855)) (lf 3424565) (lf 1144052852273938437)))) (node (node (node (node (lf 1204357) (lf 131951999451182) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 1135020368680943694) (lf 26941189316623) (lf 26941189316623)) (node (lf 191323345494092) (lf 891790796242812942) (lf 191323345494092) (lf 191323345494092)) (lf 3342661)) (node (node (lf 9887797121270128132100) (lf 1135033560538775654) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 138000521257008) (lf 135802102669479) (lf 135802102669479)) (lf 1958091) (lf 3416479)) (node (node (lf 5972893717) (lf 1080966172666970158) (lf 5972893717) (lf 5972893717)) (node (lf 106115691405471) (lf 747680008159674390) (lf 106115691405471) (lf 106115691405471)) (lf 8389566565) (lf 981883680853491717)) (node (node (lf 88859811084653856798556166) (lf 9297996782744185028662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906480325) (lf 1044925280483565604) (lf 15906480325) (lf 15906480325)) (lf 3162383) (lf 1144026464598868044))) (node (node (node (lf 565253) (lf 963870386419318838) (lf 565253) (lf 565253)) (node (lf 132504104607913) (lf 7896134317226884448332) (lf 132504104607913) (lf 132504104607913)) (node (lf 811043) (lf 738672808166719510) (lf 811043) (lf 811043)) (lf 3211609)) (node (node (lf 2214731791) (lf 6863008545114027376684) (lf 2214731791) (lf 2214731791)) (node (lf 106115288719541) (lf 747674510601535500) (lf 106115288719541) (lf 106115288719541)) (lf 7315497005) (lf 12886196229)) (node (node (lf 12550627467) (lf 1135026961187029038) (lf 12550627467) (lf 12550627467)) (node (lf 106115624304824) (lf 124804904779802) (lf 106115624304824) (lf 106115624304824)) (lf 16577781943) (lf 981884780365135877)) (node (node (lf 3288670245) (lf 8855419040162426601526) (lf 3288670245) (lf 3288670245)) (node (lf 16040714383) (lf 855780692867924016) (lf 16040714383) (lf 16040714383)) (lf 3211553) (lf 1135024762902249558))) (node (node (node (lf 598041) (lf 112163072229452) (lf 598041) (lf 598041)) (node (lf 12282388643) (lf 8855401038958056620110) (lf 12282388643) (lf 12282388643)) (node (lf 131407143297191) (lf 855787287454646304) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)) (node (node (lf 10403094675) (lf 1080969475228827692) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 1130485979371716622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7449731119) (lf 810742499986800684)) (node (node (lf 12819095707) (lf 8855274923874838855732) (lf 12819095707) (lf 12819095707)) (node (lf 56630687948871) (lf 124806381305888) (lf 56630687948871) (lf 56630687948871)) (lf 2072701) (lf 102263507681338)) (node (node (lf 1400875) (lf 1144019870951653434) (lf 1400875) (lf 1400875)) (node (lf 1761491) (lf 882808887701962812) (lf 1761491) (lf 1761491)) (lf 3326247) (lf 139646433263621))) (node (node (node (lf 1812045835) (lf 981897979068366926) (lf 1812045835) (lf 1812045835)) (node (lf 101716973625493) (lf 9372081016405773746266) (lf 101716973625493) (lf 101716973625493)) (node (lf 893027) (lf 855787289199493180) (lf 893027) (lf 893027)) (lf 3457387)) (node (node (lf 10256632912558071889926) (lf 9372080991117006307372) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685107373) (lf 81370504495124) (lf 12685107373) (lf 12685107373)) (lf 974947) (lf 119855827861550)) (node (node (lf 12013854883) (lf 9371909858729212428340) (lf 12013854883) (lf 12013854883)) (node (lf 1908937) (lf 127558583386144) (lf 1908937) (lf 1908937)) (lf 3227907) (lf 12886007908)) (node (node (lf 103915460059301) (lf 9371927876426256826426) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430036119) (lf 127550328954968) (lf 14430036119) (lf 14430036119)) (lf 3473719) (lf 819749700785061932)))) (node (node (node (node (lf 1335431) (lf 837768497341087796) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 1144031965982212182) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794207) (lf 855762000700489742) (lf 1794207) (lf 1794207)) (lf 3342663)) (node (node (lf 13758505101) (lf 1144052854421438588) (lf 13758505101) (lf 13758505101)) (node (lf 105015642742935) (lf 16845135960) (lf 105015642742935) (lf 105015642742935)) (lf 2056363) (lf 3408255)) (node (node (lf 10268893333) (lf 138551351017518) (lf 10268893333) (lf 10268893333)) (node (lf 105015911309471) (lf 1130500273559961622) (lf 105015911309471) (lf 105015911309471)) (lf 8523800663) (lf 98965107015732)) (node (node (lf 100616656707747) (lf 1135012671428460598) (lf 100616656707747) (lf 100616656707747)) (node (lf 1695823) (lf 828753597545512998) (lf 1695823) (lf 1695823)) (lf 3178773) (lf 113256409186309))) (node (node (node (lf 1613957) (lf 1080963976731164726) (lf 1613957) (lf 1613957)) (node (lf 1080961228892078224) (lf 8855401037858544992332) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 107598678076773038304280644) (lf 891795195497594902) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359067)) (node (node (lf 3288604689) (lf 7896026213243641315372) (lf 3288604689) (lf 3288604689)) (node (lf 12416639145) (lf 828739303894351884) (lf 12416639145) (lf 12416639145)) (lf 16980484269) (lf 113260301500421)) (node (node (lf 8043618172539877081226) (lf 1135033558256893998) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 828747000475746330) (lf 4765294659) (lf 4765294659)) (lf 16510681272) (lf 1035927978913873974)) (node (node (lf 7046832169) (lf 1135007169977810998) (lf 7046832169) (lf 7046832169)) (node (lf 1695945) (lf 1022425978875985968) (lf 1695945) (lf 1695945)) (lf 3326241) (lf 1035947770123173978))) (node (node (node (lf 1253511) (lf 12886196324) (lf 1253511) (lf 1253511)) (node (lf 6863008549520194945170) (lf 9372026966613175435342) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1908841) (lf 891802892078989348) (lf 1908841) (lf 1908841)) (lf 3408231)) (node (node (lf 12013723795) (lf 9298077842039919706156) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 738668410858405902) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040911055) (lf 1035922479140667397)) (node (node (lf 855771350710796430) (lf 963875885453852724) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486430125394151096454) (lf 124807186710560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389369917) (lf 1135009369000722437)) (node (node (lf 11611234467) (lf 8855355991966666555450) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 138001326473276) (lf 14698569923) (lf 14698569923)) (lf 3522861) (lf 1080990363466727526))) (node (node (node (lf 11476770955) (lf 1144027565653999694) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 1144046255204073572) (lf 1499191) (lf 1499191)) (lf 1007727) (lf 3457393)) (node (node (lf 6715326495144419672198) (lf 1135006070465789998) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 792714904921833492) (lf 12953559213) (lf 12953559213)) (lf 811059) (lf 126452897726510)) (node (node (lf 88255274378863047984037892) (lf 1035926877187637300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 1022413883442593828) (lf 6107553867) (lf 6107553867)) (lf 3383707) (lf 138551351017477)) (node (node (lf 103915728511117) (lf 8855473085556978401338) (lf 103915728511117) (lf 103915728511117)) (node (lf 1549287205854838808) (lf 675616915825278988) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3277113) (lf 94568604008492))))) (node (node (node (node (node (lf 155653) (lf 100066161770542) (lf 155653) (lf 155653)) (node (lf 8707709976289488486564) (lf 9372080998813587701818) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794139) (lf 891789697939456012) (lf 1794139) (lf 1794139)) (lf 3473723)) (node (node (lf 11476885643) (lf 1035947771666677850) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855654) (lf 137998105337868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 109412288176133264657432618) (lf 3473779)) (node (node (lf 1253401) (lf 1144014369366392878) (lf 1253401) (lf 1253401)) (node (lf 9298023808194401697964) (lf 81370504953876) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 2023635) (lf 139646432821253)) (node (node (lf 810740302977712260) (lf 9372026952319524274228) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 855774095798157348) (lf 1679437) (lf 1679437)) (lf 3293449) (lf 927853682484691020))) (node (node (node (lf 1335443) (lf 1080962877219536948) (lf 1335443) (lf 1335443)) (node (lf 91882494582086001678942224) (lf 138551351017572) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1695903) (lf 81369766297620) (lf 1695903) (lf 1695903)) (lf 3408207)) (node (node (lf 9961593089371192508422) (lf 1135001672419229740) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9076653869361651925142) (lf 675616916563476492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7584194637) (lf 9060073477)) (node (node (lf 50031738707979) (lf 1035941170838618158) (lf 50031738707979) (lf 50031738707979)) (node (lf 1144019871287656606) (lf 882787996981035030) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 2089207) (lf 1144013270459334708)) (node (node (lf 1035927981128999046) (lf 9298077847537477845046) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1695947) (lf 882796793074057254) (lf 1695947) (lf 1695947)) (lf 3162391) (lf 1144027563506122757))) (node (node (node (lf 1171591) (lf 927843788423544890) (lf 1171591) (lf 1171591)) (node (lf 3691421747) (lf 1135019264605716556) (lf 3691421747) (lf 3691421747)) (node (lf 108203214782563847118798918) (lf 891802890870751264) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539291)) (node (node (lf 1187981) (lf 9371765739143089799212) (lf 1187981) (lf 1187981)) (node (lf 12953526441) (lf 891789698677653516) (lf 12953526441) (lf 12953526441)) (lf 7584211023) (lf 126454441230341)) (node (node (lf 103364428988556) (lf 8855256909476329340980) (lf 103364428988556) (lf 103364428988556)) (node (lf 14161600707) (lf 84669039869978) (lf 14161600707) (lf 14161600707)) (lf 1040507) (lf 1144014369366392837)) (node (node (lf 15637749927) (lf 918839889582719034) (lf 15637749927) (lf 15637749927)) (node (lf 1679505) (lf 846777891659677752) (lf 1679505) (lf 1679505)) (lf 3309861) (lf 126450683117573))) (node (node (node (lf 1646737) (lf 927853684028194892) (lf 1646737) (lf 1646737)) (node (lf 93091568007182266614972436) (lf 9298239994716249522262) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 13282160193960348811304) (lf 1044926379995103270) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3228009)) (node (node (lf 1243006692703223812) (lf 8855419034664868462636) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 68723570860085) (lf 846754801915494414) (lf 68723570860085) (lf 68723570860085)) (lf 16175194345) (lf 12886007854)) (node (node (lf 158331889188880) (lf 1144019870549000244) (lf 158331889188880) (lf 158331889188880)) (node (lf 5973286981) (lf 108858295500832) (lf 5973286981) (lf 5973286981)) (lf 2089087) (lf 113262583201797)) (node (node (lf 1417261) (lf 9298086856935755857978) (lf 1417261) (lf 1417261)) (node (lf 14094467220) (lf 104460249137214) (lf 14094467220) (lf 14094467220)) (lf 3244337) (lf 1135039055815114757)))) (node (node (node (node (lf 286739) (lf 117658348077102) (lf 286739) (lf 286739)) (node (lf 8707709976289488437388) (lf 1135019269169315916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12765696388194831515674) (lf 675618015336906766) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178821)) (node (node (lf 9887652990688889487364) (lf 138549069316196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091751) (lf 16845135904) (lf 105015777091751) (lf 105015777091751)) (lf 1941707) (lf 3187075)) (node (node (lf 5972893719) (lf 963872580610506798) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 124804636344342) (lf 69823216705583) (lf 69823216705583)) (lf 1859763) (lf 105565196967988)) (node (node (lf 56628540153895) (lf 8043618185729653817398) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939107644646129676) (lf 1022425978070679588) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3244301) (lf 1035940071326973957))) (node (node (node (lf 106501) (lf 105565331374134) (lf 106501) (lf 106501)) (node (lf 106114751766673) (lf 1135039060378615920) (lf 106114751766673) (lf 106114751766673)) (node (lf 827491) (lf 828744798566613014) (lf 827491) (lf 827491)) (lf 3424599)) (node (node (lf 927828394321764486) (lf 810742497637990444) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515577) (lf 124803965255692) (lf 1515577) (lf 1515577)) (lf 7315693613) (lf 10604306478)) (node (node (lf 10671579275) (lf 1135024762163740718) (lf 10671579275) (lf 10671579275)) (node (lf 106115691389105) (lf 124804636803094) (lf 106115691389105) (lf 106115691389105)) (lf 17114783975) (lf 918834384642424837)) (node (node (lf 3288670247) (lf 8855401025763917086774) (lf 3288670247) (lf 3288670247)) (node (lf 13893165199) (lf 828759095103651888) (lf 13893165199) (lf 13893165199)) (lf 3195163) (lf 117654455762949))) (node (node (node (lf 204817) (lf 1080966175754420282) (lf 204817) (lf 204817)) (node (lf 12550840499) (lf 9298239989218691383372) (lf 12550840499) (lf 12550840499)) (node (lf 131407277777095) (lf 891809487940616224) (lf 131407277777095) (lf 131407277777095)) (lf 3375461)) (node (node (lf 1812111379) (lf 8855274919476792344620) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665770) (lf 1044912086344032268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7449927727) (lf 138549069406332)) (node (node (lf 12617678988) (lf 7896044232040197341236) (lf 12617678988) (lf 12617678988)) (node (lf 13758963909) (lf 91266109194272) (lf 13758963909) (lf 13758963909)) (lf 2089211) (lf 918836587625283642)) (node (node (lf 12416589993) (lf 1035933479894564922) (lf 12416589993) (lf 12416589993)) (node (lf 1080977173958426768) (lf 1044936275599843384) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3227943) (lf 138546787418117))) (node (node (node (lf 7379454317793767374980) (lf 1135019266887614540) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 99517816152213) (lf 1144034160576069722) (lf 99517816152213) (lf 99517816152213)) (node (lf 16175145161) (lf 8560181059691454447664) (lf 16175145161) (lf 16175145161)) (lf 3359083)) (node (node (lf 1253525) (lf 1135001672419672108) (lf 1253525) (lf 1253525)) (node (lf 106115557187757) (lf 78071970070542) (lf 106115557187757) (lf 106115557187757)) (lf 1085498367919587504) (lf 113258757996590)) (node (node (lf 11476967587) (lf 9371864822732938641460) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 6644531232) (lf 15638012103) (lf 15638012103)) (lf 8523849841) (lf 119859653066757)) (node (node (lf 90673421238057828838834188) (lf 8486484160886587736122) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12618104419007622332438) (lf 1044942872669610052) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3473717) (lf 1144052852877934716)))) (node (node (node (node (lf 1335429) (lf 138549069316142) (lf 1335429) (lf 1335429)) (node (lf 34637904994319) (lf 1144027567935701070) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794263) (lf 747675609643401230) (lf 1794263) (lf 1794263)) (lf 3162439)) (node (node (lf 9887797121270329483268) (lf 1144040759793533030) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135802102669463) (lf 138001326563388) (lf 135802102669463) (lf 135802102669463)) (lf 1958059) (lf 3473789)) (node (node (lf 3825475609) (lf 1135009369000722478) (lf 3825475609) (lf 3825475609)) (node (lf 140200686117051) (lf 1130494776001740822) (lf 140200686117051) (lf 140200686117051)) (lf 8389566517) (lf 981883683873701940)) (node (node (lf 88859811120682653817520134) (lf 9371783759039157452854) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931085) (lf 792724800526483494) (lf 13758931085) (lf 13758931085)) (lf 3211535) (lf 963883575726948357))) (node (node (node (lf 1155205) (lf 981884784928833590) (lf 1155205) (lf 1155205)) (node (lf 132504104607889) (lf 9298086866831360507980) (lf 132504104607889) (lf 132504104607889)) (node (lf 1892579) (lf 7305658333195195957270) (lf 1892579) (lf 1892579)) (lf 3227993)) (node (node (lf 3288473615) (lf 864791195556429868) (lf 3288473615) (lf 3288473615)) (node (lf 12416639157) (lf 1022408384273760268) (lf 12416639157) (lf 12416639157)) (lf 16980517101) (lf 12886196359)) (node (node (lf 14698373275) (lf 1144034160575987758) (lf 14698373275) (lf 14698373275)) (node (lf 106115624304816) (lf 738675007928172570) (lf 106115624304816) (lf 106115624304816)) (lf 16577650871) (lf 100062269456389)) (node (node (lf 3825541157) (lf 9298140897932261146678) (lf 3825541157) (lf 3825541157)) (node (lf 113813078204559) (lf 1130507971886301232) (lf 113813078204559) (lf 113813078204559)) (lf 3244321) (lf 1144031962157006934))) (node (node (node (lf 598057) (lf 113262583857230) (lf 598057) (lf 598057)) (node (lf 12282388627) (lf 9298140911126400680014) (lf 12282388627) (lf 12282388627)) (node (lf 9076870068535266394310) (lf 108857557303328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506533)) (node (node (lf 12013707411) (lf 1135012670757371948) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 693632414584619022) (lf 102816351084699) (lf 102816351084699)) (lf 16175194343) (lf 837764097751072812)) (node (node (lf 105014031999119) (lf 9371783757939645825076) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217785703672605851654) (lf 101161713991712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389566557) (lf 102263641899066)) (node (node (lf 3154485291) (lf 7600977394952135344186) (lf 3154485291) (lf 3154485291)) (node (lf 1794259) (lf 891816086956720188) (lf 1794259) (lf 1794259)) (lf 3375405) (lf 139646903238756))) (node (node (node (lf 1812062219) (lf 1035941174596911182) (lf 1812062219) (lf 1812062219)) (node (lf 103915996881045) (lf 1135033558256894052) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007725) (lf 8560145037491505184828) (lf 1007725) (lf 1007725)) (lf 3285391)) (node (node (lf 10256777027746147745798) (lf 837768490630152238) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091067) (lf 738671709393289236) (lf 16980091067) (lf 16980091067)) (lf 974931) (lf 6711263237)) (node (node (lf 8338730055520019054755) (lf 8855419039062914973748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 747687704741068836) (lf 1663051) (lf 1663051)) (lf 3260675) (lf 126456723202150)) (node (node (lf 103915460059277) (lf 1080966172667314234) (lf 103915460059277) (lf 103915460059277)) (node (lf 135804116066455) (lf 639588115048153100) (lf 135804116066455) (lf 135804116066455)) (lf 3178809) (lf 837764099294576684)))) (node (node (node (node (lf 1597575) (lf 105565197156404) (lf 1597575) (lf 1597575)) (node (lf 91277957943849737030778894) (lf 1080983770222166106) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761487) (lf 8560181040999756775438) (lf 1761487) (lf 1761487)) (lf 3375437)) (node (node (lf 13758734477) (lf 819749693805674540) (lf 13758734477) (lf 13758734477)) (node (lf 135802505322647) (lf 138004279394403) (lf 135802505322647) (lf 135802505322647)) (lf 1663147) (lf 3441023)) (node (node (lf 12416393367) (lf 139650862661678) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866551) (lf 828744801452490774) (lf 140200551866551) (lf 140200551866551)) (lf 8523800631) (lf 1035926877187244037)) (node (node (lf 127005875298467) (lf 1144019870683217974) (lf 127005875298467) (lf 127005875298467)) (node (lf 1504262753983479878) (lf 846767996055027750) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 3195157) (lf 1035941170838618117))) (node (node (node (lf 122887) (lf 1135007172259708982) (lf 122887) (lf 122887)) (node (lf 1080969475564863632) (lf 9298122895628379537484) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 107598678076773038304280612) (lf 8560181045397803286550) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391835)) (node (node (lf 9731956877) (lf 8043600165833586163756) (lf 9731956877) (lf 9731956877)) (node (lf 12416639129) (lf 846753702403866636) (lf 12416639129) (lf 12416639129)) (lf 15906480301) (lf 113260301967438)) (node (node (lf 10403094669) (lf 1135039055815114798) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 846761398985261082) (lf 13356277955) (lf 13356277955)) (lf 2015416) (lf 1080963973643681797)) (node (node (lf 7046897705) (lf 1144014369366769718) (lf 7046897705) (lf 7046897705)) (node (lf 1974479) (lf 96763667742768) (lf 1974479) (lf 1974479)) (lf 3178789) (lf 1080983764853276677))) (node (node (node (lf 1384583) (lf 126456723390566) (lf 1384583) (lf 1384583)) (node (lf 1482805) (lf 9372081009808703979598) (lf 1482805) (lf 1482805)) (node (lf 62129454243941) (lf 792724800056721446) (lf 62129454243941) (lf 62129454243941)) (lf 3424615)) (node (node (lf 14161207443) (lf 9371864818334892130348) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 747675610113163278) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1144046262788341966) (lf 1135001672419213317)) (node (node (lf 158331889188880) (lf 981890283963367476) (lf 158331889188880) (lf 158331889188880)) (node (lf 8486466154191170060422) (lf 104460248924192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 114852565098911132447113276) (lf 1135009369739460666)) (node (node (lf 12550774955) (lf 9298077849736501100602) (lf 12550774955) (lf 12550774955)) (node (lf 14698569875) (lf 1044938474623098940) (lf 14698569875) (lf 14698569875)) (lf 3408175) (lf 1135033558256893957))) (node (node (node (lf 13624254603) (lf 1035945572643422294) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930791) (lf 1144052852273938532) (lf 34638441930791) (lf 34638441930791)) (lf 909387) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 1144013269854748718) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980123837) (lf 828743701940862996) (lf 16980123837) (lf 16980123837)) (lf 679987) (lf 131948911902725)) (node (node (lf 88255274414891845003001860) (lf 1135006070466183220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 828752498033885220) (lf 13893214411) (lf 13893214411)) (lf 3178761) (lf 138551351107708)) (node (node (lf 130304812916909) (lf 9298194943326812946490) (lf 130304812916909) (lf 130304812916909)) (node (lf 189121973370904) (lf 6493947545257412608012) (lf 189121973370904) (lf 189121973370904)) (lf 3309881) (lf 1035922482899238956))))) (node (node (node (node (node (lf 286725) (lf 102265185058862) (lf 286725) (lf 286725)) (node (lf 8707655931444491223180) (lf 927853686309896268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12765696388745191374922) (lf 8560181039900245147660) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3522875)) (node (node (lf 13624369291) (lf 1080983767940464730) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 137998239555598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1958125) (lf 3506547)) (node (node (lf 1677910037) (lf 105565598990382) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 1044916484390543380) (lf 1564735) (lf 1564735)) (lf 2023603) (lf 139647037456430)) (node (node (lf 810742502000967812) (lf 9372080995515052818484) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124504285601153092) (lf 1130507971080994852) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3326217) (lf 963882479503720524))) (node (node (node (lf 1597587) (lf 1135006072748081204) (lf 1597587) (lf 1597587)) (node (lf 11216124826914660876304) (lf 139650862661732) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2089119) (lf 738672804677025814) (lf 2089119) (lf 2089119)) (lf 3440975)) (node (node (lf 711647915559436422) (lf 1144008871808188460) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076626847213796245654) (lf 1022399588180606988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7584194605) (lf 98965106622469)) (node (node (lf 1270064574753816586) (lf 1080977167783411758) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1144019321196298398) (lf 891795196235792406) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 2023655) (lf 837769595309211702)) (node (node (lf 1035927981061849222) (lf 9371864823832450269238) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197967) (lf 891803992328814630) (lf 13893197967) (lf 13893197967)) (lf 3211543) (lf 1144027564110495822))) (node (node (node (lf 1237127) (lf 963872585442574394) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 1144026463994675276) (lf 3959857203) (lf 3959857203)) (node (lf 108203214782563847118798886) (lf 90165859352608) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342685)) (node (node (lf 1450129) (lf 864793394579718188) (lf 1450129) (lf 1450129)) (node (lf 12953526425) (lf 1022425976460066828) (lf 12953526425) (lf 12953526425)) (lf 7584210991) (lf 126454441500774)) (node (node (lf 10335977612) (lf 9297978767246163886132) (lf 10335977612) (lf 10335977612)) (node (lf 1613893) (lf 1044919782925426714) (lf 1613893) (lf 1613893)) (lf 1007707) (lf 1144014369970962486)) (node (node (lf 11879653541) (lf 927847088837476410) (lf 11879653541) (lf 11879653541)) (node (lf 16174915729) (lf 882806688678707256) (lf 16174915729) (lf 16174915729)) (lf 3326245) (lf 126452763508836))) (node (node (node (lf 1384601) (lf 963882481047224396) (lf 1384601) (lf 1384601)) (node (lf 93091568025196665124454420) (lf 9372026971011221946454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16175145191) (lf 846773493143404592) (lf 16175145191) (lf 16175145191)) (lf 3260777)) (node (node (lf 10182836929063844724740) (lf 9298140892434703007788) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 1130506870092955662) (lf 68723570860077) (lf 68723570860077)) (lf 132507192074417) (lf 112155286683653)) (node (node (lf 158331889188880) (lf 7896125296833490157620) (lf 158331889188880) (lf 158331889188880)) (node (lf 7047159881) (lf 124807857881120) (lf 7047159881) (lf 7047159881)) (lf 14093884496544902529086) (lf 113262583668814)) (node (node (lf 33538393350181) (lf 8486466146488078221370) (lf 33538393350181) (lf 33538393350181)) (node (lf 1605780) (lf 138001460691006) (lf 1605780) (lf 1605780)) (lf 3309873) (lf 1135039056553410672)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857371365422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 1144026468424073292) (lf 26941189349391) (lf 26941189349391)) (node (lf 1126020317460381850) (lf 693632410088325134) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195205)) (node (node (lf 9887797105876965343236) (lf 139648580960356) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091735) (lf 137999715950628) (lf 105015777091735) (lf 105015777091735)) (lf 1941675) (lf 3219847)) (node (node (lf 2214797333) (lf 981886979388424238) (lf 2214797333) (lf 2214797333)) (node (lf 69823216672815) (lf 738672808904917014) (lf 69823216672815) (lf 69823216672815)) (lf 1728691) (lf 918833289090400308)) (node (node (lf 56628540203047) (lf 8486340043499488362550) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980293) (lf 90166597976100) (lf 13758980293) (lf 13758980293)) (lf 3293453) (lf 1135019265344110668))) (node (node (node (lf 172037) (lf 918834390145531958) (lf 172037) (lf 172037)) (node (lf 132504104607917) (lf 1144046259633373296) (lf 132504104607917) (lf 132504104607917)) (node (lf 843875) (lf 82469277925398) (lf 843875) (lf 843875)) (lf 3490135)) (node (node (lf 1187857) (lf 8855247897879028072492) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 738667311346778124) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8389501005) (lf 100066162434102)) (node (node (lf 12550660251) (lf 1144031961552699438) (lf 12550660251) (lf 12550660251)) (node (lf 106115557171377) (lf 1044917583902171158) (lf 106115557171377) (lf 106115557171377)) (lf 17114783959) (lf 927841584031383557)) (node (node (lf 3825541159) (lf 9298122883533751631926) (lf 3825541159) (lf 3825541159)) (node (lf 1958095) (lf 846773493613166640) (lf 1958095) (lf 1958095)) (lf 3277083) (lf 1035945571099918422))) (node (node (node (lf 598033) (lf 1135009371282964538) (lf 598033) (lf 598033)) (node (lf 12148170915) (lf 9372026965513663807564) (lf 12148170915) (lf 12148170915)) (node (lf 135805324288167) (lf 96762929217568) (lf 135805324288167) (lf 135805324288167)) (lf 3391845)) (node (node (lf 1812127763) (lf 9371783753541599313964) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550600218) (lf 666610816820346894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8523735119) (lf 139648581017726)) (node (node (lf 87421577519247) (lf 8043618184630142189620) (lf 87421577519247) (lf 87421577519247)) (node (lf 918844288368394372) (lf 124805710135328) (lf 918844288368394372) (lf 918844288368394372)) (lf 2056411) (lf 927843786880041018)) (node (node (lf 15637815465) (lf 1080969476168351802) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 855787289937690684) (lf 1728595) (lf 1728595)) (lf 3260711) (lf 138547391594596))) (node (node (node (lf 1138699) (lf 1144026466142371916) (lf 1138699) (lf 1138699)) (node (lf 103916265447589) (lf 9298239996915272777818) (lf 103916265447589) (lf 103916265447589)) (node (lf 16175145129) (lf 1044931877553242160) (lf 16175145129) (lf 16175145129)) (lf 3391851)) (node (node (lf 1482901) (lf 1144008871808630828) (lf 1482901) (lf 1482901)) (node (lf 12953559227) (lf 675621314609987604) (lf 12953559227) (lf 12953559227)) (lf 958563) (lf 117656804573230)) (node (node (lf 12013838499) (lf 8855364995867386429492) (lf 12013838499) (lf 12013838499)) (node (lf 1646789) (lf 15234465824) (lf 1646789) (lf 1646789)) (lf 3162371) (lf 12885721093)) (node (node (lf 97318390292645) (lf 8855419042361449857082) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134423) (lf 108858295648326) (lf 14430134423) (lf 14430134423)) (lf 3522869) (lf 94568603566124)))) (node (node (node (node (lf 1138823) (lf 139648580960302) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 1080981571198910550) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794255) (lf 792711605917188110) (lf 1794255) (lf 1794255)) (lf 3211591)) (node (node (lf 112711552835723) (lf 1135039058096914544) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015642841239) (lf 138001460781118) (lf 105015642841239) (lf 105015642841239)) (lf 1859787) (lf 3359103)) (node (node (lf 5972959257) (lf 1144016568389681198) (lf 5972959257) (lf 5972959257)) (node (lf 106115691372703) (lf 792716004433461270) (lf 106115691372703) (lf 106115691372703)) (lf 7852564533) (lf 98962757812229)) (node (node (lf 88859811120685952419553286) (lf 105565330898998) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906480269) (lf 1022413883576811558) (lf 15906480269) (lf 15906480269)) (lf 3244303) (lf 963883579015348302))) (node (node (node (lf 1220741) (lf 100066162147382) (lf 1220741) (lf 1220741)) (node (lf 864788446778294416) (lf 9371873843126332932172) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1859779) (lf 747680007421476886) (lf 1859779) (lf 1859779)) (lf 3277145)) (node (node (lf 2214731789) (lf 7527091331768779194412) (lf 2214731789) (lf 2214731789)) (node (lf 106115288719513) (lf 792710506875322380) (lf 106115288719513) (lf 106115288719513)) (lf 16175177901) (lf 112160789856261)) (node (node (lf 102815008776339) (lf 138546787418158) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115624272048) (lf 747682207182929946) (lf 106115624272048) (lf 106115624272048)) (lf 16577798329) (lf 100064484425782)) (node (node (lf 7046766629) (lf 9371927874227233570870) (lf 7046766629) (lf 7046766629)) (node (lf 131405532684431) (lf 882802290632196144) (lf 131405532684431) (lf 131405532684431)) (lf 3277089) (lf 119853479051269))) (node (node (node (lf 79791760605869320014184452) (lf 117660630368342) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824099) (lf 1135020364117344334) (lf 12550824099) (lf 12550824099)) (node (lf 9076870068535266394278) (lf 1044943972181000224) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539301)) (node (node (lf 14161191059) (lf 1144019870012129324) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 78071969611790) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 17114734831) (lf 105564659351557)) (node (node (lf 10671546511) (lf 918839889180065844) (lf 10671546511) (lf 10671546511)) (node (lf 98531217821732469624815622) (lf 124806918242336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389501021) (lf 1035930177937129530)) (node (node (lf 3959791659) (lf 7896125300132025040954) (lf 3959791659) (lf 3959791659)) (node (lf 1728707) (lf 1130512370738184252) (lf 1728707) (lf 1728707)) (lf 3440941) (lf 139647037456484))) (node (node (node (lf 9597722763) (lf 1080977170870698062) (lf 9597722763) (lf 9597722763)) (node (lf 846777897163571348) (lf 1144040757645852772) (lf 846777897163571348) (lf 846777897163571348)) (lf 892971) (lf 3408241)) (node (node (lf 84023517546404981246148614) (lf 105565196288046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115557138605) (lf 1130493676355878932) (lf 106115557138605) (lf 106115557138605)) (lf 974899) (lf 8926298158)) (node (node (lf 1351717) (lf 9298140896832749518900) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 1022408385884373028) (lf 5302231115) (lf 5302231115)) (lf 3416479) (lf 131954281152517)) (node (node (lf 103915728511141) (lf 1135009369001066554) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108003719927611542) (lf 6493893502061884063756) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211577) (lf 105564660285484)))) (node (node (node (node (lf 1204363) (lf 927840489888661556) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 1135026965750710362) (lf 1450033) (lf 1450033)) (node (lf 2089175) (lf 1044913185855569934) (lf 2089175) (lf 2089175)) (lf 3440973)) (node (node (lf 7527046280383705464964) (lf 837764092583591980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135801968320663) (lf 639588119544446988) (lf 135801968320663) (lf 135801968320663)) (lf 9224444023323630321834) (lf 3473791)) (node (node (lf 12416393365) (lf 963882476215304238) (lf 12416393365) (lf 12416393365)) (node (lf 140200551833759) (lf 846759199962005526) (lf 140200551833759) (lf 140200551833759)) (lf 7986798679) (lf 1080962875676033076)) (node (node (lf 819747502366670982) (lf 7896125297933001785398) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1504262753983479822) (lf 1130506871703568422) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 3277077) (lf 1080977169327194190))) (node (node (node (lf 188423) (lf 1144014371514466358) (lf 188423) (lf 188423)) (node (lf 1080969475564830864) (lf 9371909871923351961676) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 107598382910851810972958756) (lf 1044917583902081046) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3440987)) (node (node (lf 11879456911) (lf 819749696892747820) (lf 11879456911) (lf 11879456911)) (node (lf 12953526453) (lf 1022420478901846028) (lf 12953526453) (lf 12953526453)) (lf 1957999) (lf 117658348478550)) (node (node (lf 12684845205) (lf 1144046255204073518) (lf 12684845205) (lf 12684845205)) (node (lf 13624713411) (lf 855768598240018458) (lf 13624713411) (lf 13624713411)) (lf 1900728) (lf 1080963975187660854)) (node (node (lf 11342766245) (lf 9298239977124063477814) (lf 11342766245) (lf 11342766245)) (node (lf 1695889) (lf 124806381633584) (lf 1695889) (lf 1695889)) (lf 3195173) (lf 1135026961187028997))) (node (node (node (lf 1646727) (lf 131954281529456) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 8855419057754612645974) (lf 31339638464533) (lf 31339638464533)) (node (lf 13282160193960349040680) (lf 846767995585265702) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457383)) (node (node (lf 12013756563) (lf 8855401020266358947884) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1130494775464869902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1974385) (lf 1135001673158066220)) (node (node (lf 158331889188880) (lf 105565196681268) (lf 158331889188880) (lf 158331889188880)) (node (lf 8486466157489772093574) (lf 124807320944672) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16980590828) (lf 1144016568994218042)) (node (node (lf 11611234443) (lf 9371864826031473524794) (lf 11611234443) (lf 11611234443)) (node (lf 14161584277) (lf 882809987213590590) (lf 14161584277) (lf 14161584277)) (lf 3440943) (lf 1135033558995271782))) (node (node (node (lf 10403045515) (lf 1080981568917209174) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930775) (lf 9372026979807314968678) (lf 34638441930775) (lf 34638441930775)) (lf 909355) (lf 3359091)) (node (node (lf 7896026202252887867526) (lf 105565330522158) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 846758100450377748) (lf 12685058221) (lf 12685058221)) (lf 111830139851395718072385586) (lf 131950455947310)) (node (node (lf 95119098552483) (lf 1144013269855141940) (lf 95119098552483) (lf 95119098552483)) (node (lf 14698520779) (lf 1022418281489170468) (lf 14698520779) (lf 14698520779)) (lf 3211529) (lf 139650862661637)) (node (node (lf 103915460010125) (lf 9371981919621785370682) (lf 103915460010125) (lf 103915460010125)) (node (lf 1549287205854838808) (lf 792710503452639244) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3359035) (lf 1080958479173025836))))) (node (node (node (node (node (lf 155655) (lf 12886196270) (lf 155655) (lf 155655)) (node (lf 8707709976289488486540) (lf 963882483328925772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12765696388745191309338) (lf 1044912086343942156) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 1135026963469008986) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 137998642208788) (lf 101717107957927) (lf 101717107957927)) (lf 1941731) (lf 3252619)) (node (node (lf 2214797335) (lf 918836583665713198) (lf 2214797335) (lf 2214797335)) (node (lf 34638576148527) (lf 693636812631130134) (lf 34638576148527) (lf 34638576148527)) (lf 2056403) (lf 837768495797583924)) (node (node (lf 810742502202318980) (lf 864793395250806838) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12249124496039062568972) (lf 882795693562429476) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3178765) (lf 981896878013235276))) (node (node (node (lf 1597603) (lf 1144013272002838580) (lf 1597603) (lf 1597603)) (node (lf 106114751766697) (lf 1135033562820477030) (lf 106114751766697) (lf 106114751766697)) (node (lf 17114554575) (lf 747680004065984534) (lf 17114554575) (lf 17114554575)) (lf 3457359)) (node (node (lf 7600770206283894702214) (lf 864790096044785708) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653869361651826838) (lf 693631315072991244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389501029) (lf 100064618266629)) (node (node (lf 1270064576834265106) (lf 1135020364117164078) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 106115691421881) (lf 1022425977131155478) (lf 106115691421881) (lf 106115691421881)) (lf 2023639) (lf 105565330522117)) (node (node (lf 1384489) (lf 927841585507975222) (lf 1384489) (lf 1384489)) (node (lf 1695943) (lf 91266109603878) (lf 1695943) (lf 1695943)) (lf 3227927) (lf 981902372551442437))) (node (node (node (lf 1368199) (lf 981886983952089146) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 9298194953222417596492) (lf 3959873587) (lf 3959873587)) (node (lf 108203214782563297027211302) (lf 891803990382395424) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3318163)) (node (node (lf 1204243) (lf 7896044227642150830124) (lf 1204243) (lf 1204243)) (node (lf 7084382990303170461848) (lf 76972458442764) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8523735143) (lf 131951999639664)) (node (node (lf 12617728148) (lf 9371765743541136310324) (lf 12617728148) (lf 12617728148)) (node (lf 11953940559313576148996) (lf 90166597550112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1007675) (lf 105565598990341)) (node (node (lf 12416524453) (lf 963875885856505914) (lf 12416524453) (lf 12416524453)) (node (lf 1974473) (lf 891813887933464632) (lf 1974473) (lf 1974473)) (lf 3162407) (lf 126452897726564))) (node (node (node (lf 1646745) (lf 1035940075085283404) (lf 1646745) (lf 1646745)) (node (lf 101716973740197) (lf 9372081014206750490710) (lf 101716973740197) (lf 101716973740197)) (node (lf 15638257865) (lf 855780692398161968) (lf 15638257865) (lf 15638257865)) (lf 3309929)) (node (node (lf 1243022086067363844) (lf 9371927868729675431980) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 68723570810925) (lf 1130507969604599822) (lf 68723570810925) (lf 68723570810925)) (lf 132507057856689) (lf 112159246352430)) (node (node (lf 2617548835) (lf 8855355988668131672116) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 6644498464) (lf 13490512069) (lf 13490512069)) (lf 17114718399) (lf 117660629778437)) (node (node (lf 26941055082509) (lf 8855401027962940342330) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 891820485003231300) (lf 1761367) (lf 1761367)) (lf 3375413) (lf 1144046255808168048)))) (node (node (node (node (lf 1138821) (lf 126454441230382) (lf 1138821) (lf 1138821)) (node (lf 34637904994343) (lf 1080977173152399438) (lf 34637904994343) (lf 34637904994343)) (node (lf 68725718605901) (lf 792711602964267022) (lf 68725718605901) (lf 68725718605901)) (lf 3293509)) (node (node (lf 81000834017446539126980612) (lf 1080990365010231398) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 137999850168358) (lf 101717107859607) (lf 101717107859607)) (lf 2056431) (lf 3375485)) (node (node (lf 3825410069) (lf 1035930175722176558) (lf 3825410069) (lf 3825410069)) (node (lf 106115691405495) (lf 1022407285433204758) (lf 106115691405495) (lf 106115691405495)) (lf 1126035161941164210) (lf 963869285364187188)) (node (node (lf 88858040197222780681601030) (lf 8855274924974350483510) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980237) (lf 124805576327204) (lf 13758980237) (lf 13758980237)) (lf 3326221) (lf 1144026463994478597))) (node (node (node (lf 303109) (lf 927841589400289334) (lf 303109) (lf 303109)) (node (lf 132503030833297) (lf 1144052856703139964) (lf 132503030833297) (lf 132503030833297)) (node (lf 811075) (lf 1044917583901622294) (lf 811075) (lf 811075)) (lf 3178841)) (node (node (lf 1140973581) (lf 9371756731943835041836) (lf 1140973581) (lf 1140973581)) (node (lf 1405154423445192728) (lf 1022407284762116108) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 8389500973) (lf 102265185689658)) (node (node (lf 12550627475) (lf 1080983764853276718) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305118384) (lf 84669039378458) (lf 869299194305118384) (lf 869299194305118384)) (lf 17114783927) (lf 963870384875814966)) (node (node (lf 7046766631) (lf 981884781036519478) (lf 7046766631) (lf 7046766631)) (node (lf 1695887) (lf 1130506872374657072) (lf 1695887) (lf 1695887)) (lf 3178785) (lf 1135024762163740677))) (node (node (node (lf 335897) (lf 1144016570537721914) (lf 335897) (lf 335897)) (node (lf 12550856883) (lf 9372081008709192351820) (lf 12550856883) (lf 12550856883)) (node (lf 128108608413863) (lf 101160975794208) (lf 128108608413863) (lf 128108608413863)) (lf 3424613)) (node (node (lf 10134659219) (lf 105564659810348) (lf 10134659219) (lf 10134659219)) (node (lf 94905178115550791936065562) (lf 675618016075104270) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8523735087) (lf 139648581034110)) (node (node (lf 10671579287) (lf 837768493448773684) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 96763667415072) (lf 1630279) (lf 1630279)) (lf 2056379) (lf 963872583899070522)) (node (node (lf 15637881001) (lf 1135012671696896058) (lf 15637881001) (lf 15637881001)) (node (lf 6107619411) (lf 1130507972691607612) (lf 6107619411) (lf 6107619411)) (lf 3309863) (lf 138547525812324))) (node (node (node (lf 1006739467) (lf 963883580558852174) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 9372026973210245202010) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080992019110232232) (lf 7305766440476973973564) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3441003)) (node (node (lf 1237015) (lf 9372026947921477763116) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 693635713119502356) (lf 12685107381) (lf 12685107381)) (lf 958547) (lf 119852807602181)) (node (node (lf 11476983971) (lf 9298122882434240004148) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 127550328954912) (lf 15638012101) (lf 15638012101)) (lf 3195139) (lf 12885991524)) (node (node (lf 103915728511147) (lf 9298140900131284402234) (lf 103915728511147) (lf 103915728511147)) (node (lf 118211661586583) (lf 1044943972181237830) (lf 118211661586583) (lf 118211661586583)) (lf 3424567) (lf 810742501530304556)))) (node (node (node (node (lf 1204359) (lf 819754098831573044) (lf 1204359) (lf 1204359)) (node (lf 34637770711055) (lf 1135024766727454806) (lf 34637770711055) (lf 34637770711055)) (node (lf 2089179) (lf 846754801445732366) (lf 2089179) (lf 2089179)) (lf 3260743)) (node (node (lf 11611021453) (lf 1144046257351671920) (lf 11611021453) (lf 11611021453)) (node (lf 100617327796375) (lf 138001863434308) (lf 100617327796375) (lf 100617327796375)) (lf 1859755) (lf 3383707)) (node (node (lf 5973155865) (lf 131954281152558) (lf 5973155865) (lf 5973155865)) (node (lf 140200686117047) (lf 1022413882503069718) (lf 140200686117047) (lf 140200686117047)) (lf 8523800679) (lf 98964972798004)) (node (node (lf 88859811120685952352403462) (lf 1080969475899916342) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 1130500274633703462) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3293455) (lf 981897977524863054))) (node (node (node (lf 1351813) (lf 1035927980457377846) (lf 1351813) (lf 1351813)) (node (lf 1080969475564863656) (lf 8043744298613848326220) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1859747) (lf 792716003695263766) (lf 1859747) (lf 1859747)) (lf 3293529)) (node (node (lf 3288473613) (lf 7600878308063751618604) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 1022413881831981068) (lf 12953526455) (lf 12953526455)) (lf 16980484301) (lf 112160790339660)) (node (node (lf 102815008776331) (lf 139646433263662) (lf 102815008776331) (lf 102815008776331)) (node (lf 106115490054320) (lf 792718203456716826) (lf 106115490054320) (lf 106115490054320)) (lf 2015464) (lf 100064618643510)) (node (node (lf 3825606697) (lf 1080963973644058678) (lf 3825606697) (lf 3825606697)) (node (lf 1695949) (lf 891809489886953520) (lf 1695949) (lf 1695949)) (lf 3293473) (lf 119855693725786))) (node (node (node (lf 1187975) (lf 119859653623898) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 9298239990318203011150) (lf 12550824083) (lf 12550824083)) (node (lf 9076870067985174806694) (lf 127550328864800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)) (node (node (lf 10403111059) (lf 7896125292435443646508) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 124804099473422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 17114718439) (lf 94567060504620)) (node (node (lf 12819095695) (lf 927847088434823220) (lf 12819095695) (lf 12819095695)) (node (lf 7896134315035445444742) (lf 103360737280032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389500989) (lf 1080966174210916410)) (node (node (lf 3959808043) (lf 8486421110491804434490) (lf 3959808043) (lf 3959808043)) (node (lf 1728659) (lf 103360737509436) (lf 1728659) (lf 1728659)) (lf 3457325) (lf 1080990361923141637))) (node (node (node (lf 10403029131) (lf 1135020366399242318) (lf 10403029131) (lf 10403029131)) (node (lf 846777897163456660) (lf 1135039055815114852) (lf 846777897163456660) (lf 846777897163456660)) (lf 909411) (lf 3441009)) (node (node (lf 118208171548823) (lf 98962757812270) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 747678908648046612) (lf 12953559221) (lf 12953559221)) (lf 811091) (lf 9060515886)) (node (node (lf 55528894341157) (lf 9371927873127721943092) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107537483) (lf 792723701014855716) (lf 6107537483) (lf 6107537483)) (lf 3514795) (lf 131954281341040)) (node (node (lf 130304007577765) (lf 1144016568390025274) (lf 130304007577765) (lf 130304007577765)) (node (lf 189121973370952) (lf 675616912067182604) (lf 189121973370952) (lf 189121973370952)) (lf 3227961) (lf 963864888861179948)))) (node (node (node (node (lf 1335435) (lf 981883685417205812) (lf 1335435) (lf 1335435)) (node (lf 62125695688749) (lf 1144034165005467738) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761439) (lf 675621310113693716) (lf 1761439) (lf 1761439)) (lf 3457357)) (node (node (lf 1171471) (lf 94564711252012) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 1022395190134030348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7584194661) (lf 3506559)) (node (node (lf 1269787) (lf 1080976068271767598) (lf 1269787) (lf 1269787)) (node (lf 864796144299327646) (lf 1130506870629826582) (lf 864796144299327646) (lf 864796144299327646)) (lf 7986798647) (lf 1135006070465789957)) (node (node (lf 1035920284480454790) (lf 918834386253217846) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920480632667160590) (lf 855775195309785126) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3293461) (lf 1135020364117164037))) (node (node (node (lf 319495) (lf 105565599809594) (lf 319495) (lf 319495)) (node (lf 8855301943827363070096) (lf 9298140910026889052236) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 107598678076771388835266596) (lf 7010609509406131847194) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755)) (node (node (lf 1187983) (lf 8855256905078282829868) (lf 1187983) (lf 1187983)) (node (lf 12416622761) (lf 855760901658624012) (lf 12416622761) (lf 12416622761)) (lf 7584211047) (lf 119857371734106)) (node (node (lf 12684845197) (lf 1144052852273938478) (lf 12684845197) (lf 12684845197)) (node (lf 14161584323) (lf 882790196004290586) (lf 14161584323) (lf 14161584323)) (lf 2056315) (lf 1135007169977434117)) (node (node (lf 11879653543) (lf 9372026953419035902006) (lf 11879653543) (lf 11879653543)) (node (lf 1679561) (lf 96763667775536) (lf 1679561) (lf 1679561)) (lf 3227941) (lf 1135026961925505114))) (node (node (node (lf 1253521) (lf 138551351296124) (lf 1253521) (lf 1253521)) (node (lf 93091568025198314593337380) (lf 9298140915524447191126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 108807456308923179341512744) (lf 855775194840023078) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178857)) (node (node (lf 14161240211) (lf 9298122878036193493036) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 792711606386950158) (lf 1548349) (lf 1548349)) (lf 7584161841) (lf 100064618266670)) (node (node (lf 19327623192) (lf 1080969475765698612) (lf 19327623192) (lf 19327623192)) (node (lf 5973286983) (lf 138001460477984) (lf 5973286983) (lf 5973286983)) (lf 139105000063164) (lf 112163071557637)) (node (node (lf 12550758563) (lf 8486430117691059191866) (lf 12550758563) (lf 12550758563)) (node (lf 1720516) (lf 891817186468347966) (lf 1720516) (lf 1720516)) (lf 3457327) (lf 1144040757645852677))) (node (node (node (lf 11476787339) (lf 1135024764445753430) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 9372081023002843512934) (lf 31339772698647) (lf 31339772698647)) (lf 811051) (lf 3391859)) (node (node (lf 7896026205551489900678) (lf 1080963973643681838) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091061) (lf 882786897469407252) (lf 16980091061) (lf 16980091061)) (lf 2056439) (lf 138546786975749)) (node (node (lf 6641602578041397330052) (lf 9298194940028278063156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504387) (lf 846766896543399972) (lf 14698504387) (lf 14698504387)) (lf 3227913) (lf 139650862661639)) (node (node (lf 130304812884109) (lf 9298239979323086733370) (lf 130304812884109) (lf 130304812884109)) (node (lf 1549287205854838808) (lf 891789696731185164) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3391803) (lf 1135001674701570092))))))
set_option maxRecDepth 524288 in
private def p17891 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6341938ba08dbb061c49a854f0eb61b7439082e102ee2e041938b848e33091412389448bdf1a242f745758a7e1194236818b079215d438c47358a2a1a06344868109f915d602c82bb0ae918ce34386328def16bc2c8c68b0b211b8e31982338d0e16ca117c53f08ca11b4009818b09fe153c29d86f7045e016416282bb046615d639a8a27123206344cc4233939e0c244cc422f88ca13fc29d86f70a9e08bc15b832b046632443ad87dd0e021d04112c30b044908be236846509fe14ec37b854f045e0acc4e7877b0dc6289c4cc830b0ae908be11787198ef601aa117c54f045e061c4e7854f0606234c4b082e10e311cde01d872980aa15fc34385b302b91bde2a587eb0dee152c1628a2e8e3305dc5c04717860e270237bc233145d1bd634685888dc708cc48c465d8612179618589008a7f13fc29b448f8ee6152c3c08517098e153c3a4853f0dc60c2c0eb848f05661c2c17182450596181430486a10ac9123e2a587810a9e1d24371830b06421ca4112c18d1741004e0c5848f19ea004c0e5846d09d5062e27f846b0a6d004e67b8cf5044a062c24c848f0a9e13ac23286f500261bdc06182070e2e0af432e85e5129d1976171865c8e2f272417288ce8def33e415e86f7191a1d4417187168def1d4c171871880271dbc15b83c900262e743e687c70e6e063437b47cd8a0e3234651803907c51bd63e687cf1269197638c897b0e2e2574172806b046622ac04b8206844b062c1128cf505760b142a5854f06421bd45e78c9705c627222f2c2e71191089667a82c51445062e27f853b0cba29540e7846b08ca062c112876e8aeb063439a42258a9a14fc2a78327065a0adc11283c90ae908962a58cfa8317062c52a854b0a9e137408182c1058a0aec18181e309d21bd43e9822506422d7a112c0b9044a16de2f281650c8e16da39ac54b0a9e0c8439a47d38a9e0b1415d854b0dea1f4a0c5ca550cba13a40c547d386422eca0c5c1cf08d611940c5811d0f6d1f1667185ea8f6f141c1f046f58a96153c4e48a25061226520c5c54b0ede0c9c15b86f50faa1f4c53a89bb017e062c0d189370f132b745cb821317411bd63b783c90de91cd60d18ba08deb0adc2a6853f0a9e15d66498a690f6e1d443e287350dea0c240eb8517098e0f043c484ad06ee15d2534c06b14d2010c37b877197662e841088ae68edf1dbc1e4877099f70f243e94cf98ede1dc63b8806a94d3152c16287d30a9e32343a9830b0ded29861af84010b0301542c0863494ab123c67b84ea8b7f1a1c2df47d38fa61f54035465d89fe14ec3e787cd091e33dc27581cf08d6197449ac3c900d519762478cf709d6119453984590a9629ec2a789f5126a046c32e83bb14a919762a58a7b0a2e131c216854d14d214fc28384ff06f2159434e867b0c4e19741cd8cdf069e0fd45304cf789fe13a429b4cf589fe14ea49ac30b126908ce119823100d50b361668cef081533ce1a1833b07bd33c60968c7d85e231f2677c6050c12190a676c54b0a56135c2b4455d8a9a1572675c5490ab918ae344862a99d3130c336c4830cda0e6a673c6090c0933962f88ce38cf61972661c4831986180a65fc547061232fa670c5fd0d1d331e2168cc699bf0d4422143d986de01aa1bec37d07a610321bfc54f07b20b6c1ed825504ae0dfa66ec58100a90f662a7849b03be07841ec4cdb8b6617de34385f68cd70bb4335466d8cda1a4431145fb8c8e17ea66cc22d066519c633884828cd704b43354cd78a1a0f82669c4bb19a533560ed82f119a7026c10346398d2e18e2080c0d7020133062a7824f198119ae2a7824f06320b5a11dc3d507ae00a211bc23b00c208da223c42d088d19062198437033d0e261c48cbb0c3613dc2bcc5790cd6120a2edc483043219b434885da8aef15dc3204cd1813608221c0c6910c750dfe1c0837f0051322e645863a999f116c2224ccd99921a6a665c435086e00a230fc67b0c3d15d621684830cda15d434c85648bbb1774664c6890cb531ee63d8482998f0d442234cb38aca32cc10c4cc5890618fc661c67b0ce1330618c82d4997f091c1654cbd83ae091c1684cbb880a0e2465cc6390d2e186a65bc6130cbd32d631c86970d1d177e33d85de8437150c0eb830b04361594659c5df0cf61a720cec047033917e615780550bf21606339858099630cec1ac4caf806e06f40b48182995b0a341634cab808e06fc0ce4ca98b3604a634685b0824f04a4004812681ab02d40ad40d381aa034c2874ca784920a8a652c36907520f2a651c035023a01aa650c44f06d6326a64fc16903010dee024834106f60d5a64dc0471935327602381c100d5326e0d0802706b53266219854b0a56143a2dec68d0b79004e0238012992b06f464a4c978582257264ac04702d20682649c0470382004e0d0801300d5324602381bf0345184e3458612991f0efc03542fb8a920bec2b04c8d85860b14035447586e201aa238c47108ea13f416586810d121802644c311191117f634b85fc991715d434c4c898a9e076c17582d898ff10ac28a84ab18fd157e2a484b90602157a643c0ed028d321615e827499071a642ffc6910bfd320612282ca98ff05dc21f4c7d83b60b6263dc6910cd91a5634b869498f30af463bc0ed04e931d62bb869e87b7103428682da87b310341ec83db005108fe02f8065047d) (ReplayFast.packedGroup 6 0x33941414cd585ce156a668c42d0a3e1a02346c4d10d19333e0f082d8997b126c1034cbb81da0f8265ac34d07c932ce1e883e099630d241ef42db85e20b6a656c1db05a932860ef81e10475327e1e983de992f05b40bf437f82660bb41bf4c9386760d5a648c0eb029532061e883de98fb0d341ef4c7583860672624c11d058d2f960b8819c97c31a641c0870697b301f40524bd5823603e25e7c1cf08dd0b6e0ed82da9767140c1f04407963e101a5d7cc490882315a58fccb50ab52b76032846f0a7929a603e809c8fa7091416840a7817e029a25bc4b719d51c1e1e7840f0df30ddc202422b86f21012113c22b044e01aa350c0d701f11a5e0e6846e8d23075c168468d83a619a2345c33b06b517e608985f8871315141c4468980561c1a166c54705991a1e1ba8ce88d0b150c65946838a8a32ea239c043163d11c623984708cfb147466f421b899e086a1edc54f07b519ee2a18adc8cf3153453446738a8e1f4a2bac03d0ae919c612786f88cdf046c656466589763342331c307197910e62158438888710b42214179805e05e20bdc02f02f50d1e0188346811f00ac047409180560242045c02b01150236015808c812700ac04940f5807a03d2079c03d01e503c601e80f081cb00b407240a1807602820c8c03f0321064e01f8192831f00fc0c74197807e065a073c02d01cd065601f819481c700b4071435380820d4a1aac04106a9111621684448c9b1a4432645838d2e160a32bc6970cad0036339800c8b9b19cc2e645c18ce61702324c6730cc9185e33986168ae31a1c2b846098d0e198a2e5c6870b9517b630485ec8bb318242ec462d8c9218b2310c6490c4119a633d86708c9f19ec33c45e98d1217a2322c6890c9d181e30386448c23181c30846678c0e19a230cc6070c31191e32386668b9f191c2e745c38c8e170a2b7c68d0add1836346860c8b571a342d5456d8d1615b22e3c68b0b8d13f634284fc8b0b1a0c27e45838cfa13f2241c66f090501562c280548afb160c02a457b8afa01522b9c57b00a900362b9800c8ae315c4006456f8ade0032302c6050c121a842b24ba1897e10b4667463b8d321a4431d840a8597151c16542d18a8e0b42167c547059d156e2a0855a8acb150c2b244078a8a101a205c545081510162a2840488131514204443b885610ea21ec42b087910fe215843e95cf012457348c58a96231226ac54b09a92e7625d8cd4802715240094b978a9e31f25c2c54f19e12e060248cb0820301140804b5f837a327a2b4c1c31941067e023819e8343011c0d041a5808e06921adc04906b50d66024835886af01241ab435d80920d722b0c54b0ad1068e02381a2830300dc0c042dd8a9e0b72206c54d0819115e2a4856082e710dc0b940a9808602a207fc43308ad03ee02280fa81fb011407e40ab808a03fa053c0430155029602180a4813b010c05340338066027207cc04501f11156219845488a710cc229417f806e05fa0c3c037030d060e01b8182830b00dc0c2434d80720d3216ac54f05a90b5e2a782d685b3153c16c42db8a9e0b6a572c54115c90df62a6837c8c83011c320456d8ada003258fc0a500fe0206040849c96330be419b4b139456246410f88d2892b125c24a8087199518a62a184cd073a159463a862895cf0e841a0835895cb15142a389ee83d312ac0bb81e895bb132c28b856485730aec15c4ad18a4e14ea534c3d30a1d0ae615c806a94ab011402382a892f710b4265851f12f51b4e29486d28a0f116428349c9856e0cd24bdc18d0889253e01c803507c91b4621986d0918b148c26a48af84be07a42f585d78cf6175a3e9c1d719011b4623285250da11f360f7849c8c4f19ec313478984b2143a3b8c54703ae0c1c165475584be1946328867b0bd5175632786890ba91d462ef86028e73140429b45898b120152383c0550b12024a37cc2b7061e0a8226ac4d50ad11b4e15b831505411b4626984548cb7148c29b46258a4e14da283c2b70a5214e21f1c65b0d121892009c013006a00e428383e28cff19ec32840a38076028a2d1c11502c915fe343857f00a914fe08d806a891f18bc112c68b0b45062e671863e80331a4433f84fc8027004c29f846508da062c27f84990a9e13a429d83c90fa6006424782bd056e060c112832704061f3436886d305ce1c1a368c2e305ca1b42112c0470086153c11287550df21ce41838770844b141c02284ff00920fd4023854b0a9e08943c487050dc21b7c18487508f13011c0218507008a13fc02483f5044a152c2a78789031a1d14392830b0ea30eec5f2875117c10896023854b0a9e1ecc3a7872f044a1bb23e6c507008a13fc02483f5008e010c5ec8ae5173a2ebc5ea87cd163d1f4e27f853b0a0e328c1f045a78b4e231417188a68b4f0b9417389488467057411985a68f9b08441f486ec8edf02e40b247538c62166e346859a891f011c2474751808601141f4835116322b4458982110dd51d261ba83868e8322bc17188cc8e430d8c20045898dea15f22bac0c901e5004e27f80130a7504a609485888027004c2ba82b70a96153c4e785e5945e0c2c48c45758a96153c2ba85e514061b7618689128bcb0c24183893e8aeb152c2a7822f932217944e040138a7e08bc232846d0026062c24c8575057a0b1415b86dd0792323464e80190fba1d040c187010406)) (q (ReplayFast.packedGroup 6 0x18fc16884fb0811365e24f845b1b2e374a49ac3c71269374e22d897a9aa309141708d50888f10b42234dd1839e060a003c10d000d34762358d1c87130ddc1c44753835e1d4a654c10d1951167e087859e8d0f128c343468386ee1a0a6e1c3651b8503ce06680f2832b06bc0ca4dcf820e057256ec06715b9371e1238dd098eb135c63a4dbf8236373a6d1c3651b7d039e08780e69b37041c6c244eb817a366a25ac4b509d5361e08680e29a5702bc6954cff8a5233fa69ac36b1b8d34ce1b88d3287530dac1d44267838e099a68fc1c31b45121e2438d8685430acc150467d899219f2649c3691a692e0608d8d1e8ce314a433846638a8e198a03fc0bd00fd2b9e1b38c9289130da457340138912004a5afc367170100de01b8b5e9ba3075418482ca98eb14ac63a43fb869a008401943f787ee01441fd46358c9218d21aec369074e0d726e7c2930a4e03f26e6c3dd0a1d2f660a68bd894d305345344dcb807a042c2bf4dc982ce05e2040c0bd015201fc0404dc7889e0d626e2c0cb0222038a6e1c1bb1b83045c2bf4dbf822e1002073c25d01cd36f61088d989b7713741e54203890a124c1014daf817e02a223ac0c31b5d02160e6847481070214041849c889703140e684e904710ea622583a906b112060138180870b12b41bb840f070911f6240847d1aa911ce05e84729b73140c29d4db786d20d62259c4b319d536d6127830f1959352e24f8d4a9b67140c29b4d43820a350a6d8c11b051a03e26d7c3930065037e6be846081bb037c06e4dad80de36b20cac217032936b6057808c9b57059c0c74da98252023204ec1550139369e1b483ab06ad0ffe31a83fe832b11040ca45a987260d32105c3c506990806100848d041503d607a85a906a9369629285369b47113c0d04da18b5e0592119c071011903ce083823301e501ae0e7806a881b0f4c2064d9f8a5e15826bac1c1058d1b3e03780af01450a6e06c80fa852b0a5414d850e8d9b16c40b2438f8d9e1b34035401780820e3a008c011002e01aa007c00f002a01aa2acc03d0e51111e00c8659088d099e133818280f7043469c407980f201ec24e4007805a05942d885b30b3615fc00380e2882315642084619837a35d21dac21101410ec60168618874b0e941d8849c87670ecc1da849c829f053c68c4d8f835a363a371c15d0dc60fe23a9c03f06c211042be85cf032503c608380cd046603c21f6c0cb0222038c3a983f881b70fb406d80fa8aeb041406485749b3b02e4394407f80fe02a2654c15d1952038a23ac0c508e9366e0cf801f0151366603980a082af055c2394d978876365632686589b0f125c6c3450b808a011c2854d93808a035c665812b01f1361e1048d87040d364608280c901e1363e13d82ac9b1b16740714d8b816a3626038808a9b0f10dc6944d7984e235e2247c0f3091e0fe26c2c0b500e2022c094c12902b935e621b8d78964f010401e8b269b0714042848433086a0fd41d383589b0310dc6bfc1c9030502761d7809c9afb191c2be4d7b86da0d32275c229039e13aa6bcc1c7030535de0e782c68c2f019c032846e8b0316041fc43f387fa185c31a43ef87de0fcc2874d7582d205fa47bc5130a2223da6b9c25503be0b5263ac0ff18ea114a6b8c4bb041135962918d649adf03141994d6d879e102a6b5cc8d00d611b429e4d69838e061a58fc707081e2c7a6b3c3c9078e323429e467d885a19f26b2c3130ac1358e12185210b05358629485e09a230d1421c45e18a9e3442111c1b9016e022c2f082229abf02dc110808b0bc31bd42f04d5d8cd216126adc1c9030d356628183d50a6e355e1b7834c9aab189c1cd4d538492143a6a8c1d50595353e0e4846e9a9b0f4c65d4d4b88b610e2653c5290566329a68ec46d06f7253c035435b86b60d5c1bd8d1c9a9303f406cc0db01b2143a2fdccf908dd167e07282ad0bf6167a699c39106991866699857a8b5318642d44d259a4a16ea6a3c3710a6d346e0328d1a872b18442d0438f86c215fa150c24905410a9e1c7839509390a7e1538505053d34962e38190817702ec69240dd81ba143a6a2c0bf075602a26a1c0c901c535060b681829a7f09e40c94d3d85260a2428745c382f216362e1858c9a7716fc2c5808a9a73032c0714d37809a014c108806f0322023c37a85c89a6b0e9c1f883568aeb15d42d28d338b36038a698c5c30b3d34be2e381929a5701bc6954d2d8dea164a695c0a30b261bd4046409d80ea02ec04e450b8a1614041524d29838a060a150c52905410f6601c83d895eb00b40178af49a4f258446982e1139d349603a80329a4703340784d2180e6028a68fc28d01551a2e1b3868a9a3b136424e4d15899e1592689c31305da347218dc24f0636344c68a4d1d85ae0b6428284930ac1346e02f823c9a0714a46814d1981ae03ea68bc1db05e20b5268ac52f06361582689c49305b93446127850e8d0b133c3424d0f82ee145421d4d0d861e0adc685c2ed066113d627a85649a130b8c3394d07849209d2682c30f05620ba41984cad85d632b2681c2b30a75340605a809284bf05dc12f4cff856e14ea1cfc37909a20e7a67ec4d701fd33ee186867a98f30bb41258c7899ab144c2578cd499f3149407f4cf78a4a33a267ac52719d133c62918ce8963f12b458f4ce9857a14ea672c11901f1337e28f818d12f6) (ReplayFast.packedGroup 6 0x61606881151c6e0dbc5ae848f08660614562804106be1ca224ac0451b2603e40aa8494891f02e405a8ab6882304540838b2a87fb0fa42c04195805e00ac557412b819a123a068c12b1c6e2b5c39c8e39155600ac21a836d069a0e0c5b680bf008614242198b5d16a202dc0ca8b6907c203445988d890b16163c303841116b20ebc5af8b6500820ff45a481b11af22d54243c1cf19450ff61398d80832b10dc0f182551c4906161d58b5e825738dc695843307322d7c5b2843506da0d341c18e39155636b42c5850907c218cc71c836d00722da41af812b16160fa408583fc825703b407480eb0b962aac057802b013e10dc0228df919961254243812b1b2606140ca827916922dc45ae8e1d16a22d340d882111b5534ae6958e368193041406445978b9e165a559c2111c3a2aca5aec43316b935e61af8dc09a5710d41b68e39069a2aac1c18d2a96bb13a434b419586c2172c01d85091b860f845aa8d79169206d46e58b0b019e0ba46d88279051e2d740ca8b4c9c7310d42d4c36d0b5134b6696808a9c6f14241ef4e358b62012a068c04301a138ce03880b7011538c6037808a9c5f02bc68745b78b6e088201ac0351bf1034601a8437086a01f40688028834310cc21b81c30341385e05886f701411d063a08a031c2e2612716c41f05d138ae6ff8a2c994b04746524e2981da0b1a70ace1512a5389e4e88307133517f649c85fd1aa11d063a082e705ca254a712caab16a2079c5a44e23837e1902710c1b3036e2de217ac2f5066d082e01c843506da082c15c44458a3a111270fc371179d38760e186409c1b018c030846e9bff246c10f88d49bf304f407481410929361e0048d868a03140429d4df784860a0a6fac1d31bfd37be05a8de3821a056a0f0c1e1026e376a502c37706f22812652c26f058d279626b852b1bc5114e2328452833b12bc4f240e583820672005c0e5001605ea1d0c369194a0f2c1d0849c99cb09fc0c942e9819e3392125c24b05d1062e0c58c5c8ea3132c3a84de9839608e2670c2450a26338262ec51d18b9371e28b856482c3147c0b04d259aa2345e6418cc299b710ac6fa4cd9860a3362643c2f7190d331e66d816498f70b946e34219898a25ec0c684df04310d0607f8455068234a23a8c3070ee206343a8821884ab07240c041df84aa077c16e4c6588960cca62ec4c9198d13ee1888b8489e713ec279830b0c0a1a42336c4c906a210b43364c1785ca23524fcc42b13f127f64e58888930f0c2c18689868d0b0c2c34249fb862a37da4fcc4ab0d190dce1b98e0c8d0b075c34249eb98ca305c1088c5c93cb074c63d43eb9bd20faa334c51b0ac913d62a184cd06ea19a4301869d09ea0b2a4efc45b0cf9275e06283ca89cf139c24e49cb862a37e2174c2e905ad2636409821f0ffd0cbe17b832e921f03ac1f2406b86e201aa424c8491a2e27ec487842513f9243e48789d70ad60f044fc490f921e10644f5490f883e279428c83cf081e15ac4e589f919fe0eec4c6890f13be0c346454d1785f6272a687c06f014103660fa8618815702ac07c852701b10ec629482c68647345c19182da84570f3c11540c981920ec2114c3770cd1080e114820299cf06a46924cc38a32382252ac3111bdd125e24b8a54833709440cd49398956343a133c16d04cd1d562558d0f02ee1d52321c92b12720d444934161848e05843b8447f83ae330c3b842cf8c7a190c3408ce708fe0b3a70bc2e111e1019e0338e169c370bfc22b4e19860e204270bc05f0795385618388fa8ee3091c3b84e1383ae0b2a708c33b0699344622c8d10891f042c2474e0f82d235fa6f3c4ad1bcd383621584a91c17151c26781d70cd1322e6458e089a4b059c692817a85a30b442044e09899a15920fbc4cf1c1107b60f681f7093938262668926995732ac19b4e0799c625ea702c4c1099a21d2701c11901f938060eb8ce1859633842ad44b58396328a0afc05f0471048e022804302b10486090812302bd080e0e38203096905860c686010bde0a0a0afc00d0b6a012e0af804b02c10a0626482808963151c0ea8375096137fe24f821f1a1e17562ea81e89bfb087415583348ca305dc687865104c937ee340863d080917f62fe864a856b0ad419a4cd985f233626f7c2ed1bdd37e617b8df785620cc26fac49f0cd101de0a3814b00ee04e2275c1bf09d537ce0df82389b7b02cc6de4de584a237926f8c0b102b914b6296850e9bd717fc6f58c7a9bb304646ec45db885a132c0c685da9917322c11543c5878a3272047c06f015e023a2d6c00d0b5937be09682d694ab140412783191bb604dc52a813519950c8e09683229bdb06e43944deb88fe13e41654de981de062415444538a4a114a6f3c3750cd117362e685b49bc7011c02480fe8937126c10240a381461bde37b815c8f1310b46f14025804a009c3c44de584a600a26f1c51d0d01177610c85dd08890b462a3863d0c861a04673847f05a1378609c80d10295377e0128138896312c43344ddd8136052a316c8911076063440944fd8b06192a0cfc1c1033d0a06290842d06a2111c27e82810c5a0faa6edc24f06320b722f8c2830432177c2f84dd9819e03ea6ebc09b0291066e0cd8172991f0f0c6474d718a461582694c36b06ad081e25d8d711a52081a203c377081e101a6eac543099e075c18586690c06))) (q (q (ReplayFast.packedGroup 6 0x1ac2131c5e9005e00b41218cd104c60f3c1558ad10ecd16e665d83cd080913be1c5861f0d26186c31c8377081e12b42ad84ef08090e2e256838a806300bc01884a7164d110e291853a870f0db41a7c0c307950c061b683ca858f071c16342ff81561dac05584190d6107ae0558265060207ac2af86d483d700ac01784b30eea129422b82df0eda0bfc32a85d903d607541798746860302ac3bc42ff893e0bfa140c37509460e1a055c2fb06021f2c18080ab0fa2109436040ab860202ac3cc856b07761f22055c30104ca02ac3da84190d8102ae0558cff0e6615041a787150a260a021a7ccff0e6633d43d5843f0de50a06121834f0f560f3c66882810d36330a1a7c4c70a2e00bc0168ad10c4a0aac22c82630f8a110a055ccff006a0d3c1a887ab0a4e33d456883d10c4a0b141fa841f01f202ac17480231ba22bd2254c2ab0a7910fe1868ac4887b058c33385b886030c042548265005600c421e85111656194c32a86210bda33fc1c5843f0ce2105420987490f2519c6017802d0f4e1cc467a8ad10e220aac36c443f89522cac3298621005600c43a484a91656194c310838b087e1cc420a872c871700ac0188377081e0e2a21fc4a91656192c31c843f0dd2105438386ee887f14442548b2b04ca10fc32586950c7200bc6cb8671082a0eec38387ba8ce3132c28e87a3061a159221fc4a91656192c32b8421084a1ae433e84590cb510f625482fb005e00c467f873f087e145438f82bd0a7a116421e864b0cae19ea21fc4a9006200bc21f86550bda19c432586570a7a116433dc97b0dfd19c6017802d05560af436c871e8603099417d83010dfe1a9c3f485170d461f8c24f82ff0c961a5432b867b1ba62e84185873f031219c43ac46a38dfe1a9c3f486a90d92107c21187af0f3e1a94351867c8d4b1964664864d0d361a9433d46a7884a1b22352c03106160c343ac873f1a0a36d438f8c7f0db51a8e22c8b0e86030c041e084a70a222cac32583bf0caa17b432b86a50d461bec361853b0a4615ac38146a599fe00bc01686b50a7a0aac15e86c30d4a1a9c36cc24304c51b0e16282c30ac11ad61328459179e25ec29d873b0a4615ac3a143018dca129c595864b0d2a099435a84250f1e33fc67d872a85ff00bc018845b0879099636187db08ae1b0c3ed826505fe1c6a132c2650a2a1f0a132c2df0d861f6c017802d0602099412282f310910c062f5867f0f861b0c3ed803118fe0c0436c46c38f161f5c2b587df084a1b0a3c5cb3115561e6c3e18b2b0ca61884015803107821d243c54b31894e1f0a595c02f00622c9e288843e95572aac1dd87d6955715ac21087de8b13084c5554359816e06ac2c48e32834b068c0d28069004e0d624a7c94f1bc9125e4a78496926b253c49a437f929e0dfa042c94f01092c5e4a78d6a961f253c6b34b0b929e3282113c94f044d0ae64a782b88477253c11d4ad7929e3272014c94f00512b264a78c8c87fb042c1fe4ac5831a2b12296c54b0a592b1662e8ccd19852af621585150486006255bc11301a902067118080832b02cc0ca4129816a04a2284c2450a112ace05a8dce955f01046bc44ab85c633820cec541033900e6255803884430754110434189220d02279c4cf09e505861838160955702c46cc473987a21ce2552c11d0a792a7e2a08de68eab14543aa40d984e603623a8c1b71b3907861478bd483bf253c24b81e1025a35840ef823a87b704cc1ed4739809201142fcc52707e9001608985f9055e001469785f281b7046c06d8d3d015501ae4a7806a855b043c12e82ac8e6b07045f2465188860f8e1f1839a847f253c04284e9047d181e0898164846702d411945d586ea130c1cd45d38426084462f45b7982a304c1078c18812b12ec0ee80950409163e2948ca48ac3253c647453f929e011429f435788420d5a284c5130a11142e1718d0909d6180c26f8e068a130b8c7004409879e1022280c52f062e1582275c1d70ea1097e28a825e89a7063462e436789560d9a229c4d308a51256282853a891f0c2c6844437848610ca21ac2ed0665032601e80c8886710ac39a4407895a101a208c4bb04090f1603780af1a5a343a1d9c5290a6d0d9e21585790ba607a2110c93905c21752105c0bd1be507960e1836b089e11ba0d0c3671c2102061d984eb08a202020cac2110441061603d859b1c6904a637a859b1b0e0232068c1cf07b100e628a8650806b38dc71c87390a1238dc65d8d8107c203a4075836f01a206545ae848f006a04a45de8b79022a06140d0803903522e520c2ce3706de10d41a6843303ca0f045e7403986de2d745de80390866068424a8b951b062c5c01f868b030a2ee20f2ce3706de10d41a68b5d01a2123c0748383007210dc285802900da36a2094c7391c6e14241f080e901d600e40948045092a14041b7843304162f3a094ce3700721ce41b78435069a14241f080eb197636041e2803501a22d742478195070610cc6c184110d1607945c781e702510f165ae8433034e38840d881ab08de2df41e28b7483cb2c9c09481e7161e06145c541298252024a01ac0d10e7238dc1b78b5d091e142465d8d81032a0f842198ac9156e2abc08a81b1006a360c552868b007a2b140c2c35f07f900d671b836f16ba2adc6c08aaf0362034408a848f032a01140c28a9f006a2acc55e81e50b6d) (ReplayFast.packedGroup 6 0x1e0668d80848cbb197438b477986161de23bdc56b14290e7e10b839e8ef30c2447f47758ad6286a3b6c77112650fae1f58c5c859f0b3c205465186f2331411542a987aa32c20cfc19f0551125e1a88650859f151c1674187892e061a125c31104951a0629082470d011cfe185873f0ce50e5e2778c83072d0b7628682dc860f0a7c18340e581ca32aa3b5c709020a308a16ecb0b05b91d9e0758e288e570cec6ab46ef8e561bba3b1c3e506da32d20bec36f038505ce0be81728ebf206c42f82e3107d1cae39582e105ce21323a1c23b196200a2358c7430d6107b65648336830307b40c047598216045c61546db975e314a348c50307bd0e5e1858690802312ec0088cd3072e07740ec86da8ea31d4444b475587a60f8205dc0bb02b10d0629283408ea320e4184884a8de7232c1738950814702c40514653895e1bca160c5470ca50afe16082be8e93347429b474783b200a237fc0b10dfd18ee1bc863b1c111c5e49f871714050afe15f837a8e87091c12289408e7f320c27746f3894e14e236ac9ff061624ea2ecc5d91c4e1bca285cc090422309a17ec61306a900de01b82fd195d0c1e4a782a2847b0c1c28541bf837e08f2049c0b701251aa636a86a8855b06cc156419583560652384c10d0e1112060e48480835306a46e44651899219420d2c44f034917865fb81e71849126e25d849b072d049603981248b4f0d843944181838a06020c3c5e11616376a0c0c181030d09562d38d26828f051c12a473b89ba353a38ac2f902bd1bbe41287ef05ca2062181c3790cd9051e05c8714828b05140a34099813205220a2c14501360c0a102c4bb03b208122e9c1e71b3516de234837a84eb174c2db873b18cd09a61348c96825304a4366417181fe31d40b88c988303060413a42779ae604d43774181830209da39dc21718b51cce0678e028e6307ec3e64655839a19522e9c5d30b6d00462458cbc801f004400781388937122c24d434386860092396c4a1093e288a395c7f305c61ffa381c14503f2051a320c01f0e05143e14386410a1d1c9e0108dde8e07008c09c46ff80e6028a37dc03d0df50b4e17682d3028d1bee020803f18651b2602381bf06f519d63678d2117f5195602186c884ab095460780af17f912fe26e823684c7041c2c14015802a098a18fcbb30a6d0ace1b686fe84ab02d40588bf4802b005417e80ed0296026c0768cbb07ca0f546ab424d8ef615ac3c04015849a03b4659872705660b0465d83d707ca0dbc6a68e1b0a6a073c22c87030df61bfc1778145023e005412a8425063e217c25f84a109c2201c33b8675199217fc32a86631055195642489c50cfa271a12ac11f05be0f3412a8d590ef6158212ac56b0f02246c32a8a1f13a215840eb8307140a0b32126c0ed05ee0af46428277049a0952381ccbb01da0f9439587270e060af42128807043e1fd2395c2fd0296026c6ac47038e4e0af470d84dd0df60bf438140158472108c00a81388dff030c37f472781da2ecc29d4105821a041238fc3931aad1c6e08d828f01f9024e0f380928e2b02cc05b8bf28e2335641f243fd807a0ff2082c111020a30b2384c107022a3082381cb130ad638aa37fc00f08e91bee076814b19760f941ea85a88def044c6638d8e8de7176448d42a784220f12019c2a700651bbe66780288443091417082211bfa1d52374c07100de3032372c3c5073919ee0eb867a8db70d24014431f99da054418f410f8a1a0f7a005c10f04ba002a240c4811aad1b6608a86e284cf099c1e8850e8daf031427483710795057e032815e8d4f10ac12285470a3a13f412b447d88fa19b212cc01f04b11a2e34586a68dab091412389468abb1574245840c8d4f1a9c46646c9817a0dea360cd57004b00d4012429f808a011c14f4259803a09620e1c04703860dea35cc1130ea112fe26284c3097e248a11cc3bd07720dea031c06300d208e2353c89d061a22c2345c68b0d4d0a0e28d82828d6b148c46283270a751ac64a6824313151aa64c9824312a51a9e461830711491a2e1858309113518161a283cd07bd14e6467853911921a9c18887f88a73233c17d88eb119e1fe435383050d1623b418a88bd113e146c2678539115618142474539857a0bdc0768c7704ee141412682550a71060612681808d4f1a2c47686a711d215ac47582fb119d1a9e46786d70d4b0f241e38ac90d4714f427483348d2b06dc394468b884a1fe2343c0350a1d0b5e6aa863e84af116c49c413584ae04d416b467b898a15e2338cac915a1077e18c81de8a130c1c28446559a0633a44cd4653848a10ca298c5330a621a2a310c20f1abd18760f38d8a8c373854184830d11e517b605a80f088f710b41a8868688ef11ec23b8dfa8bb3261c47e83091209049606681248b7300b408680b90ae5160e05786f71c5d13be1858d148717149423385368697131c6e342ff843e088203cc0790065098e29b8503197508a62268c9483d7151411440ab86262312018c0ab03d60bfc131875f04ca0e2c3b380310e1232ec07685031b720f9429b82bf06950e2e1e8862515a20f7c0e7834b86960f0423740318a261d7c2a0842d0a3a0f3c3b680310c96195c2c182430e4e14a429b84590cfa0edc3b142638a82099420783770716187430d863909de0b7c2dc87090a260b8c17387470daa076c13187271982)) (q (ReplayFast.packedGroup 6 0x3c021851900361aac36f812308321b843788309081e1f32022c0450dfa1e74021801b0e72003c2b1804719fe1cf421f830d0fb2330c67b824d06821a6438e84930bfe0f6c2478756808b15ac00740438e721af400d82fb0e721ec437687390036048c3a7800f008601141858057023e056418a872f0a36091c277869d0d361a6467185ef0bfe1eac68487ad19ee1c3a02bc7390036048c3a781d7001e0c2c20c87a908461e541bc84f30cca0b3439782df05c627ec38740358092004c22980350f61006e02b83c10776003c02c804900b61d943b0837505aa1da428c801b08a602ac3b9401b80ae0f04076801b00ba32d216ac3e70fd1015e2f18056849b01240238cf880af015c3bb40ab892e116429b83b10a79015e0078563049900d63ed87a0801f0e3c00784250d65003e202800f0782105c46280ab19e2109418289e50f8e107421086cb0d761c4c355400f93ca148c212854b00ba13240078d6506260bb42498491066600d416a400f80b2015c02d805d082e003a264c42113ca10742128405082e344c57286cb0d761b1435f86ab0d8e1af435784a106f219b2202c4b300ae017421084b707950e3e39c87b3071e1f042f187eb080a1f9c250824d002a33fc39187450a261f7c26483b70f4a10a41bc84c302461d7417187d50fc61c1226cc42d08fa1612264c3cf0a8a015c02e879107961c1c1cc863d0f121362202c3cf00920eec1e084530f4a1e443f08379081e0d4426482d70809178e02480470036016c02e8ceb0966178c24285fb1b650e3e02e805900b6015c20c838e8fbf091c121875d18f21c8a3dcc7b906a21e5a3a6c30b0eca1aec091874c8bbb0c2c3ef429f8d8a177414f47e980261da2389c6af0e261af23e3c42b085a1f1a389c6b703ae134454f86030c7e342438387128fc710ac23f47df8eb61ab609186ca853f1ab415b829e89b3012402387a50fc2136467c43db85da0f6c2148123862204b409147dd825a10a23edc3510fb91f5e4c688948ebf0d946f6470b89860dd41ce42ef85de1d7a1cfc1d7073d1996123851b072d147e17c809b1bba03ac07483bf0a3d07ae5df81ea8aa312dc64083d10a92036a135c26b0f7509c61388618853f0a7c35644f584fe11ae0838d22870b04541b2872883870dc40e1407d80fa3512179c3a715cd0bc60138d7e83b70bc40ed8665173a071404d8c910ac10bbe17789610e160bcc281842512c615ac29d895f078214dc1e48d5908d6121c1f242f385e610944b142f38832256c177896107be0d142b5895f0782107c4aa8959070a32e438342ef884a258c259895f0abe229c252855108ae12dc16f82ef12ba255421189490856255c0ea84f5061623d2177c2f305de258228fc2270021004e1e0801307a2320406dc41f01b5132e28f84ca8bbb10fc3554035892a14dc01a8bce8427084c70b44cb899606342ee406380c6275a3c7c523065614ea393c3a71b6d0d5e20b8727083a0d5a3c2c5410f1d097e173825e873f14741cf4623862a0adc17c833088ff151c23f452b85e6115a0ceca07033a0bec51d419d90ca281c2128a3d0832108c51b8a3106f2133429589d505da11c409683110cd632244b2899d123a235c173851b061a15945e6819c8a57109451e862319fe109451e8423146213343c2899d0a360c242b286990bfe31ec29588d68c4715ac51c4471825a092a223c3d10d0d0e7e1a8842d0a8e0f3c1bc8019088e3574311839f08e108b615e822c831f08440c785971c5d15e626185788fa7246448d856b122d1d1e2b5891483bb07743a3439187220e3424e46a5982e2742295c2f903db1a941dd83c9078e14ac0f6466d83ae19b23e8c56b13b91be631e86f88f171e2c19b47cd879e322a3e5c07d1b5d14ae36b852a85eb147424b422d845a0bd2272c32b065a0b5201ac03509c91dae01a876a852b00d414a47c9806a354a0c0c03503010a6e01a829a8e6300d439847c5806a3522019c0350065099e01a826680f300d403c47c3806a34f2296c0350a590e8601a83a0810700d40414473806a11ca3ddc0351b990e9601a83a481bb00d406e43ef806a0fba0abc03502ad0d6e01a835a8f6b00d46b04679806a19e2069c03501a5127601a849c8f5f075c3e947ab92f6063422c84a905051e9e2b5888486730ce41aa452b865614f20b8c52b09ae05c23d1c86110ba15ac42f43ff8c920ffa06dc0350a4e2b4406d879f83420fd23c0cb1f108d1cd60eb81d30fe504de6b98136833b067434c46dd913221dc43f8813107610fc44846a7941a282c2b58a088cbb13a43c04287850e1cd2287c1c10a1d001601f800486b300ac1ac44798a2a1a9a23bc47908ed18860d5862087fb0d7c1fe400b8366002a17ec2fd0ae5139e7168732845f08bc32e86dc89cb1394273479b9072386442542a382260a8a3ccc18304010a8e08481171859067e0cf82a28bc712dc63e42779022223c0b0884a826f09dc09b8028832b06ac10881950322172c2f1470987a20fd2082c70902091dae0f981ff09390416082876b0216307a3acc1e702f118ae08a87588b6f119c2db417f839205fa1f5c50d079a0d4428e862b19920faa2fec4a50f31088611085fc8f271e4c517476d93e21db44da44378a4210da3ccc1d30cd911f61a8847c8f27246418689988f1f12bc346478b889614f2110c3050441) (ReplayFast.packedGroup 6 0xbc13280a515fa2dfc226802704d635fa068c04101720024168842f085a33742b985b50c260d541f387331bc62bf2052c02b0e3e2aea050c33b075234cc052400183560002032c091175a2d5c05c800905a22a4c029835f17a60cec1d48d33014a2e6c0508064814b347c227816f09121272032c431085a034200ec091175a2d5c05c82d1086210b40308065034e00740528bdb03862e6c0b185af0b8e03460c8820f04222f340a98ae2814b069c05c82d106ca00045cd81c1178610f4248400181720b44218842d00022b8c0a98bcd041e0644050c5cd02c5000601f8431085a08440c885c70b9615cc2ca8001014100760d3806500c22d5c1b68091175a0024218842f0d4203e41748b3b003a031c57e8129005a2f0c0688ad717b62e6c1b2803f014a16e457180730ad904a657e801d085a10ac0948bdb0392070c5bf8b9b04ba339c10880a515c504a657e8b3b092219842cd8dc481232d5c5eb800901221ccc57e82d103020e0c1c98abb016a04a20c0c0fb178602440c040e78366125c69880e683030b44217842d05e62f4c1af84010c6e18bc323861309220d4c5ed83990dad024607d8bc301222f5a07dc1cb032d02461b680c107ce02440c0836517b6017407b80fa83030b441fc40fb85562bf41688a9300a60d7c5e9833b075234cc07d8b7f092e16f42d88df108e62b8a07dc33b0752355c1c6818081230f9c16886370c5e18cc32386130b6612445ed8453085e10b40488355016a2f4c55d833b0e3d03061f380c505a20464151805d17862f6c5eb836507fe124205ec4910c6a368a048cbd700172d5c16886e280130b440058b9b0012046c1468bcd01222f4407d81a7035e06ac5ed8bad00b202f40608b5715c62aec10b8582832f0db4062853e81f700240cb81c704f210c4216800b1736064c2e385af01f62bf40488bd106da14fc5ab80c31bde2aea0cbc279086210b40058b9b032617242de809117a2002408d8bd708562dfc0d481e3032e0d945ed805d039e2eb415981e71575065e13c8431085a002c5cd81930856002407d85d10cce173c57e802d01222f4408d803f05a215f405680d108c22f6a07dc09117a20024149828915261eea048c009051a2f3408d800b17362f5c13c8431085e10b4215836301222bf406782ad035e06ac5ed8bad068e183c30585cf0c26065c10b8ae30caa0dac5e9835507ce055407d409197ae0d8c004828d179a002c5cd827905a210c421684950c1e18442e785a10326065c0d58217175a2b8c05e8bd9090d00260058b9b17ae09e4218842d178606b40c985c90c1a002414e8bd080132f0c0058b9b035a09e4218842d032617242de81cd15fa125c5bf8d0717ae1744333849117b6166c37a82d11ab635fc0f180271aae0e0c04d80e3157600240484497886210ac12e817a839b2f5c5e18279086210b40058b9b035a064c2e8866709222f6c2e385af02320ab45e88b5705a21dbc0b28bad015a073402c42ad84f210c4216800b1736064c2e4860d17ae0a76217842b052f0d8c1a3400b97ae0a3c5e1842b085e0a5c14e8a9300161eec5e88363068e183c323849117b618342d8811905a22d5c0e180ad02b5002e1478bc317ae09e457e8d07001617d4330849117b6383c1568b7e892310b421581bb06ca1182005cafd178610ac2cd85bd0016124224ac42f08560d1a248ccaf16fd121e69c8b3a88a701340ad42d196ae04545eb41379baa0c2c27b84ed09e213e41684135826a04da202c54506f215e2006c00d1b190f6e52782fb14190e6e38883e0845b0af417b80ed81da125464241998332244c17d89048333066448a83db045a23cc2898905100a066424389151216146422989090782241c20c890d163e0f3c20782e71916336444e422d920a0bdc2028911045a0e6a243c41f1009114e0cc891507760f6a202c1990e8d0f6e2b58910833310944024173833205ca1ecc521048e13f21d8cde10291034e06980dd02850e6e15e878a86330c645c2438f88ca36921bfc2e10e7d0dee2928341847614ea165c2470595003e007851e83b7003c0ed41ed801e07b20eec00f03b90b760078670826f003c09b42d5801e16da15fc00f0cb90ae600782dc8547003c25a429f801e1d0a126c00f0e9108fe00782be8023003c0084187801e061a11cc00f0471034600780d08477003c36141df801e077a113c00f047d01ae007806a83ef003c2434123801e1582055c00f12690216007837e80bb003c042405b801e2c5a02cc00f07b1015e00782268093003c15c4047801e08ea022c00f194500a600780288087003c1bd4035801e2b2200dc2a30c56313a007c043006a006c1dd800f0ad61b1a021c423003500d600d84230bc61b2a00dc5e30036003c022870103ee1ab42f180350fca010c3d0800f00361774661869d0eb6075c36585e30f42003c2a184190f7e0de466d87ce806b010c2f187a1001e006c2ee8cc30d3a189c1e0878d06ea00d41cd4045808a0f0400780430a32011c37586bb0f06133c3a684190aca2f843cb4047808a0f0400780430a32006c02386b70dce048c20c874b0f0e13bc1bc8699070217fc6b6848f023e321c38640478036011400780430a3201242298cff008e015c66184ef060a0c3414f81230e49015e1ba800f099a010c34e86990c4e0e041cd870706a21ee420c86c4808f)))) (q (q (q (ReplayFast.packedGroup 6 0x31c04e8ab9158e06ec248865f0c26171c1aa801d07ce2a8c08c87330d9209e40c98ab0813b032c1b08041018a00ac05a809d0192037c0d781b5173203645bd40df80820d84064843101a200cc1f38b1b02321ccc36482790ea62e6204ec0b500560274065c113022a2f22063c0c7155200ac0658b67022e2d4a065c0cb013b02745e440cb86c201045a980c9837635f424840c7955202bc5b38361085e10b45a98ad50922197c3098355003a0f9c58481551bb102ce1b0804115822f145f4802b0376045c248866700aa02d45b040a3818a10c409e826f05460cb40e58c4906da0da45f4827915822fac59f8be700562d8405a811501e21d4c591828f174500b60168afe813b06ec020842d08560d8406f40798b7a1b32019c03d07d20342016c02d00662c041db8cb315cd00ce0168aa115e201e40198afb176601b2019c613016a0e0c1b68033160a027405f8acd1b5a2c0c37a81150d9902760e7853f15da2c0c03fc35f003901e61c185af0b0e08cc6d68aef159a02fc5598bd915d900ce1b0804106da184c2e3807f15f206e4218842d00662bcc1368079195e02fc57b8acd012708440c8407f81f62c0c00e8aec80f309b40e38d690086078c0818688806710c4215803280db0aac29d403383ce05e42df858b012500b6550802d15f200cc36b807f160a2c04020836100562bc405a806d15f603ec5818aed020a01961f4806480db044c0dd872880672a840168af9150e0e6457883a707460ebc1d68b01159a1cc40378033065a028c57d4033818a089c5828237046a13740d38032805b00ac1b680b7005a2c140368079013a01fc58040a38226028a04ec1b9013a0f2c1cc84df006502761b08041085a10ac26e845f0cce015408180ab038e2bec0898af080f300b40368b05037202dc01580bf15e22b3401d806f00fe2c041b080790d72162c2ca8afb011609b40f18619076a2bda03fc33b0ec501e65788017022a2c0a036cb05037202dc218842b15e6079c0bc85bf0b1601e405f806c80f310c42158af302f2171433385bb0c262c1421681a116020d8407b845f073201d626e830080db38c45664033885a10ac1b080f7196e117a016cd57067e0f82004c001001200b4061839306da00cc0ff83fa806705041c9803301860db41fd4033950e01b456681f903fa2be40198b0280db030c1c9806d00ea0e94054406d892607cc03c4033816600ec061839306da10c42158af3036200cc0bc81e307f500ce579802f072616f46bd833b16020d7c57881150af500b60a08afe801b00f4218842f024a01cc2d64009800200240808be907ce00b4218842f0222031c09f8b3f0196039c04e8be700662e8c01f800d00da01cc6a28ae8806702745f383690222032c071859d0c922a5c1f3802d018610c4217856917d60d942488bc5038214fc64d8b2308a200f45b0800d019201b403983a7176a00cc03f8ae8819306e405c80c8813b032c088802d086210bc02083e9001a2c8c039809d15d1039e088813f167e032c071859d0c9216642e3822504f2046c5d1810d178a039c2488b8717d605a40bf825b08962ed40db859e823710c42168193035606bc5da844b17d5043613c828f1b222c8a063c431085a10ac0f181f903fa2ed45c381b101ce05e45e285bb0b82171c2ce8d4301c62c8c063811b0e3603f469f8ba2820316a419f80e107c10026000800902022d8409f8185167d04061c98101004235ea080c393027e11d40fc81fd021a04045a0410d83c610c4217842d0856013c028810d168e05e42dd81a10c260d545b141018196078c071859d0b3617042d8810116ee1dbc5a34101886210ac0bc81b1177501ee0d88178801300040048b61027e2cfc06583ed009a32a2004c39306da000407080c30f6e0024080834f075a01ea080c0c300020e4c3db8bb306da01ec271853680f71dac1fd400987260db419e8cb480032f5c0008b1d001201ec2ba8afc81ef10bc216836106a503062d78dce80f701ec5eb40a5818a0a8a03dc00905a201ec55d8b57016a05742d980918c660fda03dc00900022c7409d8b3b00f62d5a004c3e7001101ee079804d025501961af83f3003900260048bd100022c741f482f317a50076217842d07d20d52004cbd7085610bc00482968017137c22f400997ae183431882d10e41001e03880cd0ad90006003800916760534571800117a22f5c1b18b5705a2125430685b11be100260008bd117ae0d8c5ab800915fa12541ca807a801300045e88bd706c60024217842d08561ccc1f3800b17a60ce430a860d068d002e004873316ae002c05c8bad06d20302005c0090e660f9c0008bd117ae0d8c005400796ae2f5c00482e915fa00045e882d106c6125430686110c6216841fc807b07ce040459d400197ae0db40488bad00120b445ab80b9003a019400082e915fa029408d8bc3036e03dc1c9812917a6001c1b2872b17b504a605c804106be1a5207bc36d003a0194000800905d2052a068c42f085a0d7c17e40a580120ba402186a10186050a032c02d00562bf455d81190186010a000c00117b60d940488bad037200745ab80b906da03445e9833b00ca03dc02180bf15c600ec1c2406585a2369c39b8ae280032d5c0488bad00122a4c0328001173602845e980a501a206dc0d88bc316fe046c11482670f890296549842d005a) (ReplayFast.packedGroup 6 0x362c09e8b06803b02d40158113086210ac08c805d02fa02fc00e813d0066079c0bc85bf0b16362c020ce3115a500ce56f803b0b461ca42d7835f0b222edc33a833b073234d200ec11902fa02fc02e80c716ee2b640378a8d016a00ac0898ab7042616cc5c18aaf053202845c4401b836600cc586811900b9002e00581b3035a00740638b8c8017002c5d380c7016a10c42158b29171a046402e817d177602fc0f38aeb02f201bc69d400b886210b41ee8b29023201745dd813d168201c4005801b0392356c02c81e3017e0654575401b97762a6400d8b8d00fa079c3108be280172a6405a825b04e61bdc00d807d17c5000e00b804b0006010405a800b027a2cd40688606803b06cc0db8b73172609cc0fa8d5a8017005c0018041003a042406380510066002c05a815d0b6216f409e84310856030459b4051818a13a40654033836606dc5bb401d818e000c020801d17c609f42f6813d1681007605a802b00a2184c003801d006617dc2d98dce809b113c56e401d81de0aac02981b3003a2a345998081171100ce0848033055e09e413e8a9501422f7a020c04b000604241558b4b018e2d1c0d9804d00be2d9c0208b4f09d2032c5ad827d01662a2c0778613000e2cbc040807f16c5020619d83a9014234cc0418531060d01060638b47086210ac020404d818e2d1c218842b00ba2d3c020c1e702f216ec00380bc80072aa4563804b1562031c55681b3005e2a0c08480c9156a031427480cb157e09f4001804d01622a7410581fb03de010404085bb1586184c00e40cb865206fa064ca83021202e40198003158609e405040c784e6383a001c42f085a031c561835f00660fa400180f4818f0cec227872681831d6459940bd827a2cba028c5af02120352025c04b0b8e17cc13f81ad02120aba020c4e9018a10c421581e303f607bc0fa8179155a2d1c546802b016a00cc5c4833b07420ea41c84017958200ac00b8bc500822ed402e810302322c8c5b080b500a22e8c0d6827f0096171c059c5f3055d014602e811916462fa408184e9178a03645c381b3006607945f3404b835a0142020cb61002e2f14025804116450146218842d19c9012e08c804b002e2f1404885af0b62171c37a80508123044c3b74051802e2f140db80b706e210c4216861d1b122e1c0f18273039218640218ba3017e06441088ae8802f0dc409e826f023a07dc0e78b3f00ba02b405f8b61176a2ba400b8b2300a216442c48bdd00ab0c9c33740518b5e168c5f44017820e002e00385af01a900160008009005a001400b8bb500162fa2025c13d167d010608980b7027a02bc59f400b96c22fac1b281b9158210b4215811500822f1409e826f167e002c5f581b9016e00ac33086670dea015430e803f170e32bc5d14041822a0d9456080b700560aac24880c90166038c330803f00762f9c08c86f517462ba41b480bf0756010c53481bd167e18745c3401780020024002801715962ad40dc8009085a10ac55484df009616cc304845c802f00040048005005a12a405e8041179204f41ee8b6715322fc45dd8b410f861ccc00b805100960f9c54c842f085a16bc2d886130dea0d546c5861d17da078c0488b8c802f06e405a8a99005605746c285b303c6079c00b8b8d17da02460e3826907dd010606383dd00822a6c5e08b6f0f8602dc08a815d0e6616cc1f3809080830f741b2804115222d3c3e180b50e660f9c36c404186ca0f74216842b0372010408a8a8b0f861ccc1f384610c6a0fda020c1b9016e0d941ee802b01822a2c3e1873307ce1604020803f16c62d2c14383ee818306e405b80c0818f2eac5e58b53016e032c0dc80c186ca10b4215843d08c102f605e802b018204f406f80b7018e2cb45848b0706ca06e408a8d850e52078c0f3803f161a09c458840c7816e00ac01e810b018e2cbc3af8b44818f042c01e80b7005610c42178071000e03342d7856f0b46031c5b740df969e2cdc58a80b50b46034600385ae818f0d940dc857a818300ac5d58bcb163618ac5a980b703720d942ac40bd97762ca45b380b7020e04f45a080af800e3682051c00701810276020835f0d7101f60a9829505d1006e218842d17762e3457581e70329001601680a3013a031c0028ab9017a2b1a002c07d00360d9408c80c5085a139c13c80af17ce2f1c5b1836d037602d43648005174902be062842d06d20fc4364804305e6069c5e28b61174602d4002407d80362fa45f6833b1925006e015801b17da2f1c5928b6306ca18ac01e80b50191006e01580d116122d9c5a9801b007a124406f865f015e001c56a807d165d023605a806f02ba16bc2d885910dea1b3c04683990706275a073c33b0756369c1f380f30f962ce2071cbc5164600f406f40d1816a032c0ae80d10b5e16cc00386091652124458d40df86ca0322068c0cb02ba16cc304813d167212445a040c7813a028c5658beb17e22f2c5f7811701be2dbc0638119165a05742d78007027a2d12003c03d005610c42178006818f2fc45b7833b022e0db406286c9175204f45a2815d0b5e089427a8c931659027605180c5013a2b2c5f58bf1179600ac1b6811701a2031c06fc0b516dd03460d981ad172203645d440c786be0104218842d0afa034401985cf07ce2cb408c87330d9209e40c98ba8813b028c0628431085e10b41b080b306da)) (q (ReplayFast.packedGroup 6 0x13601c885f09ba014442b8055081e214400a881b10be144c154865700a2215c2a287a3009a196c210852308b2214c20e8855079e19f442d84d719da00fc42c828b0856358c41540558c7200e426e805110ae1e8c21088530456107442a405387a214b201cc4b70abe1fd400a881b00a2215c2a88855079e115c295885905be0e6c41f80e108f2091401c885b08b23692028c417007a1e8c1e9845707c204f42ae404f804214f2026c3c108861e8a025c4b31c1900c60188a0e808b15ac4b14031942215ac509402187820e6c1e083c9078e012408e80ab15ae1b44018801306ba12cc03582a31b6608fc02d83bb0cb600841ef403d807a012c1e483c709d20a8c18f403d80960e3c01884b30782004c1e483c707760d7411f8049006a0e6c08e81f7008a093456b865b0d2200861a680210e661bec0d3811d058e1374054804d028204f40a3803d009e01540288c6b183630ec602805318c101566038c6d183a30f463180538422098a028c11514c1013e62b8c5507fa30ba01ec147009e014401e8bf707fa300201ec14700a2014c374803c80a730a41fe8c4c807b051c01e81e70bc20ff4622403d86c2088c045803d0b160ff430486db08c501465ff8c431896304462386e903ce0844111404f8df6013c1c28c031872316463485d31881013e1b08729020e045461a8bf91862302c61b844103ce059c0ca404d834e080c23a81470292013409987dc809b09542ec832118e631446378c71022a169a025c53b0a7a2ecc23680eb0155010e16182c5015501061a883e309a500fe07f8d2908a900f62858c28806700cc300401787821ad40f6400b8016005a01dc22f0e2d00ce2a38680805f151c33d401181360042016c1d902e5008e129802301ae067a015c2910a1d007628183ea80371514328401789d214f2005c2c5046202aa004c84f05c62262003c05d0a7900166b9829e80070024000802d000a0dc400b8003000e033c08c805d001600ec0178bab152204f413781f7039e36fc59b80bf00aa1eec0388adf17620a1c5dd8b93022a085c70b400b800e006c55c8b530232007457080bf00b207245bd800b0081007600e80b7086210b4037808b0b1616fc2e5802b16f6031c0198b98805710c4215807a803b078c0f3804b16f5006e1b8813d04de07dc0e780ad017e007402a801b167a2a9c5698b4100de0454109401b87ba006c02781b1035600ac0ad85af0b22162456c80c715b500ae13781cf00aa00f45cf401b84de0f74067811900560a3c00d81e0805700fc6bb82f91ab6010c0158ab100162dca021ca9d00162b6201fc43104f21f0c5428a83031e2a3a01ec26f019e36fc08c8287051e1a1c6bb8327152900ae218842d042206442cb8d98803b0f740678a8b0f862f5400dc41f0e65001e1b88431085e10ac00d803d003a00bc5a9813d03ee2cbc05f8aa900e2001c0668ad5005615c42dd85951b7a2d2c0638b4703621d62017cb53023a01745a7401d80360dc400e802f00772ad40528ab8805f02d4017813d023a01740518b36805f02d40838371175613a45e4808d15c2039c0328bc6803b10c421580b9003a00bc0d8803b03ce002c0bc85bf0b1600fc020c13d167100fe1b8813d03ee02fc020403b807a0dc4218842f157204f4137811d03ee2a9c05f80cd153a01cc2b785930b4a36f42c4846b15622afc13c83271ae9007600e8a8315722ab41378d7f02da14d43dd401d8172041c09e801d03c602bc59c8b3304de356a00ec13d06e2007459c8b33007609bc0fb8d7f0b9202fc01386f515a6355c1c1808e80770dc4218842d16722ccc0fb80c7017e2cd456980338356024a00ec0070b0e362a00dc37116362a8c09e826f023a07dc583805d017e2c2458a8acf00162c340638d5b1622078c153400b886210ac0d881e70b861872001c0170006002c584811900ba2d3c08c8431085606dc554801b04b62d9c05e8117003a2d1c0f381790b1a38ca00ec371086210b40e48d7f018e356c02180271696078c05f8d57007e0d6456a83831a6d006e216842b00362d1c1398d7f02da05ac4bc802707ba2a2c6ab868708920e4200dc0b7036e046406784310856079c0bd85bb0b7e171c2c5801b169605f405f8e3115a9006e0db8431085a064c0c8827904f6084407c8b5b02a62b52005c11300162a8c067811900ba2ad40db80b90066006c55880c702fa2ab405f802f153a00ec00e8591009a16cc2bf813d154e2b1c2c486ff06be2afc1cc8ac305320692026c11900ba024455a40338b8e00762d7876e803706dc218842d0326064413c827b042203e455f81531539002e0898431085a02d4005801b003a046402e8033172606b40ae85af0b66171c319819304f21ccc1f383f68067044c3b785af0b62171c37a85bd006604f459a8d850c3a08cc0f18b7307061202019c1b70232033c218842d0856064c0c8827904f6084407c804d1a0205e41c180331aae09cc178404d83c6079c019804b84e6356a019cb8302a62b6200ec00b02262c440d6801d162a06b4544802b022610c4216876f013a16bc59285c706760ea40c981911a6609ec1088b21159e02fc0ab401d816a10c4215844b03c601e40fa81791619006e00580b50056044c15580c7003600740198b1509d201740b285b3155e01345924033818e2c3400d84310856079c0bc85bf0b16) (ReplayFast.packedGroup 6 0x624447887d10ea062c115401d8aaa221442585411022223c43a887d03ae10b41bc814f0906208c00e87c880df01bc442415f8842029a037c40f10d101562b1805519da012c4628023014220e419a833305560b7c13b4023918a012c037842119da10740c988391b3e12f420b8023109620440518885111e21d443e814f194e208a0a7c2e30a2609141cf4023882e14bc0378ced083a057c0a780231a35057e20e852f0a963764381815f0535064e025806f19da108420b821d0146150413c879b10962044442888f10ea075c27583790aae176a037c52309aa0282025c4dd0096148c6768e1f0a6d012e6b88493082e137467684210a7a05841b8804b1c1a11bc1e581c900dd058629e83710d2d01de405880f101a019440440239bb2008c68c80770e2a0ad2025c425083a33b40508563009621243fd8133110621ec172852300aa005432d853b1042073c162851302462c7c433404b8842107467680a10326158c02581670fee2114172821f09d620c44e480548097108420e8ced0142012c0dd815c8097107421080a70a4633b40c9856300aa33a419a81a505560b0c16282b70346048c025827502c2154c3c081bc8327064c0cc880b0fda203c406880903aa129418141bb82a6059c09980b502b615141bc85fc8143148c21084250ac606ec0ed805501421b5c29b41bb884a06ec18982ed01420cc46b78de88377158c02a40c7818e262467f89c2818f06ec4ee80c70ad606fc1dd89d8837f06fc42481bb13ba274c063856b13b2004c0ce843f033106fe0dd89dd018e0e3c2b589d8837b031c3e881bb884a21020dcc2ed062213ec63241b793fa287a040c0fb048e044a014c029010100c60148030836b00a435341b380521f5a0d8c02905dd06be01486dc835b00a43e941ab80521e8a0d4c0290bc9069e0148792834b00a4377403b805200ea0cfc0290da905160148144833700a4396419780521d020cac0290c85064e0148ae4832300a438c418f8052288a0c2c0290f7906060148a7a82ff00a4469417d8052282a0bdc029133105e6014899082e700a44d9416f805226b20b6c029126105ae014891882d300a447c4167805221fa0b2c0291255058e01489e282bb00a443b415b8052204a0abc0291075055601489e882a700a4443414d805227ba0a5c02914bd051e0148980828700a451341418052240209fc029138104f6014884c826700a4448412f8052273a095c029142104a60148926824b00a449f411d8052299a08dc029142d04660148a02822f00a453f41158052298a089c029137904460148a76821b00a452b410b805224ea084c029145d041e0148a5a820b00a45404103805228aa080c02911e103ee01489fe81f300a452940f7805229c207ac02914d903ce014894481e300a44c240ef80522092075c02912dd039e014897481c700a44bf40df8052258206cc0291465035e0148a4a81ab00a449040d1805221aa067c029147d032e01489a2819300a44b440c78052276a062c029148d030601488d8817b00a445140b98052239205bc02911bd02d601487fe816700a444540b18052290a057c02913e902b60148a72801300a4004882680ff00a403f89cc81572e046ec8d06814b00a450e402d84a200b2051c029112902861898434813b00a400987a2812700a431640918f4e2222047c03d134100164598005007a22fa046c45905e9001601488c1011a001420b88ba800b00a421280911172023c460840f009622d468982ed026204bc1898004812300a404788c1082622ec20788b511660f0c1df82dc811f00a4460808f118602442b588be812322cc04883bb116d024604888bb011e230c009800b117214641e78c8b060a10d4345409188321fc2047c4250fe102362b588c2811700a43528a2e810f04c416d406b80522262030c73302b1016e0e28d408097105c17d883b19e220a440b8513002e20e4210824505c6200c419882f098a2c7c1cf882d06f620da015c533088d00a670d854905f612dc22b84b319d60e6c242848b091a12e402d813d01d205040258d69005214dc2c7808b00c100a61b885351aee01ac5e780bf0336021c014804719e600ac07f404b896e0bec259853b0a7a14941b8804b0796022e211803880b7047402d8aa480d314ec29e8d110d21018603480610795020e26184c1142502060408a1f0ad62872040ca6f0eea29b203fc9d10ad6273a03ec66319de35b203dc9df1b2a095a03cc3e502960e4c1c3407386f20f3c26c4071885612941b3848309be191449c406f81361042032c37906a20b5c6b6405f80ca26a402f8013136d019602f89b7096620d420c89af079e10944dd851900be26dc21189a713722654032899f081e322c182800b00860cd2032c05f078226da02fc05f1376109441a405f932a15ac17d89b880bb017429b405b8c2e0166292853a807300e401e885c80ab00e442e8861009b0084221403989ba00e43d1805110ae015442a842110a60de401c885f09421514026822b00b218fc676847d10b5013632d8443039e1164026864b0072217c250805110ae103c2a9885110b210e41a283e5023a048a02cc05110ae015442a842110a60de432d8443039e1164291804d0c9600e442f84a10a8a08ac31f847d10b6135c42c851108720d141ef83e507aa00fc145876680ab00e426e841d0f45))) (q (q (ReplayFast.packedGroup 6 0x1594314869d0d32027c4fc8785070217fc27b840b18f6047c4f983110572056439983e08083014467f84d106f2013c53289bf008208b453e898306f6144c1738b1f1499000667f84d1009e12bc0f1805106f220e40408897003a110c678814f064e212c02a80008103014403983990806158c2144073883e107400c852706820272036c653009d0146036805100e6021401c405180a2105c036405180e601b4040805104f2013c3a8808d10fa225c42584150eaa14841238e0502ba03842b2869d0d36338c2f480a305560af40498822814714ec29e852508b219f444740938a260b8c130408d835601ce20c806d809e221403682df143601cc4f682e312e60af40764073809e286c046807312e502362388a1a80db2214212805114de01b4186892e80db00a4036888513da0c4409682ed187e314409385ab1c6901b6028808114ba14840468a6f012608b40368972812700a4046c4251109020620e84130a4e29bc1e8805104f2013c3ba862515a2107c1a080650f6e3204174879e80a301444d88cff00a226c4014801d063a2212028c41900a2106467f883880e70b9c27d88e280db1cfc497406b866e001c19840558de60b8c17288ac809f028c20f81030146045403681050a3201540c4810b00d6044c18a866b01f6067c27786850d3208742ff804f023e1ebc0558146809f04540358113062a01b40828519021601540c4866b01f6086c04f8685043a013c0ac406d80d601b4089405580d6044c02a810500db0c5c00e405580d6044c03682f700a901b60a3810b00d6044c08a811100da03ec33580a280db146427782450d3a1a6c1cb82c1023e0f3c07a837d081a0dcc06b406b814601ac212810480d701ac051812d022a01cc07a83cf0a86148408584cf061a159434d8103049629540a3824100d901ce20c80a280d709e403580fb020a0c242a38081014604542908103045a051c20c80f508460f3c0868cc30d3601b6219811080d71094051405986ee0de451a400b8a3205ba003c32900160cac003878a80171e3c00b802500160c3c1958305043a14f422c806b0ad620e4408851b099e159434e8ce312f60164447406b912e20f440a84a1098a138433b8cc912f60164449400b8f1e33fc192400780160ca41958423000e05446eb806680af1474039404f851e0cd2000c00108fd013605b88c705c622a201fc155016e0b840754021835204ba00bc039007e00843c582ed00421a8c67f8017064900fe0058021163100960268ad1007e009403582b700da055a026c03f060a013402786a302c20cd2027c2c3058a008405180250472002201fc03f19fe055a01fc02500d6013409984c704f200fc29e845915a2059c1a5869d19c6024c222403f809a04cc15582bd01de090c01f845919be056a01fc2bd01de090c1558279004a01ac02681330a2e013c051803f0d3617bc0498282809b149429b8cf701de1494012806b08b2119423380a30166127c28a804d1a1a055c28d808d007e1a7433f8939087602d40ba853b05d60b1401a805701860802046c04d1a1a055c012806b00db0c340ad404d99fe33dc077813d048a02cc28a84650146127c22c802500d6150c0ab851b061200fc34e869b0cfe10cc3028438807f13042b240258a96148c01c841d02ce33c4077806d0266135c2808d6502ae04f40598547007e180421b83cd079e05c401281530a6e109c694403f809a00fc01c806d0266135c0d985011aca04f40ab821d0a46056c3318771023e0b7c19b8537058a0b5404b814880db0134051803f007233c407784df043a148c0ad808d02ae090c00e830500da337a046c317139100fe29185370072116402680a30a46056c262854b003a053c210841d060a0c5c09e8cf10886059c0ab819103ae0aac26585210be204cc0c4856701fe0d0c01f407b9c161a742774019883a06ac67f8527190232cc27381a10e1100260ae800902ce01ac00c80d100f60dd4251854309ba06ac67f8157011a14dc29e85050a4a04cc23d847d03a21a746618305061204f42728434811b06ac67f815d01a20dd40b3845905ea04cc29284290a9a0f4c64f80850d8101ee1ba84dd035633dc15e8133011a14f200cc019001213740d58d0319ee06ba025c1d500950066004806b02ce14642a184dd02ba03bc0d58cff06f6055c0998243085a02cc28a89df0cb2193400c86051a9500262b580039102000c26e815d002a209c0d5800f06f62004449807b1119000e250815f0ad621b400a88270a260054413815d06ea130c26e81ab19fe20f41218429193e02143aa8345109e0024070800308fe062c2f58261055614ec29e852508b20bd4449418b86ea130c30f862709621b94140415f8ad622020aec15d02be21e42b5803d10e9057e00e815f062e00e20afc15f10ea005c01c415f905e057c20e886f02ba00e46b2841719e220244218871103a0b8c289823d163e21cc1bd886282bf159c00e414f8626007206dccff007102ae158832e80cb32cc64083d106de07dc1e180da80ab092429482b705421b4c05582a480970c2468b8cbe80471e3c00ec4250096015429784d50146015420b852f09aa012c44280550a5e33b400e84d51b3e012c20e8421023e12f443a888f00ca21f200ec421083a33b402580551b3e14bc26a841702be0c6c01184bd0a960074442881104ea) (ReplayFast.packedGroup 6 0x47c08c841901ee107c09f811d06ee01f409240318006009c0008031006e107c399842307c2019c1eb80fc806f004c20c80f706ee108c0838037006a030c05f803982920c9c0ac4035806a01d43488d46806f107c29d853d023a149422c82f5022d00c60018108804f000c67f8108804b10c42178b4302422daa009c013004a000c1ed4025807a00040098003141a00940638541094208b44b582e30a2610640098a41083e06741e78025018e08b44b5824519fe26942118521146a016402b82cf1492047c6d2838b08b201bc522814904420be446d4025825a0c4420f806c8027004c2b5803c80470adc00d4013800205f401180130c46032a011c01f033a008c06385190026032c060817d01aa0dfc4e580c88047004c0658d0d02f9007e20f8000802709e4065817d0046004c26086690d3617bc06a80cb02fa08b406480130982008c28d8543003e0064067802505560b0c1628df70472036433480b106f21a7466d82150c51009622c801b00d6030416f8df50161007e254822d0192008c28d8df7031a3694062401382fa032c0218013003601ac0ce80c1003e014406c4023800e0c24063401f85be0bb402580c680370be40354007860a342c16282c3060a007c21a801b000e048c031401f8086018200ec2ab00d1001e00382f9195a01ac28282c500b9006620c800080230b8c0d840098012006400782bf0a6d002600c8009001e12ec00e8537071611a400f803703e2060c6a080270022152c029835b19f9007e0ed800f0136126c20883490932077407480dd0289007604d801d0936104410280950692077402380e907c1007600c853706e21cea00cc5250a4613fc1db8bb305521a4407481dd00aa0e42004c00f0012004602280de80130aa4291854b03b6026c25d814901a600440ee8209040e016c00f8679084a04e2001c4250003002400080390006007418b841d060a008c0a7854b004a148c2108cf102ba029c0d28417098614ec1a08d47064e01bc1d88149003e096408f803101ca1a1c67e83cd00ee1cd44f5855300320de420382cd018d00660008003084205742618039003a148c29d83271a8e0d040378149023e0c5c20e8417029e0ec400f80e5006233f403b8cf1004a207c4198847047a220a004c0390006008c0a78cf1082e0be403582c3001219043cc800100061084004803905f204ec0394009800200e400182f900d60b1416181230842148c0a48d4700dd000e00080030082104c0044003804a00042b580390032213c032801b0005019601280010ad60064427854f15a20194312401981b600e403c852719660f4456882e900320fd203cc001004a15ac03c882705c6144c4408003163e0edc4364079845a00e2012c0250071002620a8008802f13740504001802e0002031c4dd00c5010626e804080531374014407389ba01e201ec03d0001010e02180008027004c000406789ba019a037c4dd069d0186351800080ab137426d405187760002027c03d00a204b402a866b14aa0bb402782d9083e108c036809905a602a4030406d85da0b6452a866b172e0b4c0a487330175015605081ac80a3028418881ac809f04c466740418122054a006c0cd001900c621283568033320411d81a0800301b402080010062013c0408018809f01cc0208001009e0144116805500da2964528896d0a320b8c39f892480db108c00c40558032000421189e080a300642118041000200c2020c425003300040ae842103560064425800102ba006e17683bd077200d40354019912e00040ae80510806013c16481ab01b620e43a8851b048e0064434806f083621f41e787070aee1a7c11686691046144c23b401980020edc0ae40018002006401c40018032000420f8425003623440ed8a2d00fe01441bc804f0ef6288428c842b094e01ec48b401b80020064212841f00a20de402788d1036a12b42078a2d099a1dec1e785190e0e1a0c645863f060a189c5c2839d00fe0c2c1e2401980020064040841f0036014402780411196279c00783cf0a32031c207819919160c3467f898e8083006c028804f00822284007891f1252103c1e78519191633fc3bc4041899a01441bc804f0a82075c185804100da23741e78519198618ec34c811f00aa37aa020c1d7099a01441bc804f001e0be402084ad081e04dc08f814901120e22020c30b00a2013c0ce83cf0a32330c31d8699023e17fc643848f12cd006e21288ef084a014402784fb001e280452684ad081e24f426881d70082006c0424041885629e200cc00100a20de4201804f0ffa010442580191022225c0eb841d003a21f41828317107201f408f800f10d201bc64384ad0956208a00cc56300021ff41cc805108060062020c0010ffa0e640288403029e00660078019085100060208001122d010600080411022107c4944085883e2992020c00100822044212893c80830004020881080ab321c02a40418082020652a81b90a0a14da020c1e3009e08b402a804100960662020ccff11fd0006039804f00020104040877b000201040408051009e12bc1bc85410a320214346807b0d3a273466181df061a265a042c42b144102062128a2c808300e4000c07300a2013c67f8001084a010404089ab0a3208b44a1851305ce0dfc58f898f011e0c4417682a902690206268804f00a20de42a0851b061a)) (q (ReplayFast.packedGroup 5 0x65401c8164802f002400384230982005420f80810016159434d86990bfe00ec00b80eb02aa19cc33282df0042047c0358149001e01ba00bc4c108460054004841f0102002c2b2869b0d3a00ec34c838119c6177c2a183cf0072005a037c0970069005e00b81d703220864056843301c5005e00b884880730f3c004852507160dec29d806f1b76004c1cd80bf06ee139c205811f007100ee079816f02f20f3c160805e8017146c0054007800e00ea001c003036d01ce001876c8077000c01d407180061a2a036c0030d5101a6001861a80cf000c0cb406580062332031c00303010186001894680bb000c481405b80060c9202cc0031259015e001897080ab000c47d4053800627c2028c00312ed013e0018932809b000c08e404b80060462024c003022d011e0018100808b000c07b4043800603c2020c00312a500fe00188a4806f000c473403180062382017c00313ed00b600189368057000c5354029800625f2012c00314e9008601f804d05ce0b944a54017815e277c0b14011809e0662004c019000600a400480110062000c4e84011802e00440108541004a020c0188a1306f2076c46a801512c60b9c48d8dff03a60d9c512401d885615046b182430c96179c00e825e8013000c010856b000200440158a250856005400482450042144c0128a130942150420f8a1907860efc1e7805714523694292845905aa14ec4878049068a266c1ec84388057009404182c9006223540458a1306f207540108541002a258c0388a24804b108c0004011800600842b580130032287c0088021081e235400a896319aa1a4c010840f11aa128448d84bf1bfe13140e981ea802300640098021094200ac0188a1f0efa1dfc4e8840f06ee005400889630a26156c3478639003e2864204811f004a00bc48d402b802a153c00c80370a52093c3da83190056021c023802d0a760aec11c8428806f00c44cd80130042006450f840f144a258c2a083230a1a043c66b81a1006e28641e784370df100de27385f8806315ac010c02100320292010c001003e046c1e780030212150c010817f094a005406f8423025600c40c7842b0a2a24e43258d63080a05ec0ea81df025d00860cd8037003e046c1e780030212146426080210aca1a7432784e108b20ecc0bd818f0d32000c084801f023614642a18abd002a037a010c003060a2e140104037884604ac0b5801f02360f3c00181090a3200dc08f812d004218ea01bc4df06f2007c08d82f5028614940018109006e1a746618021030e069a01bc3790006042426085430c4e0e741068cdb031d00c622c818f08b636940a140278002009c01880030026) (q (ReplayFast.packedGroup 4 0x12a001c003000e000400f804d079e00241648479004e0dec02440038002001c0314001800e005400085110a2600a2000c015000e00040048cff003e0084036800b00ce004400181d3001a0184020802900ae01a400982ca800714e400280650062000c009c42b079e00ca006c0150016001c000802100ce002467f80110942087c00b800d00be00bc20784eb00260dec01240178022087c0e98015000e002467f802100da002c03384a102ee37d44578459095100460038001002a002c2508009007e015447b802d19fe007c02e8059079e0072001c03f00e2384a000c0190016001c01b804f03a6087c0018001001208b400b806700a201cc30185d703d200aa001c0070002106400180091a1a141c0058007009e00dc029805105fe00aa006c02900be00bc284802c8017002417c80230042003c03582c5058608e401a8d6f018605240a8805a800f000400882c9001208b400384c10832107c2118cff0d6215ac0c280e7029603e40058173061219a4692869d0d361a6405c86270bde17fc007801b02da004c15587af09460dd43858285001a01ea008c56b00220086000801781020022008c00700320532003c0010ad6002467f84230012001c00b8141002204a428d80151c1205a434e86990c4e0e042ff8d51017a003c00985d5083e) (ReplayFast.packedGroup 1 0x1e8009045a0004003800300320112001c001000e010c0048003008e008400780268007000400380030042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17891 : (runProg 6 (evenMask 217) (s17891,get4 s17891 0) p17891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h80 h87 h106 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u112 (R u106 Z2280 106) 112) 124)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u111 := (R (R u112 (R (R (R Z2503 u80 80) u108 108) u110 110) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2506 u80 80) u108 108) u110 110) 112) u128 128)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s17891 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4920 u15 15),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1123,Z5583,Z1123,Z1123⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R Z6788 u80 80) u108 108),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,Z3593⟩,⟨⟨(R u65 Z214 65),(R Z5028 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1358,Z5871,Z1358,Z1358⟩,(R u53 Z2735 53),Z3837⟩,⟨⟨Z545,(R Z5220 u87 87),Z545,Z545⟩,⟨(R u78 Z1546 78),Z6141,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u121 Z2936 121),(R Z4248 u87 87)⟩,⟨⟨(R Z913 u114 114),Z5413,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u117 Z1917 117),Z6364,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3355,(R Z4468 u32 32)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4947 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1203 u32 32),(R (R Z5639 u32 32) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7048 u108 108),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3677⟩,⟨⟨(R Z302 u15 15),(R Z5069 u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1389,Z5957,Z1389,Z1389⟩,(R u53 Z2755 53),Z3886⟩,⟨⟨Z618,(R Z5256 u87 87),Z618,Z618⟩,⟨(R Z1601 u87 87),Z6197,(R Z1601 u87 87),(R Z1601 u87 87)⟩,(R u57 Z3015 57),Z4308⟩,⟨⟨Z967,Z5450,Z967,Z967⟩,⟨(R u104 Z2004 104),Z6416,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3420,Z4548⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4967 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1235,Z5686,Z1235,Z1235⟩,⟨Z2623,(R Z7378 u108 108),Z2623,Z2623⟩,Z3739⟩,⟨⟨(R u68 Z372 68),Z5100,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u124 Z1436 124),Z5997,(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u53 Z2808 53),(R (R Z4097 u15 15) u114 114)⟩,⟨⟨(R u78 Z695 78),Z5319,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1698 65),(R Z6273 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 (R u53 Z3110 53) 57),Z4364⟩,⟨⟨(R u68 Z1004 68),Z5508,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6485,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3493,Z4648⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4990 u15 15) u32 32),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1311,(R Z5805 u114 114),Z1311,Z1311⟩,⟨(R Z2690 u60 60),Z7616,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3794⟩,⟨⟨Z440,Z5164,Z440,Z440⟩,⟨Z1505,Z6057,Z1505,Z1505⟩,(R Z2882 u40 40),(R Z4200 u87 87)⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z5350 u32 32),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1828 4),(R Z6317 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z4424 u32 32)⟩,⟨⟨(R u117 Z1069 117),Z5538,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6576,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3546,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4926 u15 15) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1127,(R Z5594 u32 32),Z1127,Z1127⟩,⟨Z2320,(R Z6902 u80 80),Z2320,Z2320⟩,Z3620⟩,⟨⟨Z228,(R Z5035 u15 15),Z228,Z228⟩,⟨Z1370,Z5886,Z1370,Z1370⟩,(R u117 Z2739 117),Z3861⟩,⟨⟨(R u4 Z554 4),(R Z5224 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,(R Z6173 u80 80),Z1566,Z1566⟩,(R u121 Z2942 121),(R Z4261 u32 32)⟩,⟨⟨Z917,Z5419,Z917,Z917⟩,⟨(R Z1948 u40 40),Z6373,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3373,(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4952 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1221,(R Z5646 u32 32),Z1221,Z1221⟩,⟨(R u111 Z2453 111),(R Z7190 u80 80),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3686⟩,⟨⟨(R Z330 u87 87),Z5079,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1393,(R Z5969 u80 80),Z1393,Z1393⟩,(R u53 Z2759 53),Z3966⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5281 u87 87),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1634,(R Z6213 u108 108),Z1634,Z1634⟩,(R u124 (R u121 Z3029 121) 124),(R Z4320 u32 32)⟩,⟨⟨(R u4 Z973 4),(R Z5475 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u104 Z2009 104),Z6441,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3430,Z4592⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4974 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1265 121),Z5701,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2644,(R (R Z7418 u80 80) u108 108),Z2644,Z2644⟩,Z3763⟩,⟨⟨(R u1 Z389 1),(R Z5109 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z6010 u108 108),Z1447,Z1447⟩,(R u53 Z2818 53),(R Z4113 u15 15)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5327 u32 32),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u106 Z1743 106),(R Z6294 u80 80),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4372 u32 32)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5515 u32 32) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6513 u108 108),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3500,(R Z4677 u114 114)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4998 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1319,(R Z5826 u114 114),Z1319,Z1319⟩,⟨(R u124 Z2701 124),(R Z7668 u108 108),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3800⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5179 u114 114),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1527,Z6069,Z1527,Z1527⟩,(R u104 Z2904 104),(R Z4209 u87 87)⟩,⟨⟨(R u65 Z840 65),Z5361,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z6330 u80 80) u108 108),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R Z3259 u128 128),(R Z4436 u32 32)⟩,⟨⟨Z1098,Z5557,Z1098,Z1098⟩,⟨Z2198,(R Z6609 u108 108),Z2198,Z2198⟩,Z3566,Z4729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4933 u15 15) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,(R Z5606 u32 32),Z1135,Z1135⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6939 u80 80),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3641⟩,⟨⟨(R Z253 u14 14),(R Z5049 u15 15),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1376,Z5906,Z1376,Z1376⟩,(R u117 Z2744 117),Z3875⟩,⟨⟨(R u4 Z561 4),(R Z5231 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1582,Z6181,Z1582,Z1582⟩,(R u57 Z2951 57),Z4281⟩,⟨⟨Z940,Z5429,Z940,Z940⟩,⟨(R u104 Z1962 104),Z6393,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3382,Z4512⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4957 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1226,Z5654,Z1226,Z1226⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7210 u108 108),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3726⟩,⟨⟨(R u4 Z339 4),Z5088,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1421,Z5977,Z1421,Z1421⟩,(R u53 Z2763 53),(R (R Z4069 u15 15) u32 32)⟩,⟨⟨(R u78 Z633 78),(R Z5290 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6234 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z3040 121),Z4337⟩,⟨⟨(R u4 Z982 4),Z5484,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 Z2013 104),Z6457,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3470,Z4616⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4979 u15 15) u32 32),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1276 121),Z5721,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2658,(R Z7444 u80 80),Z2658,Z2658⟩,Z3780⟩,⟨⟨(R u65 Z418 65),(R Z5123 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1473,Z6036,Z1473,Z1473⟩,(R u53 Z2822 53),Z4128⟩,⟨⟨(R u111 Z747 111),Z5336,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1782,(R Z6302 u80 80),Z1782,Z1782⟩,Z3158,(R Z4398 u114 114)⟩,⟨⟨Z1023,(R Z5520 u32 32),Z1023,Z1023⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6537,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3506,(R Z4689 u114 114)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5004 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1328,Z5837,Z1328,Z1328⟩,⟨(R u53 Z2722 53),(R Z7736 u108 108),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3806⟩,⟨⟨(R Z514 u15 15),Z5192,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u78 Z1534 78),(R Z6109 u80 80),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u57 Z2920 57),(R Z4224 u87 87)⟩,⟨⟨(R u65 Z851 65),Z5389,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6342 u80 80),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,Z3321,(R (R Z4448 u32 32) u114 114)⟩,⟨⟨Z1107,Z5565,Z1107,Z1107⟩,⟨(R u111 Z2233 111),(R Z6681 u108 108),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3577,(R Z4906 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4938 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1151,(R Z5624 u32 32),Z1151,Z1151⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7005 u110 110),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3651⟩,⟨⟨(R u78 Z269 78),(R Z5056 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1384,(R Z5934 u108 108),Z1384,Z1384⟩,(R u117 Z2750 117),Z3882⟩,⟨⟨(R u68 Z574 68),(R (R Z5245 u32 32) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1591,Z6188,Z1591,Z1591⟩,(R u57 Z3011 57),(R Z4292 u114 114)⟩,⟨⟨Z945,(R Z5441 u32 32),Z945,Z945⟩,⟨Z1977,Z6405,Z1977,Z1977⟩,Z3412,(R Z4529 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4962 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1231 u87 87),Z5676,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2581,(R Z7273 u108 108),Z2581,Z2581⟩,Z3733⟩,⟨⟨(R u4 Z351 4),Z5093,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u124 Z1429 124),Z5985,(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u117 Z2788 117),(R Z4077 u15 15)⟩,⟨⟨Z651,(R Z5305 u87 87),Z651,Z651⟩,⟨(R u1 Z1663 1),Z6249,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u124 (R Z3100 u122 122) 124) u128 128),Z4352⟩,⟨⟨(R u4 Z989 4),(R Z5497 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6466,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3475,Z4632⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4985 u15 15) u32 32) u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1282,Z5749,Z1282,Z1282⟩,⟨Z2666,(R Z7547 u108 108),Z2666,Z2666⟩,Z3786⟩,⟨⟨(R u65 Z427 65),Z5136,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1497,Z6045,Z1497,Z1497⟩,(R u117 Z2844 117),Z4169⟩,⟨⟨(R Z752 u80 80),(R Z5343 u32 32),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1814,(R Z6310 u80 80),Z1814,Z1814⟩,(R u64 Z3174 64),Z4413⟩,⟨⟨(R u117 Z1056 117),Z5528,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2126 121),(R Z6552 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3534,Z4696⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5011 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1341,(R Z5859 u114 114),Z1341,Z1341⟩,(R u53 Z2727 53),Z3829⟩,⟨⟨Z540,(R Z5206 u87 87),Z540,Z540⟩,⟨(R u78 Z1540 78),Z6121,(R u78 Z1540 78),(R u78 Z1540 78)⟩,(R u57 Z2927 57),(R Z4236 u87 87)⟩,⟨⟨Z887,(R Z5403 u114 114),Z887,Z887⟩,⟨(R u53 Z1885 53),Z6354,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3341,(R Z4461 u32 32)⟩,⟨⟨Z1116,Z5577,Z1116,Z1116⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6759 u108 108),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3585,(R (R Z4915 u15 15) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4922 u15 15) u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1124,Z5586,Z1124,Z1124⟩,⟨Z2295,(R Z6864 u108 108),Z2295,Z2295⟩,Z3594⟩,⟨⟨(R u65 Z218 65),(R Z5031 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1363,Z5874,Z1363,Z1363⟩,(R u53 Z2736 53),Z3839⟩,⟨⟨Z546,(R Z5221 u87 87),Z546,Z546⟩,⟨Z1548,(R Z6149 u108 108),Z1548,Z1548⟩,(R u121 Z2937 121),(R Z4249 u87 87)⟩,⟨⟨(R Z914 u114 114),Z5414,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1924,Z6365,Z1924,Z1924⟩,Z3357,Z4472⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4948 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1205,(R (R Z5641 u32 32) u114 114),Z1205,Z1205⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7077 u80 80) u108 108),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3682⟩,⟨⟨(R Z303 u15 15),(R Z5071 u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1390,Z5961,Z1390,Z1390⟩,(R u53 Z2756 53),(R Z3906 u87 87)⟩,⟨⟨Z619,(R Z5263 u87 87),Z619,Z619⟩,⟨(R Z1604 u87 87),Z6201,(R Z1604 u87 87),(R Z1604 u87 87)⟩,(R u124 (R u121 Z3026 121) 124),Z4312⟩,⟨⟨(R Z968 u87 87),Z5452,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u111 (R u104 Z2005 104) 111),Z6417,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,Z3422,Z4549⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4968 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1239 57),(R Z5696 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2634,(R Z7404 u80 80),Z2634,Z2634⟩,Z3741⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z5101,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u124 Z1438 124),Z6001,(R u124 Z1438 124),(R u124 Z1438 124)⟩,(R u53 Z2809 53),(R Z4101 u15 15)⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5323,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u65 Z1700 65),(R Z6277 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 (R u53 Z3116 53) 57),Z4365⟩,⟨⟨(R u68 Z1006 68),(R Z5509 u32 32),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6493,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3495,(R Z4673 u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4991 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1312,Z5812,Z1312,Z1312⟩,⟨(R Z2691 u60 60),(R Z7625 u108 108),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3795⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5168,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1507,Z6061,Z1507,Z1507⟩,(R u104 Z2891 104),(R (R Z4204 u32 32) u87 87)⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z5351 u32 32),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1833 4),(R Z6321 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3211,(R Z4425 u32 32)⟩,⟨⟨Z1076,Z5540,Z1076,Z1076⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6581 u108 108),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3547,Z4713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4928 u15 15) u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1128,(R Z5596 u32 32),Z1128,Z1128⟩,⟨(R Z2321 u47 47),(R Z6912 u108 108),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3632⟩,⟨⟨(R Z249 u14 14),(R (R Z5045 u15 15) u114 114),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1372,(R Z5894 u80 80),Z1372,Z1372⟩,(R u117 Z2740 117),Z3866⟩,⟨⟨(R u4 Z555 4),(R Z5226 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R Z6174 u80 80),Z1568,Z1568⟩,(R u121 Z2943 121),(R Z4264 u32 32)⟩,⟨⟨Z926,Z5423,Z926,Z926⟩,⟨Z1949,Z6374,Z1949,Z1949⟩,Z3375,Z4493⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4953 u15 15) u32 32),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1222,(R Z5648 u32 32),Z1222,Z1222⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7191 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719⟩,⟨⟨(R Z332 u87 87),(R Z5082 u114 114),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1394,(R Z5970 u80 80),Z1394,Z1394⟩,(R u53 Z2760 53),(R (R Z4056 u15 15) u87 87)⟩,⟨⟨(R u78 Z627 78),(R Z5283 u87 87),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1637,(R Z6214 u108 108),Z1637,Z1637⟩,(R u121 Z3036 121),Z4321⟩,⟨⟨(R u4 Z976 4),Z5477,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 Z2010 104),Z6449,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3443,(R Z4597 u114 114)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4975 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1268 121),Z5703,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2645,(R Z7427 u80 80),Z2645,Z2645⟩,Z3775⟩,⟨⟨(R u1 Z392 1),Z5111,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1469,Z6021,Z1469,Z1469⟩,(R u53 Z2819 53),(R Z4116 u15 15)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z5331,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u106 Z1749 106),(R Z6297 u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u121 (R u117 Z3142 117) 121),Z4376⟩,⟨⟨(R u68 Z1013 68),(R Z5516 u32 32),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z2079 104),Z6525,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3501,(R Z4685 u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5000 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1322,(R Z5827 u114 114),Z1322,Z1322⟩,⟨(R u124 Z2709 124),Z7671,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3801⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z5181 u114 114),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1528,(R Z6081 u108 108),Z1528,Z1528⟩,(R Z2907 u128 128),(R Z4212 u87 87)⟩,⟨⟨(R u65 Z843 65),Z5362,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R (R Z6333 u80 80) u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u64 Z3266 64),(R Z4437 u32 32)⟩,⟨⟨Z1101,Z5561,Z1101,Z1101⟩,⟨(R Z2215 u47 47),Z6621,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3568,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4935 u15 15) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,(R Z5607 u32 32),Z1137,Z1137⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z6967 u110 110),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3642⟩,⟨⟨(R Z254 u14 14),(R Z5050 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1377,Z5914,Z1377,Z1377⟩,(R u117 Z2745 117),Z3877⟩,⟨⟨(R u4 Z563 4),(R Z5233 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1583,Z6184,Z1583,Z1583⟩,(R u57 Z2953 57),Z4284⟩,⟨⟨Z941,Z5430,Z941,Z941⟩,⟨(R u104 Z1963 104),Z6401,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3384,Z4517⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4958 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1228,Z5661,Z1228,Z1228⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7220,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3727⟩,⟨⟨(R u4 Z340 4),(R Z5089 u32 32),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u124 Z1424 124),Z5978,(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u117 Z2781 117),(R (R Z4072 u15 15) u32 32)⟩,⟨⟨(R u78 Z635 78),(R Z5291 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6237,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u121 Z3041 121),(R Z4345 u114 114)⟩,⟨⟨(R u4 Z984 4),Z5486,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2016,Z6460,Z2016,Z2016⟩,Z3471,Z4620⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4980 u15 15) u32 32),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1277 121),Z5730,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2660,(R (R Z7469 u80 80) u108 108),Z2660,Z2660⟩,Z3782⟩,⟨⟨(R u65 Z421 65),(R Z5125 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1490,Z6037,Z1490,Z1490⟩,(R u117 Z2833 117),Z4136⟩,⟨⟨Z748,Z5339,Z748,Z748⟩,⟨Z1788,(R Z6305 u80 80),Z1788,Z1788⟩,(R u64 Z3170 64),(R Z4400 u114 114)⟩,⟨⟨(R u53 Z1027 53),Z5521,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6541,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3527,(R Z4690 u114 114)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5007 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1331,(R Z5855 u114 114),Z1331,Z1331⟩,⟨(R u53 Z2723 53),Z7739,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3823⟩,⟨⟨(R Z515 u15 15),(R Z5194 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u78 Z1536 78),Z6113,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u57 Z2921 57),(R (R Z4229 u87 87) u114 114)⟩,⟨⟨Z859,Z5393,Z859,Z859⟩,⟨Z1871,Z6349,Z1871,Z1871⟩,Z3323,(R Z4452 u32 32)⟩,⟨⟨Z1110,(R Z5573 u114 114),Z1110,Z1110⟩,⟨Z2235,(R Z6716 u80 80),Z2235,Z2235⟩,Z3581,(R Z4907 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4939 u15 15) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,(R Z5628 u32 32),Z1155,Z1155⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7020,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3671⟩,⟨⟨(R u78 Z274 78),(R Z5058 u87 87),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1386,Z5946,Z1386,Z1386⟩,(R u117 Z2751 117),Z3883⟩,⟨⟨(R u68 Z580 68),(R (R Z5246 u32 32) u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1592,Z6189,Z1592,Z1592⟩,(R u57 Z3012 57),Z4293⟩,⟨⟨Z958,(R Z5442 u32 32),Z958,Z958⟩,⟨(R (R Z1998 u40 40) u47 47),Z6409,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,Z3413,Z4533⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4964 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1232 u87 87),Z5678,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2582,Z7276,Z2582,Z2582⟩,Z3735⟩,⟨⟨(R u68 Z361 68),Z5094,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u124 Z1430 124),Z5989,(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u117 Z2789 117),(R Z4080 u15 15)⟩,⟨⟨(R u78 Z683 78),(R Z5308 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),Z6253,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),Z4353⟩,⟨⟨(R u4 Z990 4),(R Z5498 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6473 u108 108),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3488,Z4633⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4986 u15 15) u32 32),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1288,Z5752,Z1288,Z1288⟩,⟨Z2667,(R Z7574 u110 110),Z2667,Z2667⟩,Z3787⟩,⟨⟨(R u65 Z428 65),Z5137,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,Z6049,Z1498,Z1498⟩,(R Z2857 u87 87),Z4181⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5344 u32 32),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1815,(R Z6313 u80 80),Z1815,Z1815⟩,Z3183,Z4416⟩,⟨⟨(R u117 Z1058 117),Z5530,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2128 121),Z6561,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3538,Z4701⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5024 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1346,(R Z5862 u114 114),Z1346,Z1346⟩,(R u53 Z2728 53),Z3830⟩,⟨⟨Z541,(R Z5207 u87 87),Z541,Z541⟩,⟨(R u78 Z1542 78),Z6125,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R u57 Z2928 57),(R Z4237 u87 87)⟩,⟨⟨Z888,(R Z5406 u114 114),Z888,Z888⟩,⟨(R u117 Z1900 117),Z6357,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3351,(R Z4464 u32 32)⟩,⟨⟨Z1117,Z5579,Z1117,Z1117⟩,⟨(R (R (R Z2265 u42 42) u48 48) u60 60),Z6767,(R (R (R Z2265 u42 42) u48 48) u60 60),(R (R (R Z2265 u42 42) u48 48) u60 60)⟩,Z3586,(R Z4916 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4923 u15 15) u87 87),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1125,(R Z5587 u32 32),Z1125,Z1125⟩,⟨(R Z2316 u47 47),Z6867,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3596⟩,⟨⟨(R u65 Z219 65),(R Z5032 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1364,Z5878,Z1364,Z1364⟩,(R u117 Z2737 117),Z3840⟩,⟨⟨(R u4 Z548 4),(R (R Z5222 u32 32) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,Z6161,Z1553,Z1553⟩,(R u121 Z2938 121),(R Z4252 u87 87)⟩,⟨⟨(R Z915 u114 114),Z5417,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1945 u40 40),Z6368,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3359,Z4480⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4950 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1208 u32 32),(R (R Z5642 u32 32) u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7188 u80 80),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3683⟩,⟨⟨(R Z328 u87 87),(R Z5072 u87 87),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1391,Z5962,Z1391,Z1391⟩,(R u53 Z2757 53),Z3910⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5264 u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1605 u87 87),Z6205,(R Z1605 u87 87),(R Z1605 u87 87)⟩,(R u124 (R u121 Z3027 121) 124),Z4316⟩,⟨⟨(R Z969 u87 87),Z5453,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2007 104),Z6421,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3424,Z4552⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4970 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5697 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2635,(R (R Z7406 u80 80) u108 108),Z2635,Z2635⟩,Z3749⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z5102 u32 32),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u124 Z1439 124),Z6002,(R u124 Z1439 124),(R u124 Z1439 124)⟩,(R u53 Z2810 53),(R Z4104 u15 15)⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5325,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1712,Z6285,Z1712,Z1712⟩,(R u57 (R u53 Z3122 53) 57),Z4368⟩,⟨⟨(R u68 Z1008 68),(R Z5510 u32 32),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 Z2072 104),Z6501,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3496,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4993 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1313,Z5813,Z1313,Z1313⟩,⟨(R u124 Z2697 124),(R Z7648 u110 110),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3797⟩,⟨⟨(R Z464 u42 42),Z5170,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1509,Z6064,Z1509,Z1509⟩,Z2892,(R Z4205 u87 87)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5354,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u4 Z1838 4),(R Z6322 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z3237 u47 47),(R Z4428 u32 32)⟩,⟨⟨Z1087,Z5554,Z1087,Z1087⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6584 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3550,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4929 u15 15) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1132,(R Z5597 u32 32),Z1132,Z1132⟩,⟨(R Z2346 u110 110),(R Z6917 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3633⟩,⟨⟨(R Z250 u14 14),(R (R Z5046 u15 15) u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1373,Z5898,Z1373,Z1373⟩,(R u117 Z2741 117),Z3868⟩,⟨⟨(R u4 Z557 4),(R Z5227 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1571,Z6177,Z1571,Z1571⟩,(R u121 Z2944 121),Z4268⟩,⟨⟨Z935,Z5426,Z935,Z935⟩,⟨(R u104 Z1951 104),(R Z6381 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3378,Z4508⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4954 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1223,(R Z5649 u32 32),Z1223,Z1223⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7197 u80 80) u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3722⟩,⟨⟨Z334,Z5084,Z334,Z334⟩,⟨(R Z1415 u32 32),Z5973,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2761 53),(R Z4064 u15 15)⟩,⟨⟨(R u78 Z628 78),(R Z5284 u87 87),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1643,Z6225,Z1643,Z1643⟩,(R u121 Z3037 121),Z4325⟩,⟨⟨(R u4 Z978 4),Z5479,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u111 (R u104 Z2011 104) 111),Z6453,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,Z3446,Z4604⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4977 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1270 121),Z5704,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2648,(R (R Z7429 u80 80) u108 108),Z2648,Z2648⟩,Z3776⟩,⟨⟨(R u1 Z398 1),Z5114,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1471,Z6029,Z1471,Z1471⟩,(R u53 Z2820 53),(R Z4118 u15 15)⟩,⟨⟨Z742,Z5332,Z742,Z742⟩,⟨(R Z1761 u114 114),(R Z6298 u80 80),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u121 (R u117 Z3148 117) 121),Z4380⟩,⟨⟨(R u68 Z1015 68),(R Z5517 u32 32),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2083,Z6533,Z2083,Z2083⟩,Z3503,(R Z4686 u114 114)⟩⟩,⟨⟨⟨Z175,(R Z5001 u15 15),Z175,Z175⟩,⟨Z1325,Z5833,Z1325,Z1325⟩,⟨(R u124 Z2710 124),(R Z7680 u108 108),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3803⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z5182 u114 114),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u78 Z1529 78),Z6101,(R u78 Z1529 78),(R u78 Z1529 78)⟩,(R u57 Z2916 57),(R Z4220 u87 87)⟩,⟨⟨(R u65 Z845 65),Z5369,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z6334 u80 80) u110 110),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,Z3317,(R (R Z4445 u32 32) u114 114)⟩,⟨⟨Z1103,Z5562,Z1103,Z1103⟩,⟨(R u111 Z2228 111),(R Z6633 u108 108),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3570,(R (R Z4904 u15 15) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4936 u15 15) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z5621 u32 32),Z1141,Z1141⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z6978 u110 110),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3644⟩,⟨⟨Z264,(R Z5052 u15 15),Z264,Z264⟩,⟨Z1379,Z5918,Z1379,Z1379⟩,(R u117 Z2747 117),Z3880⟩,⟨⟨(R u4 Z564 4),(R Z5234 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1585,Z6185,Z1585,Z1585⟩,(R u57 Z2955 57),(R Z4289 u114 114)⟩,⟨⟨Z942,(R (R Z5437 u32 32) u114 114),Z942,Z942⟩,⟨(R u104 Z1966 104),Z6402,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3385,Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4960 u15 15) u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1229 u87 87),Z5662,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7222 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3729⟩,⟨⟨(R u4 Z345 4),Z5090,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1426,Z5981,Z1426,Z1426⟩,(R u117 Z2783 117),(R Z4073 u15 15)⟩,⟨⟨Z637,(R (R Z5301 u87 87) u114 114),Z637,Z637⟩,⟨(R (R Z1657 u80 80) u128 128),Z6241,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u124 Z3087 124),(R Z4346 u114 114)⟩,⟨⟨(R u4 Z986 4),Z5487,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2022,Z6461,Z2022,Z2022⟩,Z3472,(R Z4625 u114 114)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4982 u15 15) u32 32),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1279 121),(R Z5741 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2661,(R Z7472 u80 80),Z2661,Z2661⟩,Z3783⟩,⟨⟨(R u65 Z422 65),(R Z5126 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1495,(R Z6041 u80 80),Z1495,Z1495⟩,(R u117 Z2834 117),(R Z4137 u32 32)⟩,⟨⟨(R u111 Z749 111),(R Z5340 u32 32),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1789,(R Z6306 u80 80),Z1789,Z1789⟩,(R u64 Z3172 64),Z4404⟩,⟨⟨(R u53 Z1032 53),Z5523,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6544,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3530,(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5008 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1337 u122 122),(R Z5856 u114 114),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u53 Z2725 53),Z3827⟩,⟨⟨Z517,(R (R Z5195 u32 32) u87 87),Z517,Z517⟩,⟨Z1537,Z6116,Z1537,Z1537⟩,(R u57 Z2922 57),(R (R Z4230 u87 87) u114 114)⟩,⟨⟨Z864,Z5395,Z864,Z864⟩,⟨(R u53 Z1874 53),Z6350,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3331,(R Z4453 u32 32)⟩,⟨⟨Z1113,(R Z5575 u114 114),Z1113,Z1113⟩,⟨(R Z2239 u108 108),Z6719,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3582,(R (R Z4908 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4941 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,(R Z5630 u32 32),Z1182,Z1182⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7029 u108 108),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3674⟩,⟨⟨Z277,(R Z5059 u87 87),Z277,Z277⟩,⟨Z1387,Z5953,Z1387,Z1387⟩,(R u117 Z2752 117),Z3884⟩,⟨⟨(R u68 Z586 68),(R Z5249 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1598,Z6193,Z1598,Z1598⟩,(R u57 Z3013 57),Z4300⟩,⟨⟨(R Z964 u87 87),Z5445,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6412,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z3417,Z4540⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4965 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1233 u87 87),Z5679,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2583,(R Z7285 u108 108),Z2583,Z2583⟩,Z3737⟩,⟨⟨(R u68 Z366 68),(R Z5096 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u124 Z1433 124),Z5990,(R u124 Z1433 124),(R u124 Z1433 124)⟩,Z2806,(R Z4088 u15 15)⟩,⟨⟨(R u78 Z684 78),(R Z5309 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1692 65),Z6257,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),Z4356⟩,⟨⟨(R u68 Z999 68),Z5504,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6474 u108 108),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3489,Z4641⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4987 u15 15) u32 32),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,Z5792,Z1302,Z1302⟩,⟨(R Z2688 u60 60),(R Z7593 u110 110),(R Z2688 u60 60),(R Z2688 u60 60)⟩,Z3789⟩,⟨⟨(R u65 Z430 65),Z5161,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,Z6052,Z1499,Z1499⟩,Z2859,Z4184⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5346 u32 32) u114 114),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1816,(R Z6314 u80 80),Z1816,Z1816⟩,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4420⟩,⟨⟨(R u117 Z1059 117),Z5531,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2171 106),Z6569,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3539,Z4704⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5025 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1347,Z5865,Z1347,Z1347⟩,(R u53 Z2729 53),Z3833⟩,⟨⟨Z543,(R (R Z5209 u32 32) u87 87),Z543,Z543⟩,⟨(R u78 Z1543 78),Z6129,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u57 Z2929 57),(R Z4240 u87 87)⟩,⟨⟨Z891,(R Z5407 u114 114),Z891,Z891⟩,⟨(R u117 Z1905 117),Z6358,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3352,(R Z4465 u32 32)⟩,⟨⟨Z1119,Z5580,Z1119,Z1119⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6781 u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3589,(R Z4917 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4924 u15 15) u32 32) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1126,(R Z5589 u32 32),Z1126,Z1126⟩,⟨(R Z2319 u47 47),(R Z6876 u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3613⟩,⟨⟨Z225,(R Z5034 u15 15),Z225,Z225⟩,⟨Z1369,Z5882,Z1369,Z1369⟩,(R u117 Z2738 117),Z3854⟩,⟨⟨(R u4 Z551 4),(R Z5223 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1564,Z6169,Z1564,Z1564⟩,(R u121 Z2940 121),Z4260⟩,⟨⟨(R Z916 u114 114),(R Z5418 u32 32),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1947 u40 40),Z6369,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3372,Z4484⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4951 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1219,(R Z5645 u32 32),Z1219,Z1219⟩,⟨(R u111 Z2441 111),(R Z7189 u80 80),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3684⟩,⟨⟨Z329,(R Z5075 u32 32),Z329,Z329⟩,⟨Z1392,Z5965,Z1392,Z1392⟩,(R u53 Z2758 53),Z3914⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5266 u87 87),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1633,Z6206,Z1633,Z1633⟩,(R u124 (R u121 Z3028 121) 124),(R Z4317 u32 32)⟩,⟨⟨Z970,(R Z5458 u114 114),Z970,Z970⟩,⟨(R u111 (R u104 Z2008 104) 111),(R Z6429 u108 108),(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,Z3425,Z4589⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4971 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1248 57),Z5700,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2639,(R Z7416 u80 80),Z2639,Z2639⟩,Z3756⟩,⟨⟨Z387,Z5106,Z387,Z387⟩,⟨Z1441,(R Z6009 u108 108),Z1441,Z1441⟩,(R u53 Z2817 53),(R Z4108 u15 15)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z5326,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1736 u42 42),(R Z6293 u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4369 u32 32)⟩,⟨⟨(R u68 Z1010 68),(R Z5512 u32 32),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6505,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3498,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4997 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1316,Z5816,Z1316,Z1316⟩,⟨(R u124 Z2700 124),(R Z7656 u110 110),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3799⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5171,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1518,Z6068,Z1518,Z1518⟩,Z2898,(R Z4208 u87 87)⟩,⟨⟨(R u1 Z814 1),Z5359,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R (R Z6329 u80 80) u108 108),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u111 Z3257 111),(R Z4433 u32 32)⟩,⟨⟨Z1088,Z5555,Z1088,Z1088⟩,⟨Z2189,Z6601,Z2189,Z2189⟩,Z3563,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4932 u15 15) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,(R Z5604 u32 32),Z1134,Z1134⟩,⟨Z2356,(R Z6934 u80 80),Z2356,Z2356⟩,Z3639⟩,⟨⟨Z251,(R Z5047 u15 15),Z251,Z251⟩,⟨Z1375,Z5902,Z1375,Z1375⟩,(R u117 Z2743 117),Z3873⟩,⟨⟨(R u4 Z560 4),(R Z5230 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1580,Z6178,Z1580,Z1580⟩,(R (R u121 Z2945 121) u122 122),Z4280⟩,⟨⟨Z938,Z5427,Z938,Z938⟩,⟨(R u104 Z1954 104),(R Z6382 u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3380,Z4509⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4955 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1224,(R Z5652 u32 32),Z1224,Z1224⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7200 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3725⟩,⟨⟨(R u4 Z335 4),Z5087,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5974,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,(R u53 Z2762 53),(R Z4068 u15 15)⟩,⟨⟨(R u78 Z631 78),(R Z5288 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1653 u80 80),(R Z6233 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u121 Z3038 121),Z4336⟩,⟨⟨(R u4 Z980 4),(R Z5482 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u111 (R u104 Z2012 104) 111),Z6456,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,Z3469,Z4613⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4978 u15 15),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1274 121),Z5707,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2649,(R (R Z7439 u80 80) u108 108),Z2649,Z2649⟩,Z3778⟩,⟨⟨(R u65 Z415 65),(R (R Z5121 u32 32) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1472,Z6033,Z1472,Z1472⟩,(R u53 Z2821 53),(R Z4120 u15 15)⟩,⟨⟨(R u111 Z744 111),(R Z5334 u114 114),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1765,(R Z6301 u80 80),Z1765,Z1765⟩,(R u121 (R u117 Z3149 117) 121),Z4388⟩,⟨⟨(R u68 Z1016 68),(R Z5519 u32 32),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2095 57),Z6536,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3505,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5003 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1326,Z5834,Z1326,Z1326⟩,⟨(R Z2715 u114 114),Z7734,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3805⟩,⟨⟨Z493,Z5189,Z493,Z493⟩,⟨(R u78 Z1532 78),Z6105,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u57 Z2917 57),(R Z4221 u87 87)⟩,⟨⟨(R u65 Z849 65),Z5388,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R Z6341 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3319,(R (R Z4446 u32 32) u114 114)⟩,⟨⟨Z1104,Z5564,Z1104,Z1104⟩,⟨Z2230,Z6645,Z2230,Z2230⟩,Z3575,(R Z4905 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4937 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R Z5623 u32 32),Z1146,Z1146⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z6997 u110 110),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3647⟩,⟨⟨(R u78 Z268 78),(R Z5053 u15 15),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1381,Z5922,Z1381,Z1381⟩,(R u117 Z2748 117),Z3881⟩,⟨⟨(R u4 Z566 4),(R (R Z5243 u32 32) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1586,Z6186,Z1586,Z1586⟩,(R u57 Z3010 57),(R Z4290 u114 114)⟩,⟨⟨Z943,(R Z5439 u32 32),Z943,Z943⟩,⟨(R Z1975 u110 110),Z6404,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3388,Z4524⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4961 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1230 u87 87),Z5672,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7233 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3730⟩,⟨⟨(R u4 Z346 4),Z5091,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u124 Z1427 124),Z5982,(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R u117 Z2787 117),(R Z4076 u15 15)⟩,⟨⟨Z639,(R (R Z5302 u87 87) u114 114),Z639,Z639⟩,⟨(R (R Z1658 u80 80) u128 128),Z6245,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),(R Z4348 u114 114)⟩,⟨⟨(R u4 Z987 4),(R Z5495 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6465,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3473,(R Z4626 u114 114)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4983 u15 15) u32 32),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1280 121),Z5748,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2665,(R (R Z7481 u80 80) u108 108),Z2665,Z2665⟩,Z3784⟩,⟨⟨(R u65 Z424 65),Z5129,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1496,(R Z6042 u80 80),Z1496,Z1496⟩,(R u117 Z2843 117),(R Z4168 u114 114)⟩,⟨⟨(R u111 Z751 111),(R Z5341 u32 32),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1813,(R Z6309 u80 80),Z1813,Z1813⟩,(R u64 Z3173 64),Z4408⟩,⟨⟨(R u53 Z1038 53),Z5527,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6549 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3531,Z4693⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5010 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1340 u122 122),(R Z5858 u114 114),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u53 Z2726 53),Z3828⟩,⟨⟨Z526,(R (R Z5202 u87 87) u114 114),Z526,Z526⟩,⟨(R u78 Z1538 78),Z6117,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R u57 Z2926 57),(R (R Z4232 u87 87) u114 114)⟩,⟨⟨Z882,Z5396,Z882,Z882⟩,⟨(R u53 Z1879 53),Z6353,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3337,(R Z4456 u32 32)⟩,⟨⟨Z1115,(R Z5576 u114 114),Z1115,Z1115⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),(R Z6749 u80 80),(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,Z3583,(R Z4912 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4944 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,(R Z5631 u32 32),Z1186,Z1186⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7038 u80 80),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3675⟩,⟨⟨Z281,(R (R Z5067 u87 87) u114 114),Z281,Z281⟩,⟨Z1388,Z5954,Z1388,Z1388⟩,(R u53 Z2754 53),Z3885⟩,⟨⟨Z599,(R Z5254 u87 87),Z599,Z599⟩,⟨(R Z1600 u87 87),Z6196,(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R u57 Z3014 57),Z4305⟩,⟨⟨(R Z966 u87 87),(R Z5448 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2003 u47 47),Z6413,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3418,Z4545⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4966 u15 15) u32 32),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1234,Z5685,Z1234,Z1234⟩,⟨Z2585,Z7353,Z2585,Z2585⟩,Z3738⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z5098,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u124 Z1435 124),Z5993,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u53 Z2807 53),(R Z4092 u15 15)⟩,⟨⟨(R u78 Z686 78),(R Z5312 u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1694 65),Z6261,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3105,Z4361⟩,⟨⟨(R u68 Z1002 68),Z5505,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z6477 u110 110),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3491,Z4644⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4989 u15 15) u32 32),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1310,Z5794,Z1310,Z1310⟩,⟨Z2689,(R Z7601 u110 110),Z2689,Z2689⟩,Z3793⟩,⟨⟨(R u65 Z431 65),Z5163,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,Z6053,Z1500,Z1500⟩,(R u64 Z2877 64),(R Z4196 u87 87)⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z5348 u32 32),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1827 4),(R Z6316 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R Z3206 u122 122) u128 128),(R Z4421 u32 32)⟩,⟨⟨(R u117 Z1067 117),Z5537,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6573,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3540,Z4705⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5027 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1349,Z5868,Z1349,Z1349⟩,(R u53 Z2732 53),Z3835⟩,⟨⟨Z544,(R Z5218 u87 87),Z544,Z544⟩,⟨(R u78 Z1545 78),Z6137,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u121 Z2935 121),(R Z4245 u87 87)⟩,⟨⟨Z911,Z5410,Z911,Z911⟩,⟨(R u117 Z1914 117),Z6361,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3353,(R Z4467 u32 32)⟩,⟨⟨Z1122,Z5582,Z1122,Z1122⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6786 u80 80),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3591,(R Z4919 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17891 ok17891)
