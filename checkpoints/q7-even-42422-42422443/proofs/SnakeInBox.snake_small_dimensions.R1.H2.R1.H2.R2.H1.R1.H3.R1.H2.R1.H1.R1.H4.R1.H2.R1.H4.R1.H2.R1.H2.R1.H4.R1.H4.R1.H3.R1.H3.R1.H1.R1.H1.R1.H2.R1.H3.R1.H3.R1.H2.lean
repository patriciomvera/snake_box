import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s9647 : Store4 := (node (node (node (node (node (lf 1138821) (lf 892971) (lf 117660227125306) (lf 1138821)) (node (lf 33537319477275) (lf 14093884496544902529086) (lf 1153030368606601272) (lf 33537319477275)) (node (lf 1515672) (lf 3424633) (lf 1515672) (lf 1515672)) (node (lf 62127843434573) (lf 123154228707424) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 1368199) (lf 7315693645) (lf 14362280022) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 3227927) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 3506559) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526963769431) (lf 13825064988) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 2214731791) (lf 17114718383) (lf 1015920) (lf 2214731791)) (node (lf 90673421238059478307651620) (lf 3391821) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 56630687948871) (lf 112159112134710) (lf 56630687948871) (lf 56630687948871)) (node (lf 1843407) (lf 8053882908) (lf 1843407) (lf 1843407))) (node (node (lf 10256777027746147745798) (lf 8523800631) (lf 103364025614356) (lf 10256777027746147745798)) (node (lf 97318457409704) (lf 3490145) (lf 97318457409704) (lf 97318457409704)) (node (lf 14698520779) (lf 981896877879017548) (lf 14698520779) (lf 14698520779)) (node (lf 15101272273) (lf 13825065012) (lf 15101272273) (lf 15101272273)))) (node (node (node (lf 1089541) (lf 811083) (lf 117661435084876) (lf 1089541)) (node (lf 1319063) (lf 2105598) (lf 17181409340) (lf 1319063)) (node (lf 104466222637226) (lf 3375485) (lf 104466222637226) (lf 104466222637226)) (node (lf 62127843418129) (lf 8926494820) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 1253509) (lf 15906480301) (lf 14630649946) (lf 1253509)) (node (lf 8486285992611741450374) (lf 3309861) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548460) (lf 8053293063) (lf 1548460) (lf 1548460)) (node (lf 15101272279) (lf 819228) (lf 15101272279) (lf 15101272279))) (node (node (lf 3288604689) (lf 13577312605488510795824) (lf 17046683772) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 3440975) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7896134315035445444742) (lf 13825515598) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114554575) (lf 8322482204) (lf 17114554575) (lf 17114554575))) (node (node (lf 3825475609) (lf 1693419988264484920) (lf 1153024868766679062) (lf 3825475609)) (node (lf 3691421747) (lf 3391851) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 113258623959118) (lf 44535388872717) (lf 44535388872717)) (node (lf 13134568226422340206628) (lf 819252) (lf 13134568226422340206628) (lf 13134568226422340206628)))) (node (node (node (lf 1220741) (lf 1941707) (lf 119860592590926) (lf 1220741)) (node (lf 1564827) (lf 2105568) (lf 1153049061915164752) (lf 1564827)) (node (lf 104466155389082) (lf 3473789) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008921229187940496) (lf 8926494832) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 1384593) (lf 8523735143) (lf 15033303136) (lf 1384593)) (node (lf 3154485291) (lf 3424565) (lf 3154485291) (lf 3154485291)) (node (lf 12819325103) (lf 981880385204600878) (lf 12819325103) (lf 12819325103)) (node (lf 1558312547386998810) (lf 17046683676) (lf 1558312547386998810) (lf 1558312547386998810))) (node (node (lf 14027071633) (lf 811059) (lf 936839988602601510) (lf 14027071633)) (node (lf 26941189349391) (lf 3277145) (lf 26941189349391) (lf 26941189349391)) (node (lf 7047094345) (lf 1089648) (lf 7047094345) (lf 7047094345)) (node (lf 1761487) (lf 139649520484396) (lf 1761487) (lf 1761487))) (node (node (lf 10805780629) (lf 1007707) (lf 1153024869035114522) (lf 10805780629)) (node (lf 11363464596172608782372) (lf 3408241) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 936861435992506508) (lf 117656670470230) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1908841) (lf 13825065014) (lf 1908841) (lf 1908841)))) (node (node (node (lf 188423) (lf 8389533805) (lf 139651802185806) (lf 188423)) (node (lf 123156108083344) (lf 3227913) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570860085) (lf 3383707) (lf 68723570860085) (lf 68723570860085)) (node (lf 48934106587159) (lf 8321925148) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 7379454317793767374980) (lf 7449731119) (lf 17046683748) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 3522875) (lf 12550774955) (lf 12550774955)) (node (lf 13624729795) (lf 112159112134708) (lf 13624729795) (lf 13624729795)) (node (lf 1843419) (lf 1144031961552699420) (lf 1843419) (lf 1843419))) (node (node (lf 10134659219) (lf 8121147495) (lf 7674692289463813898254) (lf 10134659219)) (node (lf 62125695688749) (lf 3490139) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107537483) (lf 1015815) (lf 6107537483) (lf 6107537483)) (node (lf 53332287299617) (lf 139649654702126) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10404224881745549475850) (lf 208915598884924) (lf 17181179936) (lf 10404224881745549475850)) (node (lf 93696104730989123407855654) (lf 3424627) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 100949364581849158054887438) (lf 119855693824090) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 66528037642341) (lf 983094) (lf 66528037642341) (lf 66528037642341))))) (node (node (node (node (lf 1335429) (lf 909411) (lf 123157785346106) (lf 1335429)) (node (lf 33537051025429) (lf 1720444884832141374) (lf 17181376568) (lf 33537051025429)) (node (lf 1531963) (lf 3449251) (lf 1531963) (lf 1531963)) (node (lf 62128917192783) (lf 126452763508836) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 1630343) (lf 7315693613) (lf 14362312790) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 3293463) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570810909) (lf 119855693643783) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287348761) (lf 14362001436) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 3288473615) (lf 16040714415) (lf 17046683760) (lf 3288473615)) (node (lf 103915728511141) (lf 3457357) (lf 103915728511141) (lf 103915728511141)) (node (lf 98530627489893313900199942) (lf 113258623778870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2089185) (lf 126451891093532) (lf 2089185) (lf 2089185))) (node (node (lf 1677910037) (lf 7986798679) (lf 1153024868632461332) (lf 1677910037)) (node (lf 97318457409680) (lf 3457381) (lf 97318457409680) (lf 97318457409680)) (node (lf 13758980235) (lf 112159112331340) (lf 13758980235) (lf 13758980235)) (node (lf 827491) (lf 14362001460) (lf 827491) (lf 827491)))) (node (node (node (lf 303109) (lf 811051) (lf 13691125836) (lf 303109)) (node (lf 1319055) (lf 17249059040) (lf 1153049061109858372) (lf 1319055)) (node (lf 104466222637210) (lf 3391869) (lf 104466222637210) (lf 104466222637210)) (node (lf 101553901283135817486237712) (lf 126452763590758) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 1384581) (lf 8523751535) (lf 14630715482) (lf 1384581)) (node (lf 7046766631) (lf 3309863) (lf 7046766631) (lf 7046766631)) (node (lf 69823216705591) (lf 11543814188) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627905540248) (lf 917532) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 5436088337) (lf 974947) (lf 1008918474234003532) (lf 5436088337)) (node (lf 1433647) (lf 3457359) (lf 1433647) (lf 1433647)) (node (lf 8486466157489772093574) (lf 14362386518) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1794255) (lf 11543150636) (lf 1794255) (lf 1794255))) (node (node (lf 5972959257) (lf 1693419988264353848) (lf 87971265249306) (lf 5972959257)) (node (lf 3959857203) (lf 3457387) (lf 3959857203) (lf 3959857203)) (node (lf 12249124497688531386436) (lf 113258624057422) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108203214782563297027211302) (lf 917556) (lf 108203214782563297027211302) (lf 108203214782563297027211302)))) (node (node (node (lf 1351813) (lf 1941675) (lf 123159127523406) (lf 1351813)) (node (lf 1564823) (lf 3416479) (lf 17181638744) (lf 1564823)) (node (lf 1548349) (lf 3506557) (lf 1548349) (lf 1548349)) (node (lf 6107619411) (lf 11543085084) (lf 6107619411) (lf 6107619411))) (node (node (lf 1646737) (lf 7449927759) (lf 15033368672) (lf 1646737)) (node (lf 3959791659) (lf 3424567) (lf 3959791659) (lf 3959791659)) (node (lf 140200551866543) (lf 95666437914670) (lf 140200551866543) (lf 140200551866543)) (node (lf 14698496154) (lf 1144027563506122780) (lf 14698496154) (lf 14698496154))) (node (node (lf 14027202705) (lf 679987) (lf 1153049057351761932) (lf 14027202705)) (node (lf 26941189316623) (lf 3359067) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512069) (lf 1089656) (lf 13490512069) (lf 13490512069)) (node (lf 2089175) (lf 117659421818926) (lf 2089175) (lf 2089175))) (node (node (lf 14563877013) (lf 1007675) (lf 17181130778) (lf 14563877013)) (node (lf 11363464596172608782356) (lf 3457393) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1062963875027648652) (lf 117656670568534) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129454243941) (lf 14362001462) (lf 62129454243941) (lf 62129454243941)))) (node (node (node (lf 319495) (lf 7584194637) (lf 119861129461846) (lf 319495)) (node (lf 2617548835) (lf 3260681) (lf 2617548835) (lf 2617548835)) (node (lf 33539064438813) (lf 3408255) (lf 33539064438813) (lf 33539064438813)) (node (lf 12618104419557713788950) (lf 442396) (lf 12618104419557713788950) (lf 12618104419557713788950))) (node (node (lf 1812062219) (lf 17114718439) (lf 15435956326) (lf 1812062219)) (node (lf 11745452195) (lf 3547567) (lf 11745452195) (lf 11745452195)) (node (lf 11953832472922519257092) (lf 8926298164) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101255887) (lf 1035947767908483100) (lf 15101255887) (lf 15101255887))) (node (node (lf 10403094675) (lf 8121147479) (lf 1153024868229808142) (lf 10403094675)) (node (lf 62125695688745) (lf 3318163) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107553867) (lf 17046741118) (lf 6107553867) (lf 6107553867)) (node (lf 193520556769360) (lf 1035923579323858990) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 12550627475) (lf 1711436586065690684) (lf 1153024870511509552) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 3539315) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12322920481182758551566) (lf 119855693889626) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15638003880) (lf 1015862) (lf 15638003880) (lf 15638003880))))) (node (node (node (node (lf 1597573) (lf 909387) (lf 12483264570) (lf 1597573)) (node (lf 33537319477269) (lf 140754603065534) (lf 1153025970828460092) (lf 33537319477269)) (node (lf 94905178124558541550665770) (lf 3187075) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62127843418185) (lf 8926396516) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 79791760605869320014184452) (lf 8389501005) (lf 139652339056726) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 3162395) (lf 127005338427555) (lf 127005338427555)) (node (lf 68723570745373) (lf 1105948) (lf 68723570745373) (lf 68723570745373)) (node (lf 66526963769417) (lf 14630469660) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 5435957263) (lf 13577312605488510992464) (lf 1015928) (lf 5435957263)) (node (lf 6936768500368374268044) (lf 3359055) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821732469624815622) (lf 117656670355510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14698602703) (lf 1144040757645852700) (lf 14698602703) (lf 14698602703))) (node (node (lf 2214797335) (lf 7986667575) (lf 17181081620) (lf 2214797335)) (node (lf 97318457376912) (lf 3424615) (lf 97318457376912) (lf 97318457376912)) (node (lf 1679437) (lf 112159112429644) (lf 1679437) (lf 1679437)) (node (lf 843875) (lf 14630469684) (lf 843875) (lf 843875)))) (node (node (node (lf 565253) (lf 614443) (lf 13691224140) (lf 565253)) (node (lf 1564833) (lf 17249059040) (lf 1153049061244076102) (lf 1564833)) (node (lf 855787295844155546) (lf 3416479) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 941365585509941392) (lf 126452763656294) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 1646725) (lf 7584211023) (lf 14630748250) (lf 1646725)) (node (lf 7046832169) (lf 3522861) (lf 7046832169) (lf 7046832169)) (node (lf 69823216705583) (lf 95666437521454) (lf 69823216705583) (lf 69823216705583)) (node (lf 1558312547387064394) (lf 983068) (lf 1558312547387064394) (lf 1558312547387064394))) (node (node (lf 5436219409) (lf 974931) (lf 1008919573745631310) (lf 5436219409)) (node (lf 26941189349415) (lf 3244369) (lf 26941189349415) (lf 26941189349415)) (node (lf 8486466157489704943750) (lf 14630821978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2089179) (lf 117659287601196) (lf 2089179) (lf 2089179))) (node (node (lf 5973155865) (lf 1024123) (lf 1153022670011826202) (lf 5973155865)) (node (lf 3959873587) (lf 3285391) (lf 3959873587) (lf 3959873587)) (node (lf 12249124497688531386380) (lf 113258624122958) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130857454854342) (lf 1015860) (lf 130857454854342) (lf 130857454854342)))) (node (node (node (lf 1613957) (lf 130857723052202) (lf 13825409102) (lf 1613957)) (node (lf 1564815) (lf 3514795) (lf 17181769832) (lf 1564815)) (node (lf 33539064504365) (lf 3539325) (lf 33539064504365) (lf 33539064504365)) (node (lf 14497120404) (lf 11677319196) (lf 14497120404) (lf 14497120404))) (node (node (lf 1384601) (lf 8523735119) (lf 15033401440) (lf 1384601)) (node (lf 3959808043) (lf 3359035) (lf 3959808043) (lf 3959808043)) (node (lf 17114325179) (lf 95666438078510) (lf 17114325179) (lf 17114325179)) (node (lf 15101288655) (lf 1035945568885194780) (lf 15101288655) (lf 15101288655))) (node (node (lf 1543675923) (lf 13651140118577370775602) (lf 7674593210272011567118) (lf 1543675923)) (node (lf 34637904994319) (lf 3391835) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027399367) (lf 1015813) (lf 14027399367) (lf 14027399367)) (node (lf 2089167) (lf 119858445107246) (lf 2089167) (lf 2089167))) (node (node (lf 1269787) (lf 208915598884972) (lf 1153022670414479392) (lf 1269787)) (node (lf 34638441930775) (lf 3482023) (lf 34638441930775) (lf 34638441930775)) (node (lf 1695823) (lf 117656670634070) (lf 1695823) (lf 1695823)) (node (lf 66527500755045) (lf 14630469686) (lf 66527500755045) (lf 66527500755045)))) (node (node (node (lf 581639) (lf 7584194605) (lf 123159664394326) (lf 581639)) (node (lf 93469629776035) (lf 3293449) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570860061) (lf 3441023) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777753) (lf 12482723868) (lf 1777753) (lf 1777753))) (node (node (lf 9961448974183116652550) (lf 16040911055) (lf 15436054630) (lf 9961448974183116652550)) (node (lf 12550791339) (lf 3195205) (lf 12550791339) (lf 12550791339)) (node (lf 11953940559313576148996) (lf 8926462004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114603735) (lf 119854821228572) (lf 17114603735) (lf 17114603735))) (node (node (lf 83572884127876) (lf 8121147447) (lf 84672327663636) (lf 83572884127876)) (node (lf 62125695688721) (lf 3375457) (lf 62125695688721) (lf 62125695688721)) (node (lf 13893214411) (lf 927853682350473292) (lf 13893214411) (lf 13893214411)) (node (lf 193520556769312) (lf 12482723892) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 14698373275) (lf 2089087) (lf 1153024871048380472) (lf 14698373275)) (node (lf 66524279136309) (lf 3252619) (lf 66524279136309) (lf 66524279136309)) (node (lf 14027448519) (lf 123154228609120) (lf 14027448519) (lf 14027448519)) (node (lf 909421) (lf 17046683702) (lf 909421) (lf 909421))))) (node (node (node (node (lf 7158066364012550996100) (lf 909355) (lf 139650460008506) (lf 7158066364012550996100)) (node (lf 1319067) (lf 17249059040) (lf 1153035866433257532) (lf 1319067)) (node (lf 94905178115550791936065562) (lf 3219847) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62128917192781) (lf 8926462052) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 1187973) (lf 8389500973) (lf 123159932829786) (lf 1187973)) (node (lf 783718705347707014) (lf 3178785) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1548474) (lf 8053293061) (lf 1548474) (lf 1548474)) (node (lf 12691792317210438467608) (lf 15033171996) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 2214731789) (lf 13577312605488510992432) (lf 17046683768) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 3408207) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127008023109831) (lf 13691297868) (lf 127008023109831) (lf 127008023109831)) (node (lf 1794263) (lf 8053981212) (lf 1794263) (lf 1794263))) (node (node (lf 3825410071) (lf 1693419988264484952) (lf 1153022669743390742) (lf 3825410071)) (node (lf 97318323159184) (lf 3359083) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535388921925) (lf 112159112495180) (lf 44535388921925) (lf 44535388921925)) (node (lf 13134568226422340206660) (lf 15033172020) (lf 13134568226422340206660) (lf 13134568226422340206660)))) (node (node (node (lf 1155205) (lf 109412288176133264657432618) (lf 117661569302606) (lf 1155205)) (node (lf 1269911) (lf 17249059040) (lf 17181573200) (lf 1269911)) (node (lf 103366643761306) (lf 3441021) (lf 103366643761306) (lf 103366643761306)) (node (lf 1008921229322158224) (lf 126452763689062) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 1253521) (lf 7584210991) (lf 139652607492186) (lf 1253521)) (node (lf 7046897705) (lf 3309873) (lf 7046897705) (lf 7046897705)) (node (lf 69823216672815) (lf 11678031918) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558312547387064346) (lf 1015836) (lf 1558312547387064346) (lf 1558312547387064346))) (node (node (lf 11879587985) (lf 811091) (lf 936826794463068174) (lf 11879587985)) (node (lf 34637904994347) (lf 3359063) (lf 34637904994347) (lf 34637904994347)) (node (lf 4899528773) (lf 1089636) (lf 4899528773) (lf 4899528773)) (node (lf 17114521807) (lf 11543740460) (lf 17114521807) (lf 17114521807))) (node (node (lf 10268893333) (lf 1040507) (lf 103364428267546) (lf 10268893333)) (node (lf 33538930286629) (lf 3375473) (lf 33538930286629) (lf 33538930286629)) (node (lf 1062963875027697860) (lf 981902375437156438) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130857454854310) (lf 17046683700) (lf 130857454854310) (lf 130857454854310)))) (node (node (node (lf 122887) (lf 7584194661) (lf 13825441870) (lf 122887)) (node (lf 10625756950164750401552) (lf 3383707) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 33539064504349) (lf 3359103) (lf 33539064504349) (lf 33539064504349)) (node (lf 1761367) (lf 426012) (lf 1761367) (lf 1761367))) (node (node (lf 1646745) (lf 8523735087) (lf 139653010145376) (lf 1646745)) (node (lf 11745468587) (lf 3391803) (lf 11745468587) (lf 11745468587)) (node (lf 4765294659) (lf 1089588) (lf 4765294659) (lf 4765294659)) (node (lf 17114603739) (lf 117655797940252) (lf 17114603739) (lf 17114603739))) (node (node (lf 1812127763) (lf 8523817079) (lf 1153022669206519822) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 3473755) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302231115) (lf 1089660) (lf 5302231115) (lf 5302231115)) (node (lf 1843297) (lf 11677958190) (lf 1843297) (lf 1843297))) (node (node (lf 50031738724379) (lf 1711436586065690684) (lf 103364830920736) (lf 50031738724379)) (node (lf 34638307680279) (lf 3359091) (lf 34638307680279) (lf 34638307680279)) (node (lf 12322920481182758551622) (lf 119855693725786) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 66528037642343) (lf 15033172022) (lf 66528037642343) (lf 66528037642343)))) (node (node (node (lf 1171591) (lf 8389501029) (lf 14362214486) (lf 1171591)) (node (lf 55528894341157) (lf 3244303) (lf 55528894341157) (lf 55528894341157)) (node (lf 33538661785629) (lf 3473791) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332287348809) (lf 13690830876) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 7600842263877932630150) (lf 16040911023) (lf 983152) (lf 7600842263877932630150)) (node (lf 33538393350157) (lf 3211591) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630279) (lf 1089590) (lf 1630279) (lf 1630279)) (node (lf 1843415) (lf 126450683117596) (lf 1843415) (lf 1843415))) (node (node (lf 10256632912558071889926) (lf 8523800663) (lf 87970862596116) (lf 10256632912558071889926)) (node (lf 11215841098488869093392) (lf 3473761) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 13758980291) (lf 963882479369502796) (lf 13758980291) (lf 13758980291)) (node (lf 193520556703776) (lf 13690830900) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 18143888236565) (lf 1720444884832141422) (lf 1153025970560024632) (lf 18143888236565)) (node (lf 1515688) (lf 3375481) (lf 1515688) (lf 1515688)) (node (lf 53331750412365) (lf 123154362826848) (lf 53331750412365) (lf 53331750412365)) (node (lf 893003) (lf 1008923970718318646) (lf 893003) (lf 893003))))))
set_option maxRecDepth 524288 in
private def p9647 : Prog := (q (q (ReplayFast.packedGroup 6 0x2ee05e810881670c3c15780b304260fba024c19303cd002e144800b08920ec408e8103009202ea078c077061503b60dc842e817703fc0f7404981fa0fba023c049008d02d61168183048902ce21c81f90885006e11681830175002e113800b003602ae08c811d072d002e18d82b701660c7415782b30256097407683ed075e03f410980fb01f202ac00540a181fa0fb2005c31d055e09ac1558117016a03c40fe80f3001606641518018813702841d7400b8136002a075c1a103b5028603b842c80370974075400b853a09d400d80a1001504560a3843a81d703b4095816b04ee081c08a40b3825602cc0758398822b05ac08a42078612081c15082a6835b06b4108411b845608d422640b3823602ca12ac157048a0b8c0bb41ad861e0c24162827b035908de12b82e0827704ec14f84a8825b08ac25440b5825a08dc05a82f684a308dc13f424b8472055c173418982b6062210bc23504fd082e189818a840b085c14b41fd84de07f412a82c505720c7418141fd841607f20f7c12708f904460f7811083db08ec0f641ef817204a2086c0bd026204320c4c239052d011e0c48047049208140b640bb842e07e412240a5847607ba04ec0bb014a0272062c013001e031211ec0bd02620442111c4a903260b6c18d40b183f2084a04fc12101620364111809f055a0c5208ac2dd094503ae075811505f5084e07e825d04d1051610d81448407095c1834201846a0c020fec203049502ce07680b2820b048411e40a184b20aa2031c217014100660318018816702cc095810482d707f410082f682a3055c0b5414385a603a40a840c984320942062c0c504260322006c14f026e050c006827384e60afa00bc03b002d00ce01b803286fb07cc21f406f83ee07e41df405980de016218cc0fd07350c5e07e83f6861b064c0a540df87820f1c0f983c2804b009406f430b82b606ba029c053031d069e1158257094505560aa81a680b3016401f407380e6016a080c25f03260402183c2dd04fd0c160c9829b83620a6c0f3414983f2099a077c0ef02910c0e251820702090c060a080a7063e0ad40bb42fd83ce0b64189827685f702cc08242f9843209da17ac2f5063902860fc80a084a3046413b4211843206c20b9c4a70489035e05d80a5047e035a0b8c173042205c2019c033013102de11480b6806b013c07280350131092e125825105ef128c24b810485eb0abc13442f3855e0c7211ec1230725085605c810c828f08f40a381ec816f02dc10a41ad841206b2176c2250895090e11b83da8317048c13c415183d20c22084c243042902be05c810880c30544057806103150bae12b810085d3087c0d84101820206b40ff8205036205bc13f42e383e204fc0f642dd82de09da160c23f03d905fe168817f05820c4a16dc15f03590b4e0918276855307d4134402585520092168c22503610b3e11282a505970a6c0d842c181c6076a152c193041f05640d641e782b606b20bdc1a104cd05160ab820e827b08e40bd40e184da038202ac2190949006600c8054827709bc16540a384e20a92050c1e303cd002e00580a0801b003409d405f801a04f201ec01900bd005e00b803c8037006c051401d803a05120a1c01d02850a0e1378282857b0c3416041e9863207a215dc319059d0ab615d82ac852f0bd414b42b185ea0bca157c30306010aae18182b085530b6c157429d85b60aaa13ac2db055109ce18382bc84ab0bec12a41e985ee0952012c29d004904161398104820f09cc08341b184da09d20d7c271036106b613881ac829709c40d7414983c607a2053c2350951016e008805a8043008405340a9804202a2011c023029104e6011814a80bb008c09c403f8022017200fc01f007d088e1368498818311041eb80d9079d027e111809f01810a16136828484ef09b413b427984da09e2165c193035d0ad617a82ca850b0a1415a42cd85a60c6416e81da85330bd417140618532009202ac05500c10ace18182b2858b0c0c17c825480730df41bf803882ab00940aa82d085330a6417e82cc82670904099422784e604ac113420f845a060410782e902ed0ae615d82b8854f09cc09582ec854b064c0d641eb86320b1204bc1e503d501e604b8079054e0c1415242e985d20c34163419b8326066a170c22b04fd0a5e175820e85270a4c1854295862e0a5c18484a0850b0a5c184827684f70c64169422784c20a0a071c29505c10386113827b04fd00c6071803101c10a0611b826f04c204bc140427b82de09ea099c13305090b9e14b82e7041d0b6614a82d885ab0894137827502c70c2414b82d3062e126a0afc30d05a9001e0b1815f000d0a7e14f82d48953097c13f42c385ea0b0a178c30b061a0bc2253c14d05dd127e114849e894b09bc18b8297061209d2251c26f050105be0b7831685cb0c0c17241eb828207aa250c27104f10bb6076810482f70804106824901a205ea13fc26f04fd0a6e169816f86320c220aac2ed0535054e0a9815502dd127e05c8214893b08f40ae821480b7016c02e417d82aa05f40c742a186320ad214fc293063506ce15082fd053d05860b081b2893709bc11a815b04fe09340d64499844e048413b449786360ade18682b6820309bc16982d5052e0a4c184831b04ea07f413f40ff820200d407f414d86320c5a09cc1390299039e017803501cd) (q (ReplayFast.packedGroup 6 0x10aa062c0c507c5034e094803103b211ea062c18b02020312068c4290202107a062c309029a0fcc14083d280fb002c0e1807d089201f421180c500fa0342067c15b061501f6062807d018a04042078069018f048c1f140c58016031c06280ed0015031600581b9083603140dc80cf014e0c6c14982f908510346079841680fb10641f7807d0849033e09181b907c9031e0dc842c818b06e420840b58382002a04fc0bd02de09e203fc153027101f60c9807d03cd002e218843500fe086400581d5039a027a052c277061209ec03b81af029608341298106813f107421382130825004e132801280fb0b64105400b886e002c04f807f086a109c218829505c1002e005807d00fe05840e5809f023610d40528306800b086c002403f80f600fa042c085091102c620f80b1088100de206842d054a108a017c037005e063a058c40b059e10a2054c423080204641f140a584320bb200fc0f5003d021623c808508c9027e12f826107fd020604083eb05b20c840964083845604ea040c3e5054a0f7a03fc435074e048c1f3400d801a0ebc1e7811f07d901be13083f280db0a34244400b88660fdc005840280d70fc407e83e080d3058c13c4067843202d2028c051031d017e033805f08be020422e405f80ce021402f406788c211dc03f846e80cb06041d0406380ca01a4233406188f21224040847280bf020c235404b875a0c641cb4047822e048c202403d80de037a01cc1a1059a0122016c1d3074500ae000849e805304bc1ca402781fa0974135400f834205ac0fb800e804708c41158242804307940a08144801f012c1358267001e0182003c21905ba04b2000c001000d007e033803c802b086c023401384da050a008c27103110036006812502460f2a007c06b00d209aa006c105072d002609b814f00bd001611682b1056a060412a400383860a42000c005000600ac007800d03e200041c8838903e600441c7400180020d1c004832b000a0cbc19b8351013e0d3a006c3510046000419b822f06ae0d1c10c80090656048406c820480130014013802b01ca0034009400180120d24011835106ae086c13681b10302086c11c8157004e00b40048165031a003c0008005003e000c015831106120ad41588249048a07c400a8179089e04fc12581ed019a02a422a40158302086c002800300560344069824b00421142004c00906b6073c19b835704da07241a8834b069a0cfc0c980e904ca06b2009c1270189004601080a4801f0d6c004c00906ad00360028027001e004c015822901720394063400980120d4413e8029004e00ac016800d02ca064414381fb02d200540088432802b061c247400d801a0d441b3833901de0d8a008c1f900710036013802d001200540078171031e05d4008819504fa00a40158287035607ec0cb8063091605f4006848c80c70454004c011001e00540ca8149002200540ca819d00120d441b3812b06c500261a8821100120c240a6831105620a641a88219045609bc002832d06760cf40fc8063034e091c1228167019e05ea004c309029a075c0588009036a080c0368375014e0db2036c309029a08dc1a84009861e0abc18882b106a20864115800500120cc41bd832301ee083c12b8197048e0914133826901b603740c2806d02a902c60a38309029a0c3c1578351000a0a0419980b10669051e1a8822b02b20b541a281bb068503de184814d06a208ac254836e80470cbc002c00501ee05cc10b827d005600b4011828903f612540cd82d503fa06a40fa81f907160dcc0a3836a83530da40dd83708047001407b8173042e09f4015802d051207ec011834d036a0d22011c165004e00b40ba818d02d2080c0cd802306e207e41b9419b871207e41c84023843e029a002c17304060dd407b8217000a00ac016843f03f608ac0ac837b036a0db4011815703020804160838c82b3056411140f782e60044007801501ee066c1b340f782e603dc1b18011001e00540cd40f782e60044007801501ee066e0ca814983c205c207bc1e3042e095c103819d035203dc17f814906c903de1af821704de053415d80a706ba06d41b0819303360a0c0f480f7068105ce0b981c5068d087e0b782d082d3003c00a8453091605a42484173869e0d4c10b8173040e06740958380840f004400a819482e7085c1a7835306a2088411581f9030e05cc11b41c5842e09f41458357042e087c1128115840e07c40e2820f03fa04541b88385028e07dc1c1411583e207e40fa811506e5083e1bc81f906ed081e0f88029002200540168387044a081c1c68147041d0896013800f002a00b40c78170843f00ac01681fb092907160148011002a00b40ca81c50355085e1ad81c30052004400a802d03a6083a109c19305f9083e0d581948407004400a81a9032901ee03d823c81df07e4115821f04ae0b8418f820301f60a64077420783ea0df2102c24705e20be20ecc1d9088502ce059844683b30f6406c83d0822311e424981d9091d042e088810a83fb064c17540bd846a02f20f7c12305f1066607f847e812f098c04b417b83c60812083c285020d025e119809682d7096c0bd40b381660ff20adc29f042d04ae12b823705e60522084c26107f103ce0ad80f281f7095c17a823681f3089412682cb041d03ce11a8222817b095c13f40b38892110c10c80b30361) (ReplayFast.packedGroup 5 0x74c0054023800e0e5200fc0290735007609b801c803302b4012401785d20ea2009c05d00fd001e07f800703a6009c0098089011e016402f4013802e001c08981d30025005e00381bf03a2007c0118197005e00d40278033010e022c04680cb0132014c024807108c611a422d848708e200640228016805f008c042800703a606fc0e8801f0046120c01b803900e6016c0178111008d00e601f80b9021d00de093808100d9007e00381bf006e00cc00381d1010e022c044808d00a2007c0858126803f008c024847108d2116c23e847b090a010c02b80d5003e005e0d98016806f001c0e9804d03a2071c059803900ea008c01b8482809b008c00381d300c2009e00381130027008c0e381d1090602cc00980d900d2111405080268093020410a800c808f10cc18b83e68087010c02684588073095c084403781b202cc06780128063030c04e40238062008c1474031837e001a013c3fb07ea0fc403483fc8047074c003401380d61052003c013000e0f8a007c1f704220bc4033400780260fb40038013001e07341f2804905b20c4c0114007800e0f84009c007001e004c2078423024609e4184827b0062106c18580f100ea100409a810a8027009c003807d0026003c0e6842d088a00e40c184408063073400740278026001c03e818b061209ec024800f039a10a40c5830904f601240e6831301c6060c075842a8027001c20b8007001e062c184827b039a10440c980a303fe082400983f0801f003c1f1800f07da003c00383ef07c2029c18d829300470ba41f4400f800e02cc007840f08461084063809e801f02cc003807d001e105c22280a703420c74157802707f5003e0c5830f06120abc0a680a7082a068401383f0800f075405a80070396003c018806e801f1094069842e800f003c0e580b3006e008c0528047000e1104202842d0136020a007c1cb016600dc114815d016a05d405c80bb093a003c011c41b00ee107a007c02302ca097c13f831d06420abc071805503420774052800f03b502961f2810107d9003e12f80a506b20d54007843c80ab1114080842a806f02cc0e5803700a9029612f818b061204040a6825107a901be20f83cd07c6047c115842300de038203bc15d045201dc05d8423080202a410c80a480ef0314211403183ae0a340068129000e10b4220808300ea00c403b810d080900c601880c108f5001e00380d08103011c1ee811d07d9015620d84230812107c02a80f905c100de04080b1025a0c6c0af829303de00da069c3d1088608741f7811f03ae04a4224828d05f2034c18480a504f6101c1868075021900fe01880e7007d03661f283f501fa))) (q (ReplayFast.packedGroup 4 0x9c002400983ae0022005c00b03aa005407f82870905002e00583a1075e0eb405980bd06360a4c00b4011800e0e7400d81d303a2071c1d083a5075e0ec405580688017002c00181328017008c01281c303aa07340058007075e0e9400883a080370e8c00d83b1075e0e741d5812d06360a4c0648396803707541d083af075607341d28219060a00b2006c129001a1222008c21106220ac415a821903060a6c09e824f002100661d983c502820ee2001c00305110056003804a801f007c1d84005800a0e7a004c1c3001500161d783ad000a087c05e83a0800b0ec40048329064e0f241d08157045a019410d800f072a074c1db8005058e0ad40f5815f057a0a4c16f82ef054a091412483bd036e10cc0ed81df04ee05b400a81a3033e02fc00c40058482055c1168177028200141e1400f801e074c1db400f84da055c116821b001e0f0c010814102ee0b240f582e505de025c0668248801f08ec002c00505ae0a940e683bc80130ebc1d08157045a019410d802b00520b440bf800f0622069416182b5056205440bb801b003a09cc004402b80ca0e841d38157045a086c0db81bd05a20c4418482b5056209ec0bb8245027e07c40fb81ed076a0a941dd4029834205fa000c001016d009e013802a80030004013c0070649009600383aa8017) (q (ReplayFast.packedGroup 2 0x75c081801501fe00240018001001e0664048808d01260254236847508ce115c02b80630076010403c40018016005407f8009000607040df813100f6009400b8013000a08fc05780310001005e005801501fe002400181c1004a06fc00b8013800a08a4009848100320eb401e80fa802f01ec09880d7047e) (ReplayFast.packedGroup 0 0x8800100060032000c0070016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9647 : (runProg 5 (evenMask 217) (s9647,get4 s9647 0) p9647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h110 h111 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have good : Claims4 f s9647 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R u53 Z2725 53),(R (R Z5512 u32 32) u96 96),(R u65 Z20 65)⟩,⟨Z655,(R Z3233 u64 64),(R Z7717 u64 64),Z655⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z3860,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2033,(R Z4658 u120 120),Z2033,Z2033⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u53 Z2759 53),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u68 (R u65 Z117 65) 68)⟩,⟨Z887,Z3425,Z887,Z887⟩,⟨Z1518,Z3885,Z1518,Z1518⟩,⟨Z2248,(R (R (R Z4827 u32 32) u78 78) u96 96),Z2248,Z2248⟩⟩,⟨⟨(R u4 Z339 4),(R u117 Z2847 117),(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),(R u4 Z339 4)⟩,⟨Z1098,Z3672,Z1098,Z1098⟩,⟨Z1782,(R Z4322 u91 91),Z1782,Z1782⟩,⟨(R u111 (R u79 Z2436 79) 111),(R (R (R Z4891 u78 78) u114 114) u124 124),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩⟩,⟨⟨(R Z515 u15 15),(R u57 Z3012 57),(R (R Z7133 u46 46) u110 110),(R Z515 u15 15)⟩,⟨(R (R Z1230 u96 96) u120 120),Z3762,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u117 Z1905 117),Z4482,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u111 Z2485 111),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩⟩,⟨⟨⟨Z35,(R u53 Z2731 53),(R (R Z5589 u32 32) u96 96),Z35⟩,⟨(R u111 (R u79 Z738 79) 111),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u111 (R u79 Z738 79) 111)⟩,⟨(R (R Z1495 u89 89) u125 125),Z3873,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2046,(R (R Z4686 u114 114) u126 126),Z2046,Z2046⟩⟩,⟨⟨(R u68 Z165 68),(R u117 Z2789 117),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u68 Z165 68)⟩,⟨Z966,Z3495,Z966,Z966⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R Z4039 u78 78) u124 124),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u106 Z2269 106),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u4 Z351 4),(R Z2883 u64 64),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u4 Z351 4)⟩,⟨Z1128,Z3683,Z1128,Z1128⟩,⟨Z1813,(R (R Z4426 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u111 Z2441 111),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z3074 u58 58) u64 64),(R Z7256 u64 64),(R u4 Z563 4)⟩,⟨(R u57 Z1239 57),Z3803,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1937,(R Z4530 u114 114),Z1937,Z1937⟩,⟨(R Z2582 u58 58),(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u117 Z2740 117),(R (R Z5600 u32 32) u96 96),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u111 (R u79 Z747 79) 111),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R Z7842 u64 64),(R u111 (R u79 Z747 79) 111)⟩,⟨(R (R Z1499 u89 89) u125 125),Z3877,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2082 u120 120),(R (R Z4714 u120 120) u126 126),(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨(R u68 Z169 68),(R u53 Z2817 53),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),Z3566,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u79 Z1593 79),Z4222,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩⟩,⟨⟨(R u68 Z378 68),(R u57 Z2927 57),Z6425,(R u68 Z378 68)⟩,⟨Z1132,Z3729,Z1132,Z1132⟩,⟨(R u4 Z1837 4),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R (R Z5126 u32 32) u96 96),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨(R u68 Z583 68),(R u57 (R u53 Z3122 53) 57),(R Z7361 u64 64),(R u68 Z583 68)⟩,⟨(R Z1310 u58 58),Z3827,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z1972 u110 110),(R Z4598 u114 114),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2666,(R (R (R Z5432 u32 32) u91 91) u96 96),Z2666,Z2666⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u53 Z2755 53),(R (R Z5607 u32 32) u96 96),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z810 u78 78) u96 96),Z3353,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1507,Z3881,Z1507,Z1507⟩,⟨Z2193,(R (R (R Z4797 u78 78) u90 90) u126 126),Z2193,Z2193⟩⟩,⟨⟨(R u68 Z174 68),(R u53 Z2822 53),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),Z3596,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1698 65),(R Z4266 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z4875 u78 78),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩⟩,⟨⟨(R u65 Z415 65),(R u57 Z3001 57),Z6995,(R u65 Z415 65)⟩,⟨Z1186,Z3739,Z1186,Z1186⟩,⟨(R u53 Z1879 53),(R (R (R Z4463 u32 32) u96 96) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2472,(R (R Z5246 u32 32) u96 96),Z2472,Z2472⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z7485 u46 46) u64 64) u110 110),(R Z620 u15 15)⟩,⟨Z1363,Z3837,Z1363,Z1363⟩,⟨Z2000,(R Z4634 u120 120),Z2000,Z2000⟩,⟨Z2677,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z2677,Z2677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u53 Z2726 53),(R (R Z5514 u32 32) u96 96),(R u65 Z22 65)⟩,⟨Z658,(R (R Z3234 u47 47) u64 64),(R (R (R Z7729 u46 46) u64 64) u110 110),Z658⟩,⟨Z1447,Z3861,Z1447,Z1447⟩,⟨Z2038,(R Z4674 u114 114),Z2038,Z2038⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u53 Z2760 53),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u68 (R u65 Z118 65) 68)⟩,⟨Z940,Z3428,Z940,Z940⟩,⟨Z1519,Z3943,Z1519,Z1519⟩,⟨Z2249,(R (R (R Z4829 u32 32) u78 78) u96 96),Z2249,Z2249⟩⟩,⟨⟨(R u4 Z340 4),(R u117 Z2848 117),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u4 Z340 4)⟩,⟨Z1113,Z3675,Z1113,Z1113⟩,⟨Z1787,(R Z4326 u91 91),Z1787,Z1787⟩,⟨(R u111 (R u79 Z2437 79) 111),(R (R Z4895 u78 78) u124 124),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩⟩,⟨⟨(R u4 Z548 4),(R u57 Z3013 57),(R Z7136 u64 64),(R u4 Z548 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z3780,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u117 Z1907 117),(R Z4490 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u53 Z2732 53),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z7817 u64 64),(R u111 (R u79 Z740 79) 111)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3874,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2053,(R Z4694 u120 120),Z2053,Z2053⟩⟩,⟨⟨(R u68 Z166 68),(R u53 Z2808 53),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u68 Z166 68)⟩,⟨(R u4 Z980 4),Z3505,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1566,(R (R Z4138 u32 32) u96 96),Z1566,Z1566⟩,⟨(R Z2293 u124 124),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),(R u57 Z2920 57),(R Z5689 u120 120),(R u4 Z352 4)⟩,⟨Z1129,Z3684,Z1129,Z1129⟩,⟨Z1816,(R (R Z4434 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u111 (R u79 Z2442 79) 111),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z3075 u58 58) u64 64),(R (R Z7303 u46 46) u110 110),(R u4 Z564 4)⟩,⟨(R u57 Z1242 57),Z3806,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1945 u46 46),(R Z4538 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2639,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),Z2639,Z2639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u117 Z2741 117),(R (R Z5601 u32 32) u96 96),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u111 (R u79 Z750 79) 111),Z3331,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1500,Z3878,Z1500,Z1500⟩,⟨(R u57 Z2095 57),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u68 Z170 68),(R u53 Z2818 53),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),Z3575,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1594,(R Z4230 u114 114),Z1594,Z1594⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z4858 u78 78),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩⟩,⟨⟨(R u68 Z379 68),(R u57 Z2928 57),(R Z6883 u64 64),(R u68 Z379 68)⟩,⟨Z1135,Z3733,Z1135,Z1135⟩,⟨(R u68 Z1848 68),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R (R Z5238 u32 32) u96 96),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨(R u68 Z587 68),(R u57 (R u53 Z3123 53) 57),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u68 Z587 68)⟩,⟨(R Z1311 u58 58),Z3829,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z1976 u110 110),(R Z4606 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2667,(R (R (R Z5434 u32 32) u91 91) u96 96),Z2667,Z2667⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u53 Z2756 53),(R (R Z5617 u32 32) u96 96),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u1 Z814 1),Z3355,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1508,Z3882,Z1508,Z1508⟩,⟨(R Z2212 u47 47),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩⟩,⟨⟨(R u1 Z186 1),(R u117 Z2843 117),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u1 Z186 1)⟩,⟨(R u117 Z1062 117),Z3620,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1734 u42 42),(R (R Z4290 u90 90) u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u111 Z2432 111),(R Z4878 u78 78),(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u65 Z418 65),(R u57 Z3002 57),(R Z7000 u64 64),(R u65 Z418 65)⟩,⟨Z1189,Z3756,Z1189,Z1189⟩,⟨(R u53 Z1885 53),(R (R Z4466 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5303 u120 120),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z3182 u46 46) u64 64),(R Z7651 u64 64),(R u79 Z637 79)⟩,⟨Z1364,Z3841,Z1364,Z1364⟩,⟨(R Z2001 u47 47),(R Z4638 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u53 Z2728 53),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u65 Z23 65)⟩,⟨Z664,(R (R Z3259 u123 123) u125 125),(R Z7740 u64 64),Z664⟩,⟨Z1469,Z3866,Z1469,Z1469⟩,⟨Z2042,(R (R Z4678 u114 114) u120 120),Z2042,Z2042⟩⟩,⟨⟨(R u4 Z158 4),(R u53 Z2761 53),(R (R Z5624 u32 32) u96 96),(R u4 Z158 4)⟩,⟨Z956,Z3441,Z956,Z956⟩,⟨Z1520,(R (R (R Z4000 u32 32) u78 78) u96 96),Z1520,Z1520⟩,⟨Z2259,(R (R (R Z4830 u32 32) u78 78) u96 96),Z2259,Z2259⟩⟩,⟨⟨(R u4 Z341 4),(R Z2880 u64 64),(R (R (R (R Z5650 u32 32) u96 96) u124 124) u126 126),(R u4 Z341 4)⟩,⟨Z1123,Z3680,Z1123,Z1123⟩,⟨Z1789,(R Z4334 u91 91),Z1789,Z1789⟩,⟨(R u111 Z2438 111),(R Z4897 u78 78),(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u4 Z551 4),(R u57 Z3015 57),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u4 Z551 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z3787,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1924,(R Z4498 u120 120),Z1924,Z1924⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u53 Z2735 53),(R (R (R Z5596 u32 32) u96 96) u126 126),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u111 (R u79 Z741 79) 111),(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z7832 u64 64),(R u111 (R u79 Z741 79) 111)⟩,⟨(R Z1497 u125 125),Z3875,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2079 u120 120),(R Z4698 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩⟩,⟨⟨(R u68 Z167 68),(R u53 Z2809 53),(R (R (R Z5630 u32 32) u96 96) u126 126),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),Z3534,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1568,(R Z4190 u90 90),Z1568,Z1568⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩⟩,⟨⟨(R u4 Z353 4),(R u57 Z2921 57),(R Z5734 u120 120),(R u4 Z353 4)⟩,⟨Z1130,Z3691,Z1130,Z1130⟩,⟨Z1817,(R (R Z4438 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u111 (R u79 Z2443 79) 111),(R (R Z5118 u32 32) u96 96),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩⟩,⟨⟨(R u4 Z566 4),(R u57 (R u53 Z3110 53) 57),(R Z7352 u64 64),(R u4 Z566 4)⟩,⟨(R u57 Z1248 57),Z3823,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1948 u46 46),(R Z4542 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2660 u113 113) u123 123),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R Z5605 u32 32) u96 96) u124 124),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u111 (R u79 Z751 79) 111),Z3337,(R (R (R Z7851 u46 46) u64 64) u110 110),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1505,Z3879,Z1505,Z1505⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩⟩,⟨⟨(R u68 Z171 68),(R u53 Z2820 53),(R (R (R Z5636 u32 32) u96 96) u126 126),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),Z3589,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u79 Z1595 79),(R Z4242 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 Z2429 111),(R Z4871 u78 78),(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u1 Z389 1),(R (R u57 Z2929 57) u58 58),Z6965,(R u1 Z389 1)⟩,⟨Z1137,Z3735,Z1137,Z1137⟩,⟨(R u68 Z1851 68),(R (R (R Z4461 u32 32) u96 96) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R (R Z5239 u32 32) u96 96),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨Z599,(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7443 u64 64),Z599⟩,⟨Z1347,Z3830,Z1347,Z1347⟩,⟨Z1977,(R Z4610 u124 124),Z1977,Z1977⟩,⟨Z2668,(R (R (R Z5435 u32 32) u91 91) u96 96),Z2668,Z2668⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u53 Z2757 53),(R (R Z5618 u32 32) u96 96),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z859 u89 89) u113 113),Z3357,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1510,Z3883,Z1510,Z1510⟩,⟨Z2242,(R (R (R Z4813 u32 32) u78 78) u96 96),Z2242,Z2242⟩⟩,⟨⟨(R Z302 u15 15),(R u117 Z2844 117),(R (R (R Z5645 u32 32) u96 96) u126 126),(R Z302 u15 15)⟩,⟨(R u117 Z1064 117),Z3633,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1736 u42 42),(R (R Z4302 u90 90) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u111 Z2433 111),(R (R Z4880 u78 78) u124 124),(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R u57 Z3003 57),(R (R Z7064 u46 46) u110 110),(R (R Z487 u78 78) u90 90)⟩,⟨Z1192,Z3758,Z1192,Z1192⟩,⟨(R u117 Z1900 117),Z4470,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z641 79),Z3211,(R Z7696 u64 64),(R u79 Z641 79)⟩,⟨Z1398,Z3854,Z1398,Z1398⟩,⟨(R u111 Z2008 111),(R Z4650 u114 114),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2721 53),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u53 Z2729 53),(R (R Z5520 u32 32) u96 96),(R u65 Z34 65)⟩,⟨(R u111 (R u79 Z735 79) 111),(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7758 u64 64),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1472,Z3868,Z1472,Z1472⟩,⟨Z2044,(R (R Z4682 u114 114) u124 124),Z2044,Z2044⟩⟩,⟨⟨(R u68 Z164 68),(R u53 Z2762 53),(R (R Z5625 u32 32) u96 96),(R u68 Z164 68)⟩,⟨(R Z964 u91 91),Z3469,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R Z4037 u78 78) u124 124),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R Z2264 u42 42),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R u4 Z345 4),(R Z2881 u64 64),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u4 Z345 4)⟩,⟨Z1125,Z3682,Z1125,Z1125⟩,⟨Z1808,(R (R Z4422 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u111 (R u79 Z2440 79) 111),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3073 u58 58) u64 64),(R Z7247 u64 64),(R u4 Z554 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z3801,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1925,(R Z4502 u124 124),Z1925,Z1925⟩,⟨(R Z2581 u58 58),(R (R (R Z5345 u32 32) u90 90) u96 96),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u53 Z2736 53),(R (R Z5599 u32 32) u96 96),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u111 (R u79 Z744 79) 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u111 (R u79 Z744 79) 111)⟩,⟨(R (R Z1498 u89 89) u125 125),Z3876,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R Z2081 u120 120),(R Z4702 u126 126),(R Z2081 u120 120),(R Z2081 u120 120)⟩⟩,⟨⟨(R u68 Z168 68),(R u53 Z2810 53),(R (R Z5631 u32 32) u96 96),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),Z3550,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1571,(R (R Z4202 u32 32) u96 96),Z1571,Z1571⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩⟩,⟨⟨(R u68 Z377 68),(R u57 Z2926 57),Z6077,(R u68 Z377 68)⟩,⟨Z1131,Z3716,Z1131,Z1131⟩,⟨(R u4 Z1822 4),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u111 Z2444 111),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u68 Z574 68),(R u57 (R u53 Z3116 53) 57),(R (R Z7358 u46 46) u110 110),(R u68 Z574 68)⟩,⟨Z1299,Z3826,Z1299,Z1299⟩,⟨(R Z1971 u110 110),Z4590,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2661 u113 113) u123 123),(R (R (R Z5351 u32 32) u90 90) u96 96),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u53 Z2754 53),(R (R (R Z5606 u32 32) u96 96) u126 126),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z780 u15 15),Z3341,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1506,Z3880,Z1506,Z1506⟩,⟨Z2189,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z2189,Z2189⟩⟩,⟨⟨(R u68 Z172 68),(R u53 Z2821 53),(R (R Z5637 u32 32) u96 96),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),Z3591,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u1 Z1663 1),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2430 111),(R (R Z4873 u78 78) u124 124),(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨(R u1 Z398 1),(R u57 Z3000 57),(R Z6991 u64 64),(R u1 Z398 1)⟩,⟨Z1177,Z3738,Z1177,Z1177⟩,⟨(R u53 Z1874 53),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2454,(R (R (R Z5245 u32 32) u96 96) u126 126),Z2454,Z2454⟩⟩,⟨⟨Z609,(R (R Z3180 u58 58) u64 64),(R (R Z7449 u46 46) u110 110),Z609⟩,⟨Z1353,Z3833,Z1353,Z1353⟩,⟨(R Z1998 u47 47),(R Z4626 u114 114),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2671,(R (R (R Z5436 u32 32) u91 91) u96 96),Z2671,Z2671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u53 Z2758 53),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u68 (R u65 Z115 65) 68)⟩,⟨Z882,Z3385,Z882,Z882⟩,⟨Z1517,Z3884,Z1517,Z1517⟩,⟨Z2247,(R (R (R Z4826 u32 32) u78 78) u96 96),Z2247,Z2247⟩⟩,⟨⟨Z330,(R u117 Z2845 117),(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z330⟩,⟨Z1090,Z3644,Z1090,Z1090⟩,⟨Z1765,(R (R (R Z4318 u32 32) u91 91) u96 96),Z1765,Z1765⟩,⟨(R u111 (R u79 Z2434 79) 111),(R (R Z4889 u78 78) u114 114),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩⟩,⟨⟨(R Z514 u15 15),(R u57 Z3011 57),(R (R Z7078 u46 46) u110 110),(R Z514 u15 15)⟩,⟨(R Z1203 u32 32),Z3761,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u117 Z1903 117),Z4478,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z5340 u32 32) u90 90) u96 96),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨Z653,(R (R Z3232 u47 47) u64 64),(R Z7704 u64 64),Z653⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z3858,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨Z2032,(R Z4652 u114 114),Z2032,Z2032⟩,⟨(R u53 Z2724 53),(R Z5474 u91 91),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9647 ok9647)
