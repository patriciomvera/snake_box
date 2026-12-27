import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32221 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162395) (lf 286725) (lf 286725)) (node (lf 105014166282391) (lf 14362001436) (lf 105014166282391) (lf 105014166282391)) (node (lf 16912982202) (lf 138553901154406) (lf 16912982202) (lf 16912982202)) (node (lf 6510321753) (lf 138003205570648) (lf 6510321753) (lf 6510321753))) (node (node (lf 9597722763) (lf 3260743) (lf 9597722763) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 139648580960286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 8855473108646722584676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909421) (lf 6936642382528994508814) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 34637770711055) (lf 139649654702126) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174932113) (lf 1022413882503069718) (lf 16174932113) (lf 16174932113)) (node (lf 17114718383) (lf 6789095455934860443670) (lf 17114718383) (lf 17114718383))) (node (node (lf 85232590957989897477251090) (lf 15301927012) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 34638307581975) (lf 125356808634426) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 1022420480646676518) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566557) (lf 8117414157129253093408) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 10625473221738958618640) (lf 981897974504865820) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911309487) (lf 963883576398102606) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076773038304280612) (lf 8117234002149041668108) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017453136398098436) (lf 3178841) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879653541) (lf 1026907583170740254) (lf 11879653541) (lf 11879653541)) (node (lf 1908937) (lf 1022425976460066828) (lf 1908937) (lf 1908937)) (node (lf 2056431) (lf 693632414249074702) (lf 2056431) (lf 2056431))) (node (node (lf 83572884127876) (lf 229381) (lf 83572884127876) (lf 83572884127876)) (node (lf 7010555477762724118670) (lf 13825065012) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 1022418280818081818) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 8117414151631694954518) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 981902375571374166) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515577) (lf 9298276008120105762874) (lf 1515577) (lf 1515577)) (node (lf 1126020867820175514) (lf 1130522265537675312) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17114808510) (lf 7010609516003201613862) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 319495) (lf 3260721) (lf 319495) (lf 319495)) (node (lf 11476983971) (lf 139646433230876) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 9150611994532729618510) (lf 4765294659) (lf 4765294659)) (node (lf 1071984270166999206) (lf 6493974566855176880140) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 96216999387275) (lf 3514795) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550791339) (lf 119858310889516) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 1022413881966198798) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 6936651393026784149524) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026205551489900678) (lf 11543814188) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849681) (lf 1080983764853276724) (lf 132503030849681) (lf 132503030849681)) (node (lf 120960776290452) (lf 1022413883174158368) (lf 120960776290452) (lf 120960776290452)) (node (lf 7852564533) (lf 7969822186842263846938) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237020685) (lf 1144040758250029158) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638710399003) (lf 131955220676686) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853197) (lf 1022425979681292348) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 990895278423507004) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646727) (lf 3359035) (lf 1646727) (lf 1646727)) (node (lf 1026915284316102788) (lf 9371765731446508404766) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 47834058006599) (lf 1135026961187078234) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404901) (lf 6936804511016068513804) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 11677368366) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1022408384810631188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 720657310548230164) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 12483338298) (lf 14563877015) (lf 14563877015)) (node (lf 12550824099) (lf 139650191573046) (lf 12550824099) (lf 12550824099)) (node (lf 118761685926086) (lf 1022408385884373028) (lf 118761685926086) (lf 118761685926086)) (node (lf 136904835801273) (lf 6494001599448057430048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52231030448159) (lf 1080959575597105180) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224218816401005428890) (lf 136354072559706) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 1044959920871243838) (lf 69825364451415) (lf 69825364451415)) (lf 3162383)))) (node (node (node (node (lf 548875) (lf 3375389) (lf 548875) (lf 548875)) (node (lf 105014032031887) (lf 15435874332) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 139654083887216) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 138003474006108) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 10403045515) (lf 3391821) (lf 10403045515) (lf 10403045515)) (node (lf 3825541159) (lf 8855364983772758523934) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 1022398488668962828) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 5903633721598635327502) (lf 909387) (lf 909387))) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122137102) (lf 1035923578652721198) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113263389507728) (lf 1022425977131155478) (lf 113263389507728) (lf 113263389507728)) (node (lf 13577312605488510992432) (lf 693636812295585814) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 102815008776331) (lf 16107217008) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015777091763) (lf 138550948364346) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 1022424878693253158) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 855771896439357472) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756950164884619280) (lf 117654187327516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866543) (lf 9150548944137946316878) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062977070778040484) (lf 6936651388628737638412) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 918828891447050372) (lf 3293529) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15637815465) (lf 9298185920734395400222) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 124803965763596) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 7010483402019495477262) (lf 1859755) (lf 1859755))) (node (node (lf 84023517438318590189256710) (lf 117656804573212) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715618958) (lf 15435874356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1130507970409906202) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 855766398881218582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025429) (lf 1117010364392734806) (lf 33537051025429) (lf 33537051025429)) (node (lf 11511025036863824265240) (lf 117661435084876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555817037) (lf 1044959919931719728) (lf 53332555817037) (lf 53332555817037)) (node (lf 8523849841) (lf 855775194974240806) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1368199) (lf 3424565) (lf 1368199) (lf 1368199)) (node (lf 55528894275619) (lf 1080990361923141660) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 9371927891819419615318) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198828687) (lf 3457381) (lf 113811198828687) (lf 113811198828687)) (node (lf 6862972516324592599178) (lf 131952938975276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285601153036) (lf 1022424877082640398) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980517101) (lf 6493947549655459119124) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797335) (lf 95666437881902) (lf 2214797335) (lf 2214797335)) (node (lf 1080961229026328744) (lf 138546787385396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 1130506871300915232) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 7969840201240773361690) (lf 8523800679) (lf 8523800679))) (node (node (lf 85837127663781805736280076) (lf 10603446300) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178115550791936065562) (lf 119861129461846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553297944780) (lf 1022438074309378108) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178761) (lf 990910671586295896) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646725) (lf 3506491) (lf 1646725) (lf 1646725)) (node (lf 88858040197222780681601030) (lf 9150422816960100646942) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 9372063002007264231514) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 828739303558807564) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187983) (lf 3408241) (lf 1187983) (lf 1187983)) (node (lf 6936768500368374268044) (lf 102266258800686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879339945998) (lf 1022421578950361108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927727) (lf 6936804515414115024916) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 13691314252) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286613) (lf 9150548930943806783542) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211594469526) (lf 1022421580024102948) (lf 118211594469526) (lf 118211594469526)) (node (lf 136904768684216) (lf 6789194540624220913696) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 34636696870927) (lf 126450682724380) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504349) (lf 15435874400) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451359) (lf 124807723860036) (lf 69825364451359) (lf 69825364451359)) (lf 3293455)))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 855771900802187414) (lf 17046683676) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638576082975) (lf 963882476886474828) (lf 34638576082975) (lf 34638576082975)) (node (lf 811075) (lf 5903597691702104670220) (lf 811075) (lf 811075))) (node (node (lf 13624369291) (lf 3539277) (lf 13624369291) (lf 13624369291)) (node (lf 7046766629) (lf 8412679154799943008286) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1130491476795719692) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 7010438366023221690382) (lf 614443) (lf 614443))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 97318524510351) (lf 12214255668) (lf 97318524510351) (lf 97318524510351)) (node (lf 131955087179920) (lf 137998776385558) (lf 131955087179920) (lf 131955087179920)) (node (lf 16175177905) (lf 7010483406417541988374) (lf 16175177905) (lf 16175177905))) (node (node (lf 120409073868939) (lf 16912523388) (lf 120409073868939) (lf 120409073868939)) (node (lf 101717107859607) (lf 9371873833230728282170) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 124805710594086) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104999932092) (lf 990879885260718112) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 565253) (lf 3506477) (lf 565253) (lf 565253)) (node (lf 10805821592) (lf 1026940568519524380) (lf 10805821592) (lf 10805821592)) (node (lf 140200551833759) (lf 8855419053356566134862) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 5903651734897633214476) (lf 1892455) (lf 1892455))) (node (node (lf 43433863553039) (lf 3440987) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959791659) (lf 94564442865708) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 1022399588314824718) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 828740403070435342) (lf 1941613) (lf 1941613))) (node (node (lf 118208171548823) (lf 125353386082332) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 17046683700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564352197) (lf 1022438072027676698) (lf 14564352197) (lf 14564352197)) (node (lf 1859795) (lf 6789122479731647971354) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569883) (lf 1144034161180262490) (lf 51131384569883) (lf 51131384569883)) (node (lf 136901614297257) (lf 126457528238156) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398229021) (lf 1022425979412856888) (lf 51133398229021) (lf 51133398229021)) (node (lf 8523751521) (lf 855780692532379696) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 335889) (lf 3424567) (lf 335889) (lf 335889)) (node (lf 88255274414891845003001860) (lf 94568603549726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1135024762163822678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 720652912501719052) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581174406) (lf 3457383) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 90671650296583557193433100) (lf 8043744281021662281772) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849485) (lf 1022438071222370318) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 8117261028144852451348) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410069) (lf 1144009971924451374) (lf 3825410069) (lf 3825410069)) (node (lf 1466419) (lf 9371783759039157452854) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1022425977802244128) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 855768597904474138) (lf 7986798647) (lf 7986798647))) (node (node (lf 18144022454287) (lf 1144001175226662940) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559963) (lf 131955757547606) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034719) (lf 1044959920737026108) (lf 53332690034719) (lf 53332690034719)) (lf 3293449))) (node (node (node (lf 1384601) (lf 3547567) (lf 1384601) (lf 1384601)) (node (lf 127005338443943) (lf 113260301500446) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151171) (lf 1117018059967332448) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803273) (lf 846753702068322316) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11879587985) (lf 3424627) (lf 11879587985) (lf 11879587985)) (node (lf 8707709974640019669132) (lf 113261375242286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893165199) (lf 1022438071625023508) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 7010609506107596963860) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337364) (lf 8486529194683838267446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438467608) (lf 1130522264732368932) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 6936804522011184791584) (lf 1040507) (lf 1040507))) (node (node (lf 52228882882575) (lf 100062001020956) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860061) (lf 17046683744) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364353055) (lf 1022438074980466758) (lf 69825364353055) (lf 69825364353055)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 53328528793629) (lf 1035940071326973980) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216672815) (lf 1135019264605683788) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 6493920523659648335884) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3457359) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11342766245) (lf 8855419026968287068190) (lf 11342766245) (lf 11342766245)) (node (lf 1646789) (lf 1022418279878557708) (lf 1646789) (lf 1646789)) (node (lf 2056429) (lf 6493947546356924235790) (lf 2056429) (lf 2056429))) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458762415) (lf 12482723892) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586627) (lf 1022407285701640218) (lf 6107586627) (lf 6107586627)) (node (lf 958547) (lf 6936768487716607623190) (lf 958547) (lf 958547))) (node (node (lf 981886983952621706) (lf 17046683655) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 855785096552530070) (lf 1144016568389992506) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 121510733439131) (lf 1022420481317765168) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523604031) (lf 8117396144929766834212) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1613957) (lf 3522863) (lf 1613957) (lf 1613957)) (node (lf 2617548835) (lf 126450683084828) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298398) (lf 1080977167783559246) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108203214782563297027211302) (lf 7010456379322219577356) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370651179753903570950) (lf 3342685) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11611234467) (lf 837764095133827116) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 1130491476929937422) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 8117423154432903200782) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782210711) (lf 136347495137287) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 981902372551442484) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832836757) (lf 1044959918455324698) (lf 14832836757) (lf 14832836757)) (node (lf 8121131109) (lf 8117288053041151606810) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477261) (lf 139647037456480) (lf 33537319477261) (lf 33537319477261)) (node (lf 136351858475160) (lf 139651667968076) (lf 136351858475160) (lf 136351858475160)) (node (lf 68725987057693) (lf 138001058086968) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121098337) (lf 891813887597920312) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 79791760605869320014184452) (lf 3227961) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 774711505958748292) (lf 1026907583170379806) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15369576645) (lf 9298194958719975735382) (lf 15369576645) (lf 15369576645)) (node (lf 108807456308923179341512744) (lf 6936723446222775697420) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214731791) (lf 3309929) (lf 2214731791) (lf 2214731791)) (node (lf 90673421238059478307602444) (lf 9371927868729675431980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832738445) (lf 1022399588717477908) (lf 14832738445) (lf 14832738445)) (node (lf 15906480301) (lf 6789122476433113088020) (lf 15906480301) (lf 15906480301))) (node (node (lf 5973155865) (lf 12214902838) (lf 5973155865) (lf 5973155865)) (node (lf 3959873587) (lf 12214599734) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1130524463487221792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121032761) (lf 6789140497428692369440) (lf 8121032761) (lf 8121032761))) (node (node (lf 34636831121431) (lf 963864884028997660) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911211163) (lf 14630518874) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 1022435875420307518) (lf 69825498701903) (lf 69825498701903)) (lf 3244301))) (node (node (node (lf 1138699) (lf 3293509) (lf 1138699) (lf 1138699)) (node (lf 6715398561535624495238) (lf 126454441230366) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7896134315035445444742) (lf 1135033558256894048) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855486620552901755048) (lf 990868890144440332) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 34637904994343) (lf 126455514972206) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071970524325265550) (lf 1022405086409916438) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718439) (lf 855765299369590804) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738740763) (lf 1089632) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772796951) (lf 113262180548666) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691900407449987383320) (lf 1022413883576811558) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089211) (lf 828750298675085344) (lf 2089211) (lf 2089211))) (node (node (lf 88521357615255) (lf 1026922976333217820) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570745373) (lf 138553766936676) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051105) (lf 1044959921408114758) (lf 53332690051105) (lf 53332690051105)) (lf 3227927))))) (node (node (node (node (node (lf 90119) (lf 3195163) (lf 90119) (lf 90119)) (node (lf 105014166282383) (lf 14630469660) (lf 105014166282383) (lf 105014166282383)) (node (lf 138551150198956) (lf 139653412798566) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555800609) (lf 1044959922616074328) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 10403029131) (lf 3293511) (lf 10403029131) (lf 10403029131)) (node (lf 1384489) (lf 7896134291938117009438) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9150621013826612281444) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 8117234003248553295886) (lf 893027) (lf 893027))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 91276186993368266130636814) (lf 927837187193028654) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16174915785) (lf 1022418280549646358) (lf 16174915785) (lf 16174915785)) (node (lf 16040714415) (lf 6936669408524805292054) (lf 16040714415) (lf 16040714415))) (node (node (lf 85232590957989897477251082) (lf 15436128358) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104730989123407855654) (lf 126456320278586) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885001) (lf 1130506871703568422) (lf 16711885001) (lf 16711885001)) (node (lf 8389566525) (lf 846764697184600096) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 113256140750876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309471) (lf 8412679181188222074958) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076771388835266596) (lf 666609716973174796) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552868493) (lf 3211609) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416524453) (lf 1144001175227203614) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 1022435872064864268) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 6493974567954688507918) (lf 1958091) (lf 1958091))) (node (node (lf 1237015) (lf 1089564) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 14362001460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 1022420479841370138) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 846759199626461206) (lf 811091) (lf 811091))) (node (node (lf 33537319477275) (lf 117656804655190) (lf 33537319477275) (lf 33537319477275)) (node (lf 31339772813353) (lf 9372062984415078187066) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224362949183415074970) (lf 1022438073504071728) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204511707326) (lf 8117414160427787976742) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 581639) (lf 3309873) (lf 581639) (lf 581639)) (node (lf 12013887651) (lf 1080989262411497500) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 9372081009808703979598) (lf 13356277955) (lf 13356277955)) (node (lf 1044962122311188646) (lf 6789122472035066576908) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 96217938927759) (lf 3375461) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745452171) (lf 11543511084) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 1022418280012775438) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 8117243013746342936596) (lf 8389500973) (lf 8389500973))) (node (node (lf 7896026205551422750854) (lf 11543830572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 1144034160575987764) (lf 132503030833321) (lf 132503030833321)) (node (lf 118761350267028) (lf 1130500274231050272) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523817079) (lf 8117396139432208695322) (lf 8523817079) (lf 8523817079))) (node (node (lf 51131384569877) (lf 1144052852877934716) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 136353267253326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353243) (lf 1130512370738184252) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 8117450202418946539582) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 3391803) (lf 1187973) (lf 1187973)) (node (lf 1368103) (lf 102265185058846) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1144034160576036954) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 7010591487311040937996) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731956877) (lf 3506539) (lf 9731956877) (lf 9731956877)) (node (lf 130304007577765) (lf 100067235512366) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1022413882368851988) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 6936723450620822208532) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 12483354682) (lf 10805780629) (lf 10805780629)) (node (lf 12550824083) (lf 927841585239539766) (lf 12550824083) (lf 12550824083)) (node (lf 118761685926038) (lf 1022413883442593828) (lf 118761685926038) (lf 118761685926038)) (node (lf 16712007896) (lf 6936723457217891975200) (lf 16712007896) (lf 16712007896))) (node (node (lf 17044242358287) (lf 426012) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227823600260169882) (lf 138553095848026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938719) (lf 1022425980218163268) (lf 52232909938719) (lf 52232909938719)) (lf 3211535)))) (node (node (node (node (lf 286739) (lf 3473693) (lf 286739) (lf 286739)) (node (lf 105014031999119) (lf 16107044892) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 138555109113976) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 1044959922884509788) (lf 1859683) (lf 1859683))) (node (node (lf 11476787339) (lf 3440973) (lf 11476787339) (lf 11476787339)) (node (lf 7046766631) (lf 9371873817837565493278) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1022399588180606988) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 6493929531958414721038) (lf 909355) (lf 909355))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 91277957943849737030778894) (lf 1135002771931267118) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080977173958426768) (lf 1022435872735952918) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16175194345) (lf 6493974572352735019030) (lf 16175194345) (lf 16175194345))) (node (node (lf 120407194820747) (lf 16107233392) (lf 120407194820747) (lf 120407194820747)) (node (lf 101717107957911) (lf 139650460008506) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 1022425978204897318) (lf 52233044189211) (lf 52233044189211)) (node (lf 139104127525053) (lf 891800693458386976) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 106501) (lf 3375405) (lf 106501) (lf 106501)) (node (lf 10625756950164750401552) (lf 1026938369496236060) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140200551866527) (lf 9298122896727891165262) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 7010438364923710062604) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 918828891648401540) (lf 3342681) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15637881001) (lf 9372062969021915398174) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 137998105296908) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 8117288046444081840142) (lf 2056363) (lf 2056363))) (node (node (lf 84023517546404981246148614) (lf 9060483100) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8781505959233624260750) (lf 16107044916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569923) (lf 1022424877887946778) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 990874387702579222) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069845) (lf 1144031962157006934) (lf 51129237069845) (lf 51129237069845)) (node (lf 94300641405253634983526424) (lf 119860458373196) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725987057755) (lf 1022420481854636088) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523849825) (lf 8560118009296671146032) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1630343) (lf 3473717) (lf 1630343) (lf 1630343)) (node (lf 55528894341157) (lf 1117019159478976540) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1026938369496318038) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 7305631306099873546252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6420178585566483398790) (lf 3359079) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 1022425976594284558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 6789095454835348815892) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410071) (lf 95666572099630) (lf 3825410071) (lf 3825410071)) (node (lf 1080961229026328720) (lf 139646433230900) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 1022421579755667488) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 8117414153830718210074) (lf 8523800663) (lf 8523800663))) (node (node (lf 85837127663780156267462668) (lf 981871586225405980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124557991190806554) (lf 14362083414) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034775) (lf 1130524465366270012) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 1044956066809102428) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253521) (lf 3522875) (lf 1253521) (lf 1253521)) (node (lf 88859811084653856798556166) (lf 9297996769550045495326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 9372081016405773746266) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803301) (lf 7010609501709550452748) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 837765194645454894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 1022424877485293588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 7010591491709087449108) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563942553) (lf 14362386518) (lf 14563942553) (lf 14563942553)) (node (lf 31339638464533) (lf 981884780768084022) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1022424878559035428) (lf 1777753) (lf 1777753)) (node (lf 136904768684216) (lf 6936768493214165762080) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 52228882915343) (lf 131948911951900) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860085) (lf 16107044960) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418639) (lf 138001863393348) (lf 69825364418639) (lf 69825364418639)) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (node (lf 855771900802187406) (lf 981896874993221660) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 69823216705583) (lf 981896875395989580) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 8117206980551277395980) (lf 1876195) (lf 1876195))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825606697) (lf 9371909846634584522782) (lf 3825606697) (lf 3825606697)) (node (lf 1646791) (lf 1022407284762116108) (lf 1646791) (lf 1646791)) (node (lf 109412288176133264657432618) (lf 8117243010447808053262) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155303) (lf 100062001020980) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1044959918186889238) (lf 1728595) (lf 1728595)) (node (lf 16175145137) (lf 7969714098252183502870) (lf 16175145137) (lf 16175145137))) (node (node (lf 837756402512576650) (lf 16912539772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015642841239) (lf 963872581281824826) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 137999850127398) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548160517701820) (lf 8560280130087163756576) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1155205) (lf 3522861) (lf 1155205) (lf 1155205)) (node (lf 10805821584) (lf 1135026961187029020) (lf 10805821584) (lf 10805821584)) (node (lf 140200551768223) (lf 9298140911126400680014) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273252903) (lf 6493947545257412608012) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 43433863536651) (lf 3473755) (lf 43433863536651) (lf 43433863536651)) (node (lf 3959808043) (lf 100067101294636) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 1022401787338113038) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 7010609502809062080526) (lf 7584194661) (lf 7584194661))) (node (node (lf 100615985488019) (lf 126450682527751) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494582086001678942224) (lf 113256140750900) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564352149) (lf 1130524463084568602) (lf 14564352149) (lf 14564352149)) (node (lf 1859763) (lf 6936696432321592819738) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 126452763508832) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297241) (lf 131955086458956) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605853) (lf 1022435875017654328) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389599345) (lf 990888681353740336) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 598033) (lf 3473719) (lf 598033) (lf 598033)) (node (lf 88255274414894044227608580) (lf 8043555122140730982430) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940559313576148996) (lf 1144031961552781398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755017) (lf 6936714439023520940044) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842271574514024582) (lf 3506535) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 90673421238059478307651620) (lf 963864884700430380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832738501) (lf 124804099981326) (lf 14832738501) (lf 14832738501)) (node (lf 15906676909) (lf 693635712783958036) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893717) (lf 1089588) (lf 5972893717) (lf 5972893717)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1022435873407041568) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 990876586725834778) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636831121435) (lf 94561490010140) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399648923) (lf 136353804124246) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001999) (lf 1130531062436134972) (lf 53332690001999) (lf 53332690001999)) (lf 3326217))) (node (node (node (lf 1646745) (lf 3178821) (lf 1646745) (lf 1646745)) (node (lf 100617059360931) (lf 117658348077086) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007486173379) (lf 1135032458745249888) (lf 127007486173379) (lf 127007486173379)) (node (lf 136905372803241) (lf 8117423153333391573004) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1319057) (lf 3506547) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488437388) (lf 117659421818926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714383) (lf 124804502634516) (lf 16040714383) (lf 16040714383)) (node (lf 17114734831) (lf 8117414150532183326740) (lf 17114734831) (lf 17114734831))) (node (node (lf 32437673631771) (lf 14630469639) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568025196665124454420) (lf 9150611981338590085174) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900407449987498008) (lf 1022438072698765348) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1007707) (lf 7010591498306157215776) (lf 1007707) (lf 1007707))) (node (node (lf 52231030431767) (lf 1135007169977434140) (lf 52231030431767) (lf 52231030431767)) (node (lf 33538661785629) (lf 126459138850916) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 1130524466037358662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 1117004865827602460) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823216672799) (lf 1144026463994642508) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 6789068428839538032652) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3490127) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653543) (lf 9150566932148176764958) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1022420478901846028) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 6936669404126758780942) (lf 1941707) (lf 1941707))) (node (node (lf 83417800140907063963435012) (lf 95666571690012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015105904783) (lf 927843783054671924) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586579) (lf 1022408385213284378) (lf 6107586579) (lf 6107586579)) (node (lf 958515) (lf 7969822184643240591382) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 17046757502) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 828762948696850582) (lf 8486529196882861523002) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733373595) (lf 1022424879364341808) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457101795695841518534718) (lf 8117423166527531106340) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 11208532131) (lf 131948912312348) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 1135020364117311566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777063) (lf 7969687071156861091852) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723237347941498886) (lf 3277151) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550774955) (lf 112161729380396) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 1022407284896333838) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 855762000834707470) (lf 8389501029) (lf 8389501029))) (node (node (lf 6715326495144419672198) (lf 10604290078) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526737) (lf 117654187327540) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564237461) (lf 1022407286104293408) (lf 14564237461) (lf 14564237461)) (node (lf 8121131061) (lf 720660609083113498) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521677) (lf 1035953267547095140) (lf 51129505521677) (lf 51129505521677)) (node (lf 1116994424628641944) (lf 117661569302606) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718491165) (lf 1044959920468590648) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195139) (lf 990893079400251448) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187975) (lf 3277113) (lf 1187975) (lf 1187975)) (node (lf 8412490009117514285188) (lf 1080950779504132126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369609413) (lf 9372081014206750490710) (lf 15369609413) (lf 15369609413)) (node (lf 108807751456828358694338600) (lf 8117315066942334484492) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473615) (lf 3342697) (lf 3288473615) (lf 3288473615)) (node (lf 95119232770189) (lf 1135001672419639340) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480269) (lf 1022401787740766228) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 6936696429023057936404) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 100064618610742) (lf 10268893333) (lf 10268893333)) (node (lf 12550856883) (lf 131953610063926) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 124805307940896) (lf 119311441748119) (lf 119311441748119)) (node (lf 8120901689) (lf 6936714450018637217824) (lf 8120901689) (lf 8120901689))) (node (node (lf 52229017165847) (lf 1035922479140667420) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227824150620029098) (lf 125358956118106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689936415) (lf 1022438074443595838) (lf 53332689936415) (lf 53332689936415)) (lf 3260685))) (node (node (node (lf 1006739467) (lf 3162439) (lf 1006739467) (lf 1006739467)) (node (lf 8486285992611741450374) (lf 131951999451166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 1117024657037197408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 5534689832924518449166) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 26941189316623) (lf 131953073193006) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174932173) (lf 1022407285433204758) (lf 16174932173) (lf 16174932173)) (node (lf 16040911055) (lf 990873288190951444) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738707979) (lf 786439) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930791) (lf 117660227125306) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 1130500274633703462) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 7010609512704666730528) (lf 2056411) (lf 2056411))) (node (node (lf 88521357615247) (lf 1144016568389681180) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021037) (lf 139653278580836) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338137) (lf 1022438076188426328) (lf 6510338137) (lf 6510338137)) (lf 3277079))))) (node (node (node (node (node (lf 155659) (lf 3244315) (lf 155659) (lf 155659)) (node (lf 87421577519247) (lf 786460) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551150198956) (lf 136355548954736) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321697) (lf 120952923603036) (lf 6510321697) (lf 6510321697))) (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 2751782949) (lf 8043708244528061857822) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 9372063007504822370404) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 666610816484802574) (lf 893003) (lf 893003))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 9371873826633658515502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174915729) (lf 1022420479572934678) (lf 16174915729) (lf 16174915729)) (node (lf 1974385) (lf 7010456384819777716246) (lf 1974385) (lf 1974385))) (node (node (lf 102815008776339) (lf 15436144742) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855638) (lf 131953878499386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711884953) (lf 1022421580158320678) (lf 16711884953) (lf 16711884953)) (node (lf 8389500989) (lf 8560136014899087638560) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 10625756950164884652056) (lf 1144027563506122780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 140200551866551) (lf 8486466157483194499150) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108474179749) (lf 5682272791614206427148) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 774698310208405636) (lf 3227993) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15637749925) (lf 8486529181489698734110) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 1022438071088152588) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 6789122473134578204686) (lf 1958059) (lf 1958059))) (node (node (lf 47832447049751) (lf 229383) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781442908838841073806) (lf 14630469684) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 1130506870898262042) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 7969849206241004863510) (lf 811059) (lf 811059))) (node (node (lf 51129505521691) (lf 1026938371845161046) (lf 51129505521691) (lf 51129505521691)) (node (lf 31339772813337) (lf 9372080998813587701818) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020317460381850) (lf 124806381682736) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140204511707326) (lf 846767995719483430) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1171591) (lf 3375413) (lf 1171591) (lf 1171591)) (node (lf 8338730055520019054755) (lf 1117018059967332380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 981902372954128470) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 6936696424625011425292) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 96217938911371) (lf 3391845) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550758563) (lf 125355869110316) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285601153092) (lf 1022420479036063758) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315497005) (lf 675621314274443284) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 11678031918) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 125351037239348) (lf 132503030833297) (lf 132503030833297)) (node (lf 120960373522580) (lf 1022418281220735008) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121147479) (lf 828747000140202010) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569869) (lf 86864908501020) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 138552290541646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766861) (lf 1022435875286089788) (lf 139103053766861) (lf 139103053766861)) (node (lf 3547567) (lf 8560280146579838173246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3440955) (lf 1253509) (lf 1253509)) (node (lf 56628540153895) (lf 8412553054010376405022) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 8486529214475047567450) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 7969822179145682452492) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715087) (lf 3539307) (lf 10805715087) (lf 10805715087)) (node (lf 103915728511117) (lf 819750796135940142) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232104501263) (lf 1022418280415428628) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 6936768486617095995412) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 1135009369739460666) (lf 12416393365) (lf 12416393365)) (node (lf 837769598262853778) (lf 963870382258569270) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 972895731106496662) (lf 1022418281489170468) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712007864) (lf 8117315077937450762272) (lf 16712007864) (lf 16712007864))) (node (node (lf 34636696870935) (lf 117653515960348) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548349) (lf 139652607492186) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 1022435875822960708) (lf 69825364451407) (lf 69825364451407)) (lf 3244303)))) (node (node (node (node (lf 548899) (lf 3490077) (lf 548899) (lf 548899)) (node (lf 7010483411371519295630) (lf 16643981340) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638576148511) (lf 139654620758136) (lf 34638576148511) (lf 34638576148511)) (node (lf 827491) (lf 127558583386206) (lf 827491) (lf 827491))) (node (node (lf 13624270987) (lf 3457357) (lf 13624270987) (lf 13624270987)) (node (lf 3288670245) (lf 8043744273325080887326) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1022401787203895308) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 6789077437138304417806) (lf 811083) (lf 811083))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 97318524510375) (lf 1144009971320225838) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955221430416) (lf 1022438071759241238) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175194289) (lf 6789122477532624715798) (lf 16175194289) (lf 16175194289))) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 927843784262795322) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 1022435873809694758) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105000063196) (lf 8117540257918819696672) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 172037) (lf 3440941) (lf 172037) (lf 172037)) (node (lf 88521290481808) (lf 1144031961552699420) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015642808479) (lf 9371909873022863589454) (lf 105015642808479) (lf 105015642808479)) (node (lf 1044961022799544484) (lf 8117243009348296425484) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 95669054717996) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 1044959917515800588) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 720654012013346830) (lf 1663147) (lf 1663147))) (node (node (lf 118207768879251) (lf 125353251864604) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 16643981364) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1022425977399590938) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 6051252716781923729434) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 119855827910746) (lf 33537051025421) (lf 33537051025421)) (node (lf 11511308765289750265880) (lf 13690994764) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555816989) (lf 1022421581366280248) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523817073) (lf 846773493277622320) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 139271) (lf 3506485) (lf 139271) (lf 139271)) (node (lf 88253503491431971867082756) (lf 1117024657037197340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 1035945568885276758) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 7969714092754625363980) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600770206283894702214) (lf 3408231) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941055082509) (lf 138550008840236) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738507) (lf 1022435872199081998) (lf 14832738507) (lf 14832738507)) (node (lf 16175177901) (lf 6936669407425293664276) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893719) (lf 1035923580867362862) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026295952) (lf 102266795671606) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775720983) (lf 1130507970812559392) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 846761398649716762) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 86867861291036) (lf 1302559) (lf 1302559)) (node (lf 105016045559987) (lf 125358687682646) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034767) (lf 103360737558588) (lf 53332690034767) (lf 53332690034767)) (lf 3227913))) (node (node (node (lf 1384593) (lf 3309887) (lf 1384593) (lf 1384593)) (node (lf 88859811120682653817520134) (lf 9371783745845017919518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393167559) (lf 1035953265466703968) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388457) (lf 7969840193544191967244) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 9150422825756193669166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 1022425976996937748) (lf 13893198023) (lf 13893198023)) (node (lf 8523735087) (lf 8117396136133673811988) (lf 8523735087) (lf 8523735087))) (node (node (lf 14564139161) (lf 14362402902) (lf 14564139161) (lf 14564139161)) (node (lf 33538661720085) (lf 1026920777310273590) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1022425978070679588) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 8117360113933724549152) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431771) (lf 136347495333916) (lf 52231030431771) (lf 52231030431771)) (node (lf 33539064438813) (lf 16643981408) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232641437727) (lf 1044959921273897028) (lf 52232641437727) (lf 52232641437727)) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1335429) (lf 1335429)) (node (lf 855771900802154638) (lf 112156629106716) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216705567) (lf 9298140910026889052236) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892579) (lf 5682263784414951669772) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3408207) (lf 1155085) (lf 1155085)) (node (lf 7046832169) (lf 981871586628550686) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1022408384273760268) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 675618015739559950) (lf 1958125) (lf 1958125))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 97318524477583) (lf 1116992771199516724) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1022405086678351898) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587504) (lf 8117288050842128351254) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 981871590588432522) (lf 17046683653) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015642742935) (lf 981886979791339578) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 1044959919260631078) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 1044923081460269088) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 88521290481808) (lf 1144034160575987740) (lf 88521290481808) (lf 88521290481808)) (node (lf 860289795624386718) (lf 9371927887421373104206) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118798918) (lf 6789095450437302304780) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43433863667727) (lf 3490139) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959775243) (lf 102266124582956) (lf 3959775243) (lf 3959775243)) (node (lf 13893198019) (lf 1130488178395004942) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 846754801579950094) (lf 8389533805) (lf 8389533805))) (node (node (lf 118208171532435) (lf 126452897726492) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914795094032) (lf 1080977167783411764) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832787605) (lf 124804905287706) (lf 14832787605) (lf 14832787605)) (node (lf 1728691) (lf 7010483408616565243930) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477269) (lf 126452897726560) (lf 33537319477269) (lf 33537319477269)) (node (lf 101717040758936) (lf 136353133035596) (lf 101717040758936) (lf 101717040758936)) (node (lf 68725987057741) (lf 1022438074040942648) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389599329) (lf 7969849224932702535736) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 598041) (lf 3522871) (lf 598041) (lf 598041)) (node (lf 125905692565667) (lf 95668115193886) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 8486529212276024311894) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 8117306059743079727116) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3539303) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 9371909854331165917228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758931085) (lf 137998239514638) (lf 13758931085) (lf 13758931085)) (node (lf 16980484301) (lf 6051252713483388846100) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825475609) (lf 1105972) (lf 3825475609) (lf 3825475609)) (node (lf 3959857203) (lf 113261912113206) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 1130522264463933472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 6125057710773940551712) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165851) (lf 837764092583575580) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399583387) (lf 138552827412566) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 1022424880303865918) (lf 69825498701911) (lf 69825498701911)) (lf 3178765))) (node (node (node (lf 1646761) (lf 3195205) (lf 1646761) (lf 1646761)) (node (lf 127005338427555) (lf 119857371365406) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 1144039658134208608) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063176) (lf 855760901323079692) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 119858445107246) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1044959918052671508) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 846758100114833428) (lf 16175194319) (lf 16175194319))) (node (node (lf 50029859676187) (lf 14630838362) (lf 50029859676187) (lf 50029859676187)) (node (lf 93091568025198314593222676) (lf 9150620988537844842550) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691900403601495359512) (lf 124805576376356) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007675) (lf 7969822190140798730272) (lf 1007675) (lf 1007675))) (node (node (lf 52231030431759) (lf 12482723868) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570810925) (lf 131956697071716) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051161) (lf 124807858077766) (lf 53332690051161) (lf 53332690051161)) (lf 3162391)))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 53328528777241) (lf 1135019264605519900) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216607263) (lf 9372062994310682837068) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 6936642381429482881036) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416524455) (lf 9298140884738121613342) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1022421578413490188) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 7010456380421731205134) (lf 1941675) (lf 1941675))) (node (node (lf 10182728842672787832836) (lf 9060122652) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015105872015) (lf 1144016568389681204) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761491) (lf 792718203456716826) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 828744801116946454) (lf 974947) (lf 974947))) (node (node (lf 8043618172539877081226) (lf 963883579015348302) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855785096552431766) (lf 9371972912422530613306) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1126020867820241098) (lf 1022425978875985968) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114808558) (lf 855774095462613028) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 122887) (lf 3211569) (lf 122887) (lf 122887)) (node (lf 11476967587) (lf 136347495694364) (lf 11476967587) (lf 11476967587)) (node (lf 1144019320927797406) (lf 1144027563506270286) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 131407143297191) (lf 8117261023746805940236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590043142) (lf 3318163) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11611234443) (lf 113261241024556) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 1022408384407977998) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 990869989656068110) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 10604306462) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 1144031961552699444) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832672917) (lf 1130493677161185312) (lf 14832672917) (lf 14832672917)) (node (lf 8389566565) (lf 8117360110635189665818) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384602653) (lf 1035953267681312868) (lf 51131384602653) (lf 51131384602653)) (node (lf 136351858360472) (lf 119860592590926) (lf 136351858360472) (lf 136351858360472)) (node (lf 12839366271999406604316) (lf 1022421581634715708) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3260675) (lf 855787289602146364) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253511) (lf 3309881) (lf 1253511) (lf 1253511)) (node (lf 1026913085091496068) (lf 100066161770526) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 1026940568519573594) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487591464) (lf 6936768482219049484300) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2214731789) (lf 3359083) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059277) (lf 1144008871808598060) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1022405086275698708) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 7010483405318030360596) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780631) (lf 1135007170716205110) (lf 10805780631) (lf 10805780631)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 137999447474208) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 8117306070738196004896) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636831121423) (lf 11677319196) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029082) (lf 126458467762266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 124807321206846) (lf 69825498701855) (lf 69825498701855)) (lf 3293453))) (node (node (node (lf 1812045835) (lf 3211591) (lf 1812045835) (lf 1812045835)) (node (lf 8486322021408760414342) (lf 136350046027806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 1135039055815114848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579047833768) (lf 5682263785514463297550) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 34637904994319) (lf 136351119769646) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893214353) (lf 1022408384944848918) (lf 13893214353) (lf 13893214353)) (node (lf 16040911023) (lf 5903651740395191353366) (lf 16040911023) (lf 16040911023))) (node (node (lf 85231410240267290920763402) (lf 1106016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638441930775) (lf 119859250413626) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 1022418281623388198) (lf 16711885015) (lf 16711885015)) (node (lf 2056379) (lf 7231970441589584003104) (lf 2056379) (lf 2056379))) (node (node (lf 105014166282395) (lf 13690830876) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685099180) (lf 131956831289446) (lf 12685099180) (lf 12685099180)) (node (lf 53332690018337) (lf 1130524467245318232) (lf 53332690018337) (lf 53332690018337)) (lf 3293463))))) (node (node (node (node (node (lf 286731) (lf 3277083) (lf 286731) (lf 286731)) (node (lf 105014032031895) (lf 15301640220) (lf 105014032031895) (lf 105014032031895)) (node (lf 16912982188) (lf 138554572243056) (lf 16912982188) (lf 16912982188)) (node (lf 6510288929) (lf 124809334472796) (lf 6510288929) (lf 6510288929))) (node (node (lf 13624254603) (lf 3375437) (lf 13624254603) (lf 13624254603)) (node (lf 3288670247) (lf 927828391100006430) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 1022395190134030348) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 5682272792713718054926) (lf 892971) (lf 892971))) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 963865984212058158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131955221430472) (lf 1022424877619511318) (lf 131955221430472) (lf 131955221430472)) (node (lf 7584161841) (lf 8117261029244364079126) (lf 7584161841) (lf 7584161841))) (node (node (lf 120407194820755) (lf 16107044869) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730988573316399126) (lf 136351925076026) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 1130507971215212582) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389369917) (lf 8117423164328507850784) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597603) (lf 3260711) (lf 1597603) (lf 1597603)) (node (lf 10625756950164884652048) (lf 981902372551442460) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911243935) (lf 8855401038958056620110) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062977070778040516) (lf 5903633720499123699724) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 918813498284261508) (lf 3277145) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416589993) (lf 9150611968144450551838) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1130524462145044492) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 6936696425724523053070) (lf 1859787) (lf 1859787))) (node (node (lf 84022336846697872777953286) (lf 1105948) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651726) (lf 786484) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 1022421579353014298) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8117423158830949711894) (lf 679987) (lf 679987))) (node (node (lf 15944730714125) (lf 1035945571099918422) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279136309) (lf 113263388508236) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 138000521216048) (lf 1810525) (lf 1810525)) (node (lf 8523849849) (lf 7969849215037097885734) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1237127) (lf 3391797) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 1135032458745249820) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 9298140915524447191126) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 7010483400919983849484) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955787) (lf 3424613) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550758539) (lf 126455380754476) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 1022421578547707918) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177957) (lf 5903651739295679725588) (lf 16175177957) (lf 16175177957))) (node (node (lf 1677910037) (lf 11678048302) (lf 1677910037) (lf 1677910037)) (node (lf 797232803100295312) (lf 126450683084852) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 120960776175764) (lf 1022420480244023328) (lf 120960776175764) (lf 120960776175764)) (node (lf 8121147447) (lf 7010609509406131847194) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 837756396002066460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550600218) (lf 139651802185806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 990895278759051324) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 990899676470018116) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384581) (lf 3473723) (lf 1384581) (lf 1384581)) (node (lf 56628540203047) (lf 8855274911780210950174) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 9298185953719744233562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 8117396131735627300876) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879456911) (lf 3285391) (lf 11879456911) (lf 11879456911)) (node (lf 103915460010125) (lf 8486322024702932336686) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879339946054) (lf 1022420479438716948) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449927759) (lf 8117360107336654782484) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 13691297868) (lf 14563877013) (lf 14563877013)) (node (lf 33538930286629) (lf 8486466144289054965814) (lf 33538930286629) (lf 33538930286629)) (node (lf 118761685827734) (lf 1022420480512458788) (lf 118761685827734) (lf 118761685827734)) (node (lf 16711876792) (lf 747685505382268960) (lf 16711876792) (lf 16711876792))) (node (node (lf 52228882915351) (lf 125351036878876) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064504365) (lf 15301640288) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909873183) (lf 1022438074846249028) (lf 52232909873183) (lf 52232909873183)) (lf 3260687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 720663361889681550) (lf 16912449564) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705591) (lf 139654889193596) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 5460875833932270125068) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3490125) (lf 11476885643) (lf 11476885643)) (node (lf 3825541157) (lf 963857188119035934) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 1022405085738827788) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 6936651389728249266190) (lf 811051) (lf 811051))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 105015240155307) (lf 9372062977818008420398) (lf 105015240155307) (lf 105015240155307)) (node (lf 131955221397648) (lf 124804636852246) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175177961) (lf 6936696430122569564182) (lf 16175177961) (lf 16175177961))) (node (node (lf 120409073868947) (lf 16644104312) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 9298086856935755857978) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961290) (lf 1022438072832983078) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105000063164) (lf 972865486751203360) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 303109) (lf 3457325) (lf 303109) (lf 303109)) (node (lf 88521290481808) (lf 119853210615836) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551833775) (lf 981897974907617358) (lf 140200551833775) (lf 140200551833775)) (node (lf 1062975421309026468) (lf 675616916227932172) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 25840603766799) (lf 3391835) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485291) (lf 11543150636) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 1022398488803180558) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 7010591488410552565774) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 100615985504407) (lf 125351036682247) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688749) (lf 16912449588) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832836819) (lf 1022435873004388378) (lf 14832836819) (lf 14832836819)) (node (lf 2056371) (lf 6493974574551758274586) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069837) (lf 1135026961925505114) (lf 51129237069837) (lf 51129237069837)) (node (lf 11511308765289616048152) (lf 125358016593996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718605901) (lf 1022424879901212728) (lf 68725718605901) (lf 68725718605901)) (node (lf 8523817057) (lf 7969849220534656024624) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 204817) (lf 3408183) (lf 204817) (lf 204817)) (node (lf 88255274378863047984037892) (lf 6862963501421172195358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 1080981565830070358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273498665) (lf 8117288045344570212364) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538124849165) (lf 139649520484396) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980237) (lf 1130522263255973902) (lf 13758980237) (lf 13758980237)) (node (lf 16980484325) (lf 7010456383720266088468) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797333) (lf 1135002772669693998) (lf 2214797333) (lf 2214797333)) (node (lf 1080961228892078224) (lf 837769592691966006) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106488855) (lf 1022424878290599968) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 8117423161029972967450) (lf 7986798679) (lf 7986798679))) (node (node (lf 18144022454295) (lf 1026907583170199580) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559979) (lf 126458199326806) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701915) (lf 124807186989116) (lf 69825498701915) (lf 69825498701915)) (lf 3260681))) (node (node (node (lf 1646737) (lf 3350935) (lf 1646737) (lf 1646737)) (node (lf 88859811120685952419553286) (lf 112160789856286) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127007486189767) (lf 1080989262411497568) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 8117414146134136815628) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187981) (lf 3391859) (lf 1187981) (lf 1187981)) (node (lf 8707709976289488486540) (lf 112161863598126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893197967) (lf 1022435872601735188) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 828743701605318676) (lf 7449731119) (lf 7449731119))) (node (node (lf 7969822190145161576596) (lf 14630469637) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93091568025198314593337380) (lf 1144014369366736950) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900407449987498056) (lf 1022435873675477028) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1024123) (lf 792721501656055840) (lf 1024123) (lf 1024123))) (node (node (lf 34636696838159) (lf 12214255644) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860077) (lf 16912449632) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 1022435875957178438) (lf 69825364418591) (lf 69825364418591)) (lf 3227925)))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 1026932871938015260) (lf 1318945) (lf 1318945)) (node (lf 34638307647519) (lf 1026932871938179148) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859779) (lf 5903624713299868942348) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 3440975) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046897705) (lf 8412697169198452523038) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1022413881831981068) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 5903651735997144842254) (lf 1941731) (lf 1941731))) (node (node (lf 29139004465171) (lf 3506559) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015240155279) (lf 1144014369366392884) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151171) (lf 1130491477735243802) (lf 5839151171) (lf 5839151171)) (node (lf 958563) (lf 720658410059857942) (lf 958563) (lf 958563))) (node (node (lf 981886983952621714) (lf 17046741118) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855785096552530086) (lf 9371927876426256826426) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584825607806998102042) (lf 1022418282294476848) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523735135) (lf 6936768495413189017636) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1351813) (lf 3506479) (lf 1351813) (lf 1351813)) (node (lf 10805772432) (lf 125351037239324) (lf 10805772432) (lf 10805772432)) (node (lf 1144019321196298414) (lf 1035941170838765646) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563847118798886) (lf 6936669403027247153164) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81604190059559036492267526) (lf 3539291) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11745468587) (lf 8043618180232095678508) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 1022405085873045518) (lf 14698537163) (lf 14698537163)) (node (lf 7584194637) (lf 7969849201842958352398) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782145171) (lf 131948911755271) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914660876304) (lf 1135020364117164084) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832836805) (lf 137999044821018) (lf 14832836805) (lf 14832836805)) (node (lf 137454121795762) (lf 7969714100451206758426) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 51129505521685) (lf 138547525812320) (lf 51129505521685) (lf 51129505521685)) (node (lf 136351858475176) (lf 138552156323916) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555702301) (lf 124806918553656) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389533793) (lf 855785090578890808) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 598057) (lf 3178809) (lf 598057) (lf 598057)) (node (lf 125905692598437) (lf 10603626526) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758963909) (lf 9150611998930776129622) (lf 13758963909) (lf 13758963909)) (node (lf 66527500738633) (lf 738667311011233804) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140973581) (lf 3178857) (lf 1140973581) (lf 1140973581)) (node (lf 90673421238057828838834188) (lf 981879283209945132) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906611405) (lf 1044959917650018318) (lf 15906611405) (lf 15906611405)) (node (lf 16980484269) (lf 6493974571253223391252) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972959257) (lf 8926265396) (lf 5972959257) (lf 5972959257)) (node (lf 3557187603) (lf 119858981978166) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 1022438072430329888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121032793) (lf 6493992592248802672672) (lf 8121032793) (lf 8121032793))) (node (node (lf 18144022421519) (lf 11543085084) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911276699) (lf 139652339056726) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001951) (lf 1022425979815510078) (lf 53332690001951) (lf 53332690001951)) (lf 3195149))) (node (node (node (lf 7379454317793767374980) (lf 3260741) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 127005875364007) (lf 10603986974) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 1080990361923141728) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063144) (lf 8117540246923703418892) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 26941189349391) (lf 11677728814) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 1022401787874983958) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 8117423157731438084116) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738724379) (lf 786437) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 112162668904506) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 1044959919126413348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072827) (lf 8117396142730743578656) (lf 2072827) (lf 2072827))) (node (node (lf 86441664369572614550798350) (lf 102261024309276) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570810909) (lf 136354743648356) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338141) (lf 138001997611078) (lf 6510338141) (lf 6510338141)) (lf 3211543)))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 53328528777233) (lf 963883575726948380) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732412989545260630046) (lf 8043744299713359953998) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 107598678076773038304280644) (lf 7010429357724455305228) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017453136196747268) (lf 3473751) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15637749927) (lf 9371927861033094037534) (lf 15637749927) (lf 15637749927)) (node (lf 1777865) (lf 1022424876948422668) (lf 1777865) (lf 1777865)) (node (lf 1958115) (lf 8117261024846317568014) (lf 1958115) (lf 1958115))) (node (node (lf 10182836931263069331460) (lf 102263507337244) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 131404458745999) (lf 13690830900) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794259) (lf 1022413882771505178) (lf 1794259) (lf 1794259)) (node (lf 974931) (lf 7010609507207108591638) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 113258758144078) (lf 18143888236565) (lf 18143888236565)) (node (lf 855784546461073558) (lf 9298239979323086733370) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1126020867820241050) (lf 1022435874480783408) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140204511707326) (lf 990882084283973668) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 188423) (lf 3244337) (lf 188423) (lf 188423)) (node (lf 12013838499) (lf 138546787385372) (lf 12013838499) (lf 12013838499)) (node (lf 9371806279240076607646) (lf 8486529207877977800782) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1071984270166999238) (lf 693631314737446924) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 81605370723245044522893318) (lf 3490145) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745452195) (lf 117659287601196) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 1130494775464869902) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 5903633724897170210836) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026202252887867526) (lf 94561490010119) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849705) (lf 119853210615860) (lf 132503030849705) (lf 132503030849705)) (node (lf 120960776290500) (lf 1022408385615937568) (lf 120960776290500) (lf 120960776290500)) (node (lf 8389566517) (lf 6936804518712649908250) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537050976269) (lf 1135033558995271782) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 13825212494) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441746460) (lf 1022424880169648188) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3326211) (lf 8117540273311982485564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384583) (lf 3326265) (lf 1384583) (lf 1384583)) (node (lf 1026915284114751620) (lf 8412535039611866890270) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1080983764853325914) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 8117360102938608271372) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3288473613) (lf 3391851) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511141) (lf 9372062976718496792620) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629901) (lf 1022407285298987028) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 8117288049742616723476) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393367) (lf 1144014369970962486) (lf 12416393367) (lf 12416393367)) (node (lf 12282388627) (lf 138550679928886) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1044959918857977888) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 738678306127511584) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 52229017165839) (lf 95663954444316) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150619963546) (lf 131956025983066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 138001460740158) (lf 52232909938767) (lf 52232909938767)) (lf 3326221))) (node (node (node (lf 1812062219) (lf 3227975) (lf 1812062219) (lf 1812062219)) (node (lf 8486322024707362447494) (lf 138549069316126) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466157489772093574) (lf 1144052852273938528) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052578913616040) (lf 5903624714399380570126) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5570224147) (lf 3375485) (lf 5570224147) (lf 5570224147)) (node (lf 34637770743823) (lf 138550143057966) (lf 34637770743823) (lf 34637770743823)) (node (lf 16174932169) (lf 1130494776001740822) (lf 16174932169) (lf 16174932169)) (node (lf 17114718415) (lf 6493947550754970746902) (lf 17114718415) (lf 17114718415))) (node (node (lf 85232590831888008332066826) (lf 15301910628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 31339772698647) (lf 12483035194) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 1130504672680280102) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 7969840204539308245024) (lf 2072701) (lf 2072701))) (node (node (lf 88521357582479) (lf 13825064988) (lf 88521357582479) (lf 88521357582479)) (node (lf 138551150198956) (lf 136354877866086) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338081) (lf 124809066037336) (lf 6510338081) (lf 6510338081)) (lf 3326231))))))
set_option maxRecDepth 524288 in
private def p32221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2344433506b8e9e15548358634a1ff23f43eb50fd88c637da87dc139073543c607880769b07374c87c86a10e2a1d9487882a701ea360c4c890f3932601da6c1c7791b0643b64cb90e78f5625e26c1c73d0d7603d43b290f10c1a1a84395902d0c820a9c03b804b0efa258c4c288e1067a250c1f783ff1b0523863bc899b0e921b943bd89750efa258c3b6894708260acc4aa83eb06aa0f0c433886510d623ac47c887111c223c448c86930e5216343cd4dd3a1f21cac350877d21ce43cc876866b0e2a189c3b282a701ea00e403b902d009619044c98963130a360c1f589549b07374c6c186331b8543e633890f7893e1d8a87ac0f300ed291e1f58a46a1e743c433590eca1e31d8c0b68764a1df17842f28c22a1cf439c876cbf90ef243a26c3c7790efa10dc6c3481b90361f2a6c3c27f1b0d43a68748bfa909f3fa442748a78af21f3e02c87cf114d43ae022832aa1d31eac5f350e78e561a843be866b0e2a18a416f83fea1cb03a403b48b582da01da0ccc74b0bc214542c888b5118221a448b83c70d161e6a0cbc199003a065a871c5e51855438619e90df8dee0c9a86ec3c721b2165a86dc39f072e04240af813c895f0d8c1b084aea1b321ac43888b68f3f1de437c879ea18b1d4c862505d8ef6417283fc0f10469227647c889c9fa3147c7e8450d8a1a41fa85ac6e10d2642d4273489b9182226a86bc16d054e03d403b50118eea05dc2d89010a1ab21c443550d390a6234647588d0a1a31dd41ac840d0785433e80188fea19b14542e5858ea1971dd40bc85d10b25224e4878892a0db183c83650c981ce0332863c6a70e62168a862c125070d430e2318634a1831b243c750778b6e1b1483b50bf8cee42f615383bca117127403b507f915e237c8454fd98962147c2e085a29fab1df47ea83e11fb20d841b1907e900323ec40050bb903242e63e780589fab1df435682c5058e3f5285bc8f510b142d646f8903112922a6454885d917a2172859c5150aad1f1e3e3882aa163238434950af8de61e72480c6cd096e4252259c77d0e6a0d841b184b30b491f063e08900a15b0d6c41c50ab85821aba854c77d08521c043d250a78a3a158a456c90f115942960378073045d428e23b82328f471bcc3d150a1816a3ab284fc6f5205d22fe0928f288f871f0c45f509d8212050a833c77d06b6419a84dc77d06b6108c1ee45238a42148c014434b8efa426a1a4c34b00da0d2284dc42b0f4542663be842b0f41425e09c839ea12b1bd43575093897212d401446398c1e18e2848c4ad20e910be217879ea11f0a7c14c8628a11b185430c827aa117163c3918692a113132482d88870e4623763e388dd0d25421e3c4869311fe243c46e488f911e2304418508581ea0a6c1898346a1071f0c45a5081920622ba83fc4bd096712ec01444af896612bc014507d8a1a22ba224c09108920444014506fa0de244a83dc6170c3200a2446c8eb111941e635c9077894e025c26450758db240ba839c6130d9e18a2838c0c90582109c193483982720e623e2c7c5107141be47c88cea0db118c31c506b91a223ac44f50518f36414418250698d2622cc47588e0a0cf108c1ed4ffb9ff61e6a832c30b0d2213a2831c2b306b20f2a830c69f0d2a18a282fc525027215a282ec5c30f19416e2c790598992415e456890f110d41560b683bca0a722b448788fe906b23ac41a5051906a23ac48a504f81a6034400e806b027941361d6805910b61f3e47387cea097110c23d5049806e0a6411d825ca08f0e3c1da504581e208da821c04905360c4c13c40a580660b9405250418fda40fe47e8814830714942cf4181830600140c04107820e041439b503d806a0d7c090503b8e6a158281cc03502ca01da31ec6150c7a1aba81bc23b04b540d60258445095a11e2819c6130c2e1172818c29b05320baa817c77d05761aba7aac287051a3d52816c049053a01da815c103024140a621a87010871409e0818165024140963bd9019014e0adc36c902389621aba810c04b092e01da80fc1110a3e065280ec7790e6d406e80c80a70db20baa80cc0330149206e47e881aa02b0a6480a501782d208d280ac049047609f243dc31300920a6c13f486391f621ea408c86312062042809c76f0e32164c1e288ad0e361f1c47f87888e331dbc43088690f8e1f0c47f88b50b22164c38c86850f1107de20880b503ed40461e487270b29403e3bb86cf0f1d40363b8874d08361e6a805c4a100ed1a0e341878911fe1f1c43088ed07861a3c39446838d061a1c39483c3201323c447c88649fdb1dec7f648e3911e1a4c3e188e2a00f1c0c27c5005830e062c0145003921e2182286c7c11221141e283806f0a19400625384c89fa73f4c2d24fff88e200a27fec0c9064d3f9e3628fe69ff73fac1e34fe38c1a1d0435f8fe29ff304e42b14ff78c26189a7fac247065a0b4a7f9c49b0ec53fc60bc83ca9fdf1dec2928fed896e16727f0c77b1fc13fae4888fe99206218a7f3c09705ad3f961aa83c29fc7092c3114fe1896e0ee629285a4876f0ee403883b69fbf0d641e44fdd86b60d8413e4fdb8ee605e41e3490d921e24327ecc5a30e6a0f827ebc09703913f562d18fd38a5614b401442338c2a1bf413b8644846308c403582329fa3170c2ce4fcf8ba6129c7e6c46309cd19de0358071069d19d633a80750ced) (ReplayFast.packedGroup 6 0x6cc71e511f82c2057c3b3511d8ec61d940b683b4a237147c39b5119876201da88bcc0108c62f5288ad115036e06ec71151159df606cc73c51138ce60ec43b2401b80be006c12e51119c8e3b740e08f86a21f011c024839ea21b3ce478a81e31d55442e00b80190329441e53f8bef0432283a097c3b3025e0e62430c60f0dd21d4413386368f8f1f1c43051058ab61d9a881c6151bed43b64c882f7215e43b287ec32d0e2920be475882ea1f3069c68a50f1806a00dc6738d6706d636aa81fc4631be9402637a87149fcb3cbc76b81a71c8137f61598fe49bef19944d54df3a1ce26426f5c0651ba7018c11b4db98cca369e37887149b4310943d14d938a2a17842c8489991d622626c1c71305d935fe6bd8e45034e3cca6bdc19f036638da6b8cce9193a06cc6a54d5583f6405a6a1c3650e6d34f63ba82b308160f0a464c36f119223ac4254d11806600dc19e82b705d9231e169882d918e23e44164cff906a219a667c40105e132fe80487289923092c6b34c43850a36521bcc37900b10c46188831707c52ae602c837901412ac619e84069383018c0338346935b1a9417649ab8de219024afc61312bd233e46788f9112d257e335862692a315f42b048ef91d6232217bc2f713221de487648e182c20e6a46fc41b1699228601e80b9083a02ea3e6c8f50f9a016240dca550826298a3fac059103609323ebc31304f51db62be85628d572284350c8fb0fe914360b490f0898f169c29f42f79ba6143439e86bb1b06199433986470c1a43e435586a10e260bdc26387d70ece1cf435d861b0c1a1db439686ab0efa40e42a185410896169c269861f08ba231c01388f904ba24143c483e505d622964528ab507d62aba452c3ef07ea2c6242cc2f915c51fb647e87ec8faf0114024832511c22612263d0f91ba6360c28682f70e261994339864700b6035407780f301d2140428287550ece0e8439e86bb0c36183439686ab0efa237c2d387870a8214fc08a844b08ba412c30f8027118e232447c88eb1116212c2638d551a863244300825d1a7a0bb445244c78f0e1d543028bad0ef616bc2dd8c2f0fae129c26347d78fae36840ab8859188608aa3ebc11507421aac3be87d702ae09741768d71114b0b345588ab906aa0dc23ebc02b0456205440b88fd11ea1f5c4528859199e01ec04c825d059a35c242cc5730af21524243885891bf1cf435d860d0eda1cb446f8dfd0a7e356465381570c0e112c825861f1be6231c24388f90af22414452878911ea06e417e48df8ef6172242cd03f1bed11fe245857886f343fc3e542fd902e08aa17bc7130cca19cc30d87050eaa1d8417b80ef01e603a428085050afa035402d847f207e32ac6dc8da71bee357466a802b00f60a4c021815505fa34440eb858d05ea0bec1bc8d928b1b0cd405b8843117a1fa21bcc04304fe09ec1bb8027209a11742428dea85fb016c1bc82f505fa0bec6ef8d93072a09fa1bcc29301aa01ac02d8335107e210c47a88bd10b21fa41d680b706ee07340a042f78ec21c4c33286730c8e1cf435d860d0ef21db439786ab0d4215f42c28077008e011402489ad064a0e6c4a8895f13821ba43a882670c6e32fc6bf8d7b19fe233446782fd05ee0de448188f911be23bc48986930e5214542c6879b135527064e087ab1369257e4ad87ab12bd26c6022804b09f126b63bd8779135a1eac4d8495192a21eac4a550f381f204a281fc779207e438e87185cb0b9a173c61650e3a1c630f42ef8c52a1c717842f28c20a07f1dec3bc903f18c642de61785eb188940fe3bd8779129e30ce62485d31869253e2ea85d9183d21465f88bd90bc22f2a286cd830cca19cc3238dd321f21dec3bc876d0e5e1aac35091070a1a1d9c428894f1866370e2c2807698671d9c280857d08fe43f460049c382c204ea4dbc335075a26be85b883e92cb40fc3eb495d88fa13e24a7c60d008e011402489af138626fc192839b0dca1d244a7895d136e099c2e791030c6d21463bc872f0efa10244288c3300ee05841cc89649867102435586a11b85143635091071b0619cc87c86ab0a1a10244288c33076601dc6e1c0e9064e1de43be8b891b0f303c2098afe98671de43be8965a20a303a428c4090ef21cbc3be80470092270c4b2839f081e2572423c8f910a114366c18761220e19943398dd321f2211c28690f300ba05940af83b31b0e30cc13e80271b86186c39684fb08ba150a6e1cd87186609f40138c010e5a11ec2b28bd50efa0ffc5c48acd178a2cbc23183e71b8514364238d830cca374c3bd87790eda1df42808505181e2f8c5c48acd18022fbc5e28bb70dca1d2415886bf0b9e12ac2d4850d0f35211e6c18761220e19943398dd321f21dec3bc876d0d561df48718846a2131d04478c8f911e21ca2423c3a11326303c5f18b89180201dc372874901de0bbc1768bef07ca091c2e78b2f0f360d543a0891106de240c42350e38d561df402e815f0766361c619827d047610041754e0191ea22923f0c8fb0fc1310e45288f5102d30ce3bc872d0d561a843be8325064610e4064856308fe30cc7008d111bee153c5ea4c338ef61de46198c6b1886177c62d4c339866438c6234c338bc217ac61950fd8ef61de46078be3178a2f542f290fca20f1c4c6c14d879b0e300457f826716bd44165c4840f16bd440e837879aa203)) (q (ReplayFast.packedGroup 6 0x18a28c6c44308f1030616180c1064d462e14f8278a3130f943c7518787ee1e228c2c6cf0f19189e3378626a3070b041955181a1061ca28bfc089019545f63b284a30ecd421e2539086a2f7057c09d5179855619e28bbc2a7076945d63e5882904d145ce2aa9171913a22c28b7c165024145b616083daa2d7414c2c95169882a21ac457516786aa0f128b2c08901a5458e0838120a2c31f2c4218334a0a7414c3c4515f8d421efa8aec6d50f19456e04480cca2b304240c951578b5212a447551558b82454e28f859ca2a31c043ce514f8e021e927ebc2191fad453636a85c50f19452e15983f10f12433c1e3514981d203428a3c8991165451636a878ea26f1b542e3878ca26b14542d784a90b1d421e3b782b307e2421a890c2932099446e1548678a1e712ac2c750dd821204ea86dc7cb10860cda866c5250b39430e35d8788a16b0acc1e550b18dfe1e7244bc897113a1552844c0e701a141ae15788d8a0c7110c23e505b82aa4132828c7732111163606d858c957300ac55c504f8eea4372823c4a7216940963b89050a0371dcc82d46838ede1a0a046c0450119404619d91349fe7184c7f9495d802e25727f8c60f20d53f7e25490109fa7443c86d41998eea06627e7c77b1fa537f601990249b4300cc80d46278c26189a6c9c74f218535ee3ba8ff0921f1b9c7e749038c1e44da47ec77b223523ee3bc8da0885f1de421748f9836e4482188c77d062123de0da8d7a91eb1dd46fe48f3807e43ca3ebc0490fad1436153850c91db1dc46c948eb8ee64332473c15f208d2396023904e91b7102c83148cb8106407a1e3c775078d187e306861e823700b408d46358c1e18d2127c02f049d09460178250849b00bc126445180621142227c031089d114e0188452813b00ac04e409f8056027a04cc02b0131026e015809a814300ac050412b807e04aa094c03f0251049e01f8126816f00f405b40bb807a02ea05cc03d017102fe01e80be817b00f405e426b808209aa136c04104d909a60208268823f00b408f4253805e094a137c04104dd0476016811c918b1dd47ef44678086119a234c04308d11196021846488d7010c23546378c1e18da444c9031111230648188c48fa3243c3e84881921e232a3dec8e70f7921de4738876904f239c413481d91ce20723edc8e70fb5210647388408fcf239c3f3487f91ce2202412c8f510491fe647a87f88fdf23d43f7487191ea21fa42ac87110a920ce4388832901f21c4407480d9182203246cc8eb216122e647c88f6909323e4424486f90de22e245ec86f11b522ae43788aa910b21bc4424875917a2362436c8bd10d9210e45e8842905322f4414481f917a207a3ddc8fd0f75208647e8874900723f440147d391f62082394c8f30e511f4647687288d27239434940598fa601623e5c7d100b11f263e580588f7f1f2402c400f8f7e003a3dec7bd001d1eee3dd800e9ff7104c376877102ee0acc7fd486b90d621c448c879a915f17a420a8179078a1c9c3b883c70d221c84345879b1222240c457859687871dd41e143cb8eea0f2a1e2c77507890f263ba83c88f131dbc3c4479b8ee21e6a2c9c7730b25165e3b985968b1f1dcc2c745918ee616422cac7730b29188630686208c47183431149c3808e270a864c045219126ae30a89aa85ef1ddc17b50e1856e43823d1c7790f4543063bb90c0a15f1de485740a581da0292847c613211d412e025904aa0e31c0c838509d808e42721dcc77b0771060e3bd8182a06f0a6481b5027806a409a815c035205509e6024827884f7012413d427d809209f2140c049050111f6025847c8903012c240447b809611ea23cc04b08f11e863bc87a08f3b1de43ce47a58ef21e9213fc04904fd096e01b825a9fbb01247ee45a18ef616822cfc77b0b3d0f8e3be83e28b4b1dec2d2459d8ef616722d1c77b0b453f463bd8fd08f231ddc3c840a9806602a2053c033014d091630c8244824300d409040cf808a033a069c04501a5191630a8644827b011c09e413f808e04fa0a1c04702850506023814081a3011406840cb808a032a066c045019902ae01980aa8277011c09d46298c2618a2316c6130c59190e30a86428c831854320463f8c2a18fa12cc03704b1098601b826084bb00dc12e425f806e097a22ec03908b90f6e3be83da87bb1df41ee43df8efa0f7a1f0c77d07c118ae309862a8c5f184c31747938eee1e4a3c7c7770f1d1e363bb878ca267011489951298ede44a27ecc77b1fb1006e01b801a92bf1b1c4af4d118d9a3442863c77b218d4236024908ca06700e481951438bc605e438c8fdaa2832bec1338bfc811b032c045808d0d5d44fe6038aff065e2b3289ec47d0c2e111c39b513b8e6e044c89c45278a4e14a401451398d521a9c049907aa26f1b9431b513381d213bc8995135856e03a40778325202a0bb2899c08d019944c60228049064937de30a82771bed44be3358762a25b1afc12582d2a12f0d6c2119096a2531dcc3b88c6aa23344a402585669fe71864354825d05d93f2e2c2876698b31d243a58c589f8f0ecc88c4c2b9f8e17642ea8c2a9f8f30ec2f58c509f3f3f2c7cf861d1f8d23861d988e10ed5189e7f98626a25715f43b3495d804212e44ae51298ace158c223847aa24f14742a14ef79ce63bdc0d98f86a24b12e40638092a24705ac11b5121833e) (ReplayFast.packedGroup 6 0xcec4bc8fc693671a7c35482ed064a00cc0718fc6860f184c30c8d83060e2386151825c860f0c1c6c186d70f1a1e541fd86a905da00cc98280330d3e136407785090a223f1c053871524864c0c041911f041d0c1e6c1840926161b5c1fd83e50e66185430c832d054e1f5c4739311223a2384216904501ea0c1a4abc14f05164a924a4c79521c642da183c6151f8e004400989b312ae252437288f510ce20d418380ad041e41740cd53118c261854984c71322f1360e36b878d0f2a0fec35486130c2a18643b2930f04ba19e498480331b054c3e3b286d70f1a1aa403682a9054a19cc94982eca61b351469d836b19b94c2e1fd8b7ea6131d9c34f86130c2a19e49848ff309b203bc2848077014e1604063895ca613185430c87d7067a0d1421b8077223e493a983cdf51bfe153c6875305a5fa4a321abc33d0e29045e08b835706e14c0e15583b4a60334e470581b7037633d465692ff8206020c83d52fd80da03c40758ff2a5f72fc497cc69f0f394bde45b90d507894bd62558592a07f17ac81f52f389421c4c07a850ea5e31bfc3d247cf8f9e15c2977c6d31fed4bb614e827c847708ec12c52eb81da40628c5c645231618fa974c62f054a3fda973c16720551c46072917e8e1b1c4438686aea5cb4b8c1f044b38e6a12ca971c6ad058a0b1c7e752e18962167296fc2a304c14b3e8818db905364b3a96ec51d0e6d473e89a85af239d4b6e3078d92a5b31bfc1a544b38b4a12f425942fd8f9a0bf296bc4a709cd4b5604183dea5a709ec1cb52d1a1fe20f2967c0f5068d4b361ad83daa5970a9413047d186a61f42964d16f0ecd4b1e2908763093a1172962c89909cd4b0e123862ea5830ac41e152bf88b6257a95ec23b04f14aee0c68fd8a57312dc8a9485590c2099c46a8855070d4ade1c98736a56b19cc8768076a567141c28880e909f148e6079822e825b008c00e812d247109361b5824ca56304fc957c10d02161cda942c08101c6406405392510196137e25687032509134626f84d10d5d4ab61b082c507c14aae319826aa5531b4c31452a78d421f4c0938269039a0bd406552a581ba00ac01f80f90f921fb4951470f83660282385c4a10a221c3c38586aea54706cc08e52a181f6067c08e529f910a1ffa94ec1150a854a6e0388586a53314bc39b529781ea144294ac06b0b0d4a4e26c8510a52303bc287521780e2485a947c127001609a2946c169046d4a2e1a682a705521daa944c1fd0f4145562589154a50f1c0421987a4a50b1b648f55283a1fe027a940c4890f9949fe37e82770c8149f634d86ad05d549ee36b8792a4f3133c26d86aea4ef054c07c854f025549d62988736a4e7043c04183d3033549c60878736a4df03e408e526d847e097202bc05500a6015c126881f0fe61f74935c11b000a02621c5c38b0e6d22ee3f388baa4d3020c0535267811e0652932c07b0172026c87f87e2a4c72fc45dc85b5181d49863d3925f8f5e2fba92ec7af14ed48a608d92290251496e0358508a4b31ed4607525797862efc3d78bc6a4ab01ec05d525389b2029a402c0fd02fe04a43fc8804a4a3020407180cca49f1ccc1cd524d896e16927ffc5272472158409a8ffea4970a8412e5227a126489a924c2a304b5491e2d785b3142949160eb8149247a03f43f287f90251422e01c908aa48710dc0648438a48317847fd523f82ca0ef291ec07f017148ee1c781408cbf1f2c43a865ea473149c2b152378e6a158a183c2b3060d418e2489062a46b08e412642e185c2096a919c3ed13c548c691883e707d2275a918cab507e627d28dac3f713ad0c4e1c68313236948be3d58c06a3ff1df48ff522d85760f7a90ac35b242948ae07580aaa4531fb43fb52278df61aba912c0830329488e07180aaa443107490fc6ed0f3548760f18ea8a43741dc4878893110d48161ad8425240a481a90cc7db0fe1485e035834ca42b108416083e2899712a42655213915a2022908c6d7241f0fec3c7520d84ee0e7a905c109027948260cb8f34a40f10943d252058d4a0f8a901c4151709480636b878ea3ff0d6c39b48af87d222ba812c6ed204947f604b84caa3f71bec23b863ea3f3092c3a08620a3ef1a441e551f587d623d2217c701085d47ce20882b31af547c63438788a3df0adc17751ed856e0c9a8f5c2b70d5d47a60bc83c8a3cf092c1b751e585420d328f1c3d30e6d47863da8c04a3bf086450551dda1261aba8edc3f102ee46e263dc7a718f54766346858ea3971cfc36191caa3af020401451d582ee06628c3c73f230d474e1f88719115d474622584caa39f1b0482951cd82b604ea869c75104ce21848698382a3970fd43c451c98c1e1d444784c7b8f5631ea835c6ef20d5471e15883ef21a1471605a86ef060d470e3e888fea17742ec11051c18f9a1f928dfc35107b546f635682eea37712ac05a86ef09d146e638c83c4a36f05840a051b5853a09fa8d9c06d00e208ba8d8c6470c5146be0b983c4a35b3e0c7c48f3b23570f440cb51a98e6e0d441e251a786aa0f228d2c2b1078d468e38186aea3430aec1ed519f8116034a8cec2c5058e148a8cdc085203146662d88592a32f242440681c8a32b3f4434d905ca3271be43ce518f803e0d927ebc5a902ea3f5a321c6630c85423e84185908c8718fc32186950dfa423c8c78278a32303a4193518f8476))) (q (q (ReplayFast.packedGroup 6 0x2c924c0c6d713021e32993c4f108f54c1630e8d4e94930524094487790ee1fea4c0d033093e4be436b9321060e1d5434f85390a6e171c288871505ca0b7c1a1898120aa29224c0c6a90c26353c6af8d3b0eb218744c0897f262e3512524c69f149233d452587b91656278c38a81b305ca32b2524c69f14921c5417287590c264c14672932919314c9607090daa61f010c01f8d08a0670c1c3aa903300e601d42509243877a370a819d2f90dae4c8418387550d3e1cc49989325264e1d7499a90330a7e171c6e193110a2140ce35486d72066171c26a9243261d4cd6993875d0eaa1cc499a90330b8e150491f930ea66b1d543989334a64b0c1c3aa93310e624c9499193359b8648fc2a15325860e1d5499893251c054cc636b93210e621aa43098615266619ec1549323226e01c41768543265f029c00e8120a65306cc50353258d3e1b5c99253278c0e357a992ca4906861c52987cd450c0636d297cc6d726420c1c3aa86130c2a374c891823700e601c433d8dc2a3bf1cc42b14dc39b861d5c3ac8db29b8736ec3ad8e029493370c309861517fa192c5fa4a438c261854524864b1485370e30986150ca219545f94955a3be29ea183d2f9207e1b5c97c931d264a4c3c1fd8307006600d49978922860f4c7499386d725f24c94987830726521d9c4aa93311b853fce34885949b87249c6e14955a63a4be436b8307264a4c3c99393290ece14e4999932d266a25547f9930c92ab25547e58076a66b1b5c98e932525f24c9c998c67326614cce3098619054a09727f9c19f0c26186499886730e2609747f984d9014e020c690836b1a314cc635486130c2a19e488d9293054a0bb2996ccdd0bfe33ca994c7612652354c2fd8d5aa653181c2ff8dfea64f1b5c97c931d264a1a7c35487650ec64c9c03a805f00ce4c449499316a64f4c7497c87630a721d9436b9325261e169c18383fb07ca1a7c88e903f26524c9c38a82e5067a4cb47e3932f8b8625840098011033625c40bb8d1519b606cc646532d8ec61ccc4b18955221e251c20488f510d2420c82e857d12ea25b40bb932b8b9614542c85327a5f24c9498e8765223a1b5c1838763207e4ca430993270c3209741fd83e50d5218542889293229a0bb41a6842f265a4c5c4b1899b12ea261499587490dca173c8b4532d8c2a0044009898912c2260c4b8819b0c9205dc69c532b8e66443c216893ca653249c4918fc6a64f26044bf8fc6a64b1b5c9905323a26e40ca990c06300da03bc07a8ff2a61f37ac98752f9a5f2283298fc4d30932117297cc3070d3e4be460287b1263d4be698e830707f61b5c97c531186860aac38a52f987ca1a7c5c392f926224c7e3ce8c0ca6232cb430a8bff07ca1d24372931108124c843cd89111fd223d457e833d263d4c8635387310b9e16945f0531f8c2a2ffc3a4869f0e621aa43098715094219ec036829f054a0bb426c80a70a120204926832526414c4630a8bff0d3e1aa43998613263e4c8c38a84a10cf60aac14f839706462d749888afca6470b9419e8afd0826352c69381a119394c7e4c6869f0e66184c30a8dd325fa08dc039807102ba058c33d83990e2a2d74172840f193a349c0d38ce8a5f32e1c4c6898f0c2a2ffc97c8c0d0e924c7c11881fd03f626cc870932197c22bf42e78ffaa63f2e1c4c6898f263e4c845f089b31ab6177453e53218b9e356a98fc61517fe1d244c6898f0d3e1aa430985ff043229f44d98be11ff62bf419e8715094219ec14f832304120c9298ec6d70f194c6e1bf8cf8a5ff00d497f4a4d8e66185430c8399073610b413d4a4b9aee33d41b58dba948b184c30a8a45149a192452549eb8c2618544f589e90c92279a98ac49901de135428852fb9c16357c0d281b722fa34e467a805d20550c1e5f6830725f54c4e9898ca5036633c2989c1b703763222985c6a905da3fcc0368071054a08dc6af53059aca18746d75301a602355c65281b3034233c49738d30a6034c0464781a5036e32349738c88a60306ec0d781c11a2a4b9c66e52a59472192451d4dd3a60a05a46e9517d9c1606949804307a54a0b94183930b0dae1e3434f86a90c26185498a876522fa4c4c33c829f06464c6a989c97d12f21a7c39986150c3219cc07784d900ee029c88f8081073247b41409312a62b25f417289790d3e1aa430a8619263a1c5433986710ec203bc7e3931504fa0c8a98ed03f263303bc94952a5a07e0c1c98586d7254a4c744be9318a63b25e4309861500da3fcc1a2911b17ce2fa45f58af70c92104c6f05319a54a4c2c18389790d521ccc30a86190dae4c5498b931b04f64c6298dc765060e4c2c399829f26330e5c989531782da01dc921c2a724854c564bc86150c321d8c3b382ab1f8e09ec989c61517d22bdc5ac93118826099c6c2530fa60a448c3b352a5860e1ccc30986150dae4c3c19c833d22364474887897925494c3e34f86a90c260bb48248322a54b184c30a833b067a3f1c88d8764a4870a8c17650b781de1422183c3b1060e40fe25090f69b0717ac54349b38316061c83d495d8be230821d8c69f0d4e1cc430a8047008a012c4da856909f2268c81f899e860f1b5c3c6879507f61a7c35486130c2a1864183843b08720ec43b28767261e19e412e833d1a220bb426c80ef0a12029c03b80810b0225721d8c6130c320e341d8825d1366) (ReplayFast.packedGroup 6 0x38c99b46998922463217bc69905ed412e248904aa06f00dc81b53f98e0603241954eb183ae076c75853f7884a4b329fac1b31dd147be19e91eea377179c8dd53f382ee164a9f8c5e50b254fbe86c83c8916b41f43cd4573854e22d22b7c56f00aa15ca9f6c0ef01554fae2a780fd02554fa601f814d0f994f9e7fb825aa7cb0a2c30e8239049d4f8e14b93e182b21f322bcc1590eba15e29efc0ed276d4f76073917ea7b70dac08f53d981e608da9ebd3b312cb259411553a581de4e929eac6950d4a0baa9e9c71305520d3e07a834ea7a3210440c53cf81e6448a9e6c0e9019d402e154900aa797024404786aea70f03bc9c353c98dea12b49e3c6cb0d5d4f167e7818f005143d60ae90f4909f0d641c3884f07854f0e348868b2589470e8c3835323854f0630b86150e6215849dfc49308f54a560b1822c865301bc94a432186521a94190527f8cc649fa9dec6cf0f25136e3bd84db0106431c9b653bb86b645b29dcc3e907894ede041901898ff0af40494c2b985631fa937c14724dd49c60af838f027504460889270a76701ec9d953a986024ea29dac07100da08da9d9c0d701354ec611c8268a75f49e405353ad8032004c0b3849f00ed238e471809aa757125403b525381de494a9d4c63304dd4e9e282845ca6fb05b49be53a589b249a2179c3770eaa0eaa174c2e90d3a0bca9d1c12b10ef4a7c2344453888249dc43b84528cfb008c13c835f0e6d18ee31d827b0dee19f29d0c1a727354e7e12c92ef04b94e7607580a6a73701f404d5041829e076c8205399855601da9cbc29d07694e5606b80b8a72719ac3638714a7234abc09e538f82da40b29c6c49508f14e2e40a822aa08303e482053898102038c053538789aa029a9c2c4410aa611929c1c101041604f21c4c3890e6d4e069288427266d4dfe28f859ea6fb0aac1de537b893e161a9bcc04325014dde009801900ed4dd6008801700ed286687f8a18a6e7127c0798508a6e30aac33d52a1829e4a829b7c1110a3e066a9b6c085010e1aba2dfc7870b7d08ee14c823aa6d70e54821534983c60bec05b523d83c648f2523c02d269127e64fc8a4713cd4da6220863308cd4d9e104917ea4170584905536581c640629b1c51d0ad122a627784f30d5d13de242844108ca113c410887c89eb13d427b86ae88ff153c09442d9809e01443ad83ad115211fa04ec2cd01390b46168868705b14d8602084890c661f2c9afc82904d94d76142823904a14d6e28e857d0a8541060db822320820472805c0f520154d6603f80b691ef23dc70a81a31c390c1e36b83070f1d4d5e17582f101da029a9aac54f1a251c3e06e870e8bfb380c2fe8e0ca6a7022483d52a5a54a28da922c0d924894d460238049249d4d3e5bf840f16b14d369a08d651b560db46725031a06209f29a5c14701f2049a99fc733040607fc1cf46518ca22fca621d33f188635da9a4d0b90fe204729a3c0e30102032a9a2c0dd268701f404c524b8c2618649255341a682339c1b38cdea6830da41b58d66a67f0a441458d60a52700c40178d6a8feb08e43fa526ba4d606d40d18cdaa4d7339c0cf8d22947b4a4c51e4a198fda49aa50bca190c96285a99ec02d006233aa99ad335193606cc6735335836a4cd299dc01700b6029a99cc041007a32f299bc081019d4cd60dc8c889af335e46d482871b2935e614a828b1af14cc66a7819f1a554cb63829178a65301b403583bca61701cc03a83bca5fb381c0d28d349487184c5214cef8292053c685858d19dd40ce0ae8deb840208b26e9c06325f91aae2c58d0c838f0f140e3880d10d115c609486ab0ae129163248bfe948729145218655140d31b6815805d25fd16360ad858c94971f8405b48e392ca088a2c6c10102410c1e30986150dae0c1c3aa858d11c631b46e98a4b1a8a357c6f5867b09461d6c6a94deb91c6374c36b83070b1a31b45258d5f1a8a0fec399805f00ce01b4038829f055234fc9858deb25fe048468a801d0202029c67c839b1fb20dfc5b58b4f02ee27c26f5c8e30dae0c1c2c68c6d1ba6292c6af9333261a2c9a525c7550c26185430c8deb25fa08dc039807102c6097433d8a4b164d374e2c683070c2618545f4864b17cd31b6471858d060e1d5430986150dae374c97c8d3b20aa357c8198c6d0c3a353c24c9322a067238c36b8dd3060e1d5482a8d5f0b1a40ca82ac6130c2a0aac33d8073077940ce3aa869f0c2640cc3ab931120aa354a97cc6130c322382949c6130c2a28e43258a36a48740cc636865518ed40ce325865118dd238e471858d060e1d5434f86130c2a1b5c502897912fa2f9c5f4864b22fa40cc65682e50e2a4c84949807300ea127c92150338366068467a8d390a72409c6e148e3860e1d54309861511c6128433d48e391c601d418387552661238e36b88e30f19260600e80a691c71b5c35493330c2a184c1838755094619ec15482ed055601b42c683fb0a72171c2e180a717b228145938b7f010605dc305cd211a320dac66d458d860e1d541fd869f0d52182c30986150dae4c8497c9033093e260433a93330cf60aac14f82a90e0a1e3417682830b4e14e404a84d9014e417403c808301020c94994858d140e28244fa89fd140627743ba86bd09521ba415988e3099116369968219033e347c68d8cb300820bec2c65329a61a34544f18b1902ee)) (q (ReplayFast.packedGroup 6 0x5dc2d894229bfb4db46fe54f38dd617943cd54f18dd617ac3cd54ef9cc23dc40d08f3ea9db0adc19254eb8d361a8c38a42d587e60abc19782d4a96352c43ce54e9a15e2faaa73d26117e1539615990cea89f1c0c8f54d7b86b21dcc0bc94d7289e35eaa71c6cd0e29433e86783c2a38f0fbc8e390cfa19e1e22a64c6f129915386424836ea7ab0a9c81c531185464f5498854df84ce21944238382a3b3008c0c94227920a23fc47888ad23b10896112804f044d503e9578142913f503c44f54dda7120bb2a6dc86b079547c67f487c123e20f0aa6cc8db22022182a64c6c729913fce25085089af73fcc1e54cbf8d221a3465f8d7aa9af10341ac8179288d53569e5819a905b1e7c33a46b38d660cbc8fc882d22594e76041939ca9a71eb45f84d938c1e364c5df54d1a796064aa67c2b1158518861aa83e72582092c31054cda006230aa65c1df1d6553263308714a98f0fc45025469895651a2a62c0c90429530e35282eea9831b3417654bf8e6a516425d85a4a80714aca01859ca97b1b34177545b8c1e516aa5dc5e1151d52e615983c8a96f12c486654b58d662362a57c5251ff151661ae94589ccf52bc73354b38f421e741e894b18d460ee2a57c0a9280e021c2d150298f4240a43ce54618ef643340c186a7097a5182a56c6c90f1952ae86686a30f3952a60648320a94f17bc62253fb885a4fea6c1c2670c7125764ae85ef1b0525764ae8a8ea9471bb4a51507da0fa43caa52d0d90b2d5286a5094a50be217a461754a598c6179c61e54a38dd62c0aa50caa3152a179454350ab8dee42aa96ac6f725a9527e8c6820ea93b0a6c1a3549b88621e82827c177209d526621887a2a8f751ec1f1542788560634a13549787aa1abaa4aceb91e4e075c7c34c178d82305aa49c4310f4946c612391b0a9230fec9f5548f8dfe481aa46d15f025151469e59450a31706fc718447588ea462aa45c35b084a0fec8d0548982d608d2a43c2bb27ed1f463a387d0a3d71b5c18391eaa90b1b3c3175483807200dc3175481826e14a40894ff59fea18a2a3fc35b084650340c4910f030a41eaa3ec6a70e6d51ee15d8406a8f305e40b98a34a8ef101c1ef44518c3a1142a3ac379276551c6a388f86a8e7069c727547187a23e02a37c18d281951b6160842707bd51ae0848194a10f1b043779086a8d31bbc46c54678092012c32254658d5a0bb2a31c269104f209c3fd48e380fa03740d088e28c571b44315544b8c1e512a4c0c06b130109ce1ae82729a8700940138d42a8c304440c9520d885a4832a2fc0971cdd517630786e711b1516e37388dca8b30d7c01454578d220f1aa2ac0830335514e0fe822ca8a304440cd4f43833e3d0aa27c8650b2a1a34478544d82ee2a7aa25c74f11e1512637c8640a88f1dd445888b711e2435434783caa88b00dc01982e8a88705cc0bc8a32a88300840128192a0471b2c81142d5812e1b1416a543f9de639bc0d98f80a87b0a9c1a3543b9d4e3c3c0f88f82a87304249385437837e07047c054359d563c540f88f909d633a9479181df1d1d3a960ed81d71d693a367468f791e1a07c47524e8d9d623c740ef8e8ca8673cc47bc81e71e1950c675f8ee103e239faa17ce511c2207c4713542d83523cc2a15c4ab0b2d41ae35c906aa8534b8c25983e0a84f0f8c35287a4a84b3d0c7bb81a11ccd508e2548594a8434db4053541d836a06e470d5357a6ae020c178511181da02aa773cee7283a06dc888541f8cc619029ddc42127754446a0e81ab1e5d3bde77b9111036e06ec70f541d9d92069476b4ee79eda3b9c0cf8f3c88eb012c23a8028a8370a7413d54198d461692a0bc0ef276d50560b0813ca827011c0228214a0c340ec4e185688c7708ec31d9060a8234ba403a849d04b218a2974c62f25d20962a07c8d10c7150361ad842307c5502e19e90709fbf0b0421383e28d2712a434988d921aa22cc7ef5409a106164aa03c0830151501641a8852a5cb057c09e459f831a4b92139c2bf04e60912296c59f0b4214b4a01c4bd005114ae29584bb0b3950068b592aca7ff1af4306824b055e0fcc46e882b1fcd4ff690386a527ed4fee37b82b7067a1b34191904905d54fae15d92cca5ab0adc36686ae892f125c23c509f8d9a12dc84f516b803e008c0ca45af895216bc8b540858152021496a53e38c9221829b0c35507d246ba960c35507ce4b02310c74110ce219447788490c421d641b752b58ce24ad2963c6150e6d489e30a9226a0a312a4828513d85164d82298c531258d411e025913c8d6f1adc823501b8952406a9edc48f27c54ea614593a88cfb423433e4453890e114a820c5f920814d2603f9348825b019409648558ea221528edc5b323b545a62f49168a70705349f54579891e15e29c0c15127b543d602390f489b7136426d409d81be02729b4c48d26d118ee14f863a88ff053423f4cef82ae33ba988c6cd26214a8e0a792a2a4cb035c93252ab85164aaa126c28f049948be3d8922ea4670f9c91952478b56491a8dac3f5236931ee3d48c7a9b271b9c6c940e381c64e029b2c15b270548d614292349ba71a5c6e953218d2e4c829a2c1a126894b6e37392daa4ab035c92a42e185420b8291dc15f2475240e3a4890291e7051c47947d785361f5a46dc77511b5292e06d8335149620ea99bc08126c94af614c92bca31b) (q (ReplayFast.packedGroup 6 0x33fc7ed554585665512ab0c6150c2619ea6fec77b1bf9557e47788e0892f03cc94644458c8a19042228496860b102c69e826719fe0c12a70c1712971465e1aa91f507d61cfca704f73854a096a162c361058a0f8a78fd19723953bae7598f7b03ae3c7a731ce631dd606cc7b9555d915a24342c985910d121c7c3cd506d8dce41b29f8c4ab27e1556e2dd86c1230d55660418028a16b092c7f3486b8e4e1c7c209886b2169555e1088089042930ce8718c328c37186c5b055558caa192c5fe55538432280a3fac0410fe947ce3ba91f2aaa342c45de5419a8321e928f4c17923d21c9c2c855418a2a05e42cb51f38bce05e4255954110ce22cc8f987270b2d4b8e1ec92e2a3df1b348f7554f82e60f22aa6c2cf159d552e38a80f50a1152760738315293930d62ed8c34aa93104c20c8b4caa8f0b5c06f82d2aa8b10441e35543832e49a415d82eeaa830acca345447a88e165aa9fc5d11e75227e3a6879a901722344054559913e1562843c5bb210d54f63db8becaa7711c42b455398d9642aa45ac5e1116a23b2a9bcbe10caa2f6aa9ac6f321ad54ce0449158aa63125423e552f8112064a86bc6c70cd64e4c897862721ae1d92a96c1751e754e662509398aa2316c436280972035540625b8fd0a77b16cca914ff98a3a3fe23b6c51d0ed94a3e00f802303350c3614d8241061a09e2275c89909d51fd614287f4a4f71fe4412928ea3f701ec05b4f998e6e04442cc819a9d5f0b7c11d4e67a55e04ea445c49b007201140738572909b15f429f484b85ca4f7a422c3fb24f51f460b1902a8e8f02a40559407222248ac00e806b02423b9a30dca11118a303c4048b8b0efa266c4cb875506ee186c5f2851f0b860edca888b3106a61d1c1fd8acf0fa21b245f8884517723f6425883d5031a06440c7907b21564f247578bc6908b130404b85b71ccd1f4650885c32a0246145fd47478f264ef4364950117f5186e59888c5181e44dc30d8bf08e73007403581208c37231460788091716186ca94462f84ce300a30dcbb90e760e9c1a98a1110122e2c1f980970c36091c1b7884b109a2234417880d20ee3f9c1688fd7178e0abc1968a8120e22c0230dcbb90d8a284404b83f305960ddc3aa83b70e760e9c1a988c5181e186c5fd86cf0e8e18bc22584cb111646c42fd93ed1cd1186e3b98a11118a303c4048b8b0eaa0ddc306861b0e720edca888b3106a654045f885ad24222b3c1f9824b2a4e0dbc323864b10962114601888d0fa214545eb89ab23f640dc5e38f9920ee171c5dc552b8ee6455c28a9180aa031ce430d95012a4e54a69088aceaa4f0fcc4645525812e2b3a257c6cb1fbe1ccc25790aa9d5f2a042718377160210f406980b5082e3aba8d1c2c12345548e28a85df21e53ff60398236918b1ed45f84809833220245f8480f97ca45545dc4809833249640cc8a1106b22fc440891372a2e1b245dc905d17ca05dc4048095012e2b3ca888b310e76203c45888b7109243541b78d3d118a091c58082ad067a0bb2407c199226e2ee45088bf12a2e2044364905d17ca202404b8acf1662544425481770b6e0d643a3915729ba164c8658bd7178e17ec54086f5101e219469e88c5078a2c041568409067a3ff2407c73b117246c43af8bfb0c8e192c8fd8c02901312a40bb85b71012221c44888ad101e164c2ff81c8901312a40bb85b71012164c45b90d5118a1a1ca8e480982ee16dc2ff81c92a3a20243439003118953760bb92f58b5a173497a44cb8b62132aa64c6f7056e0cf4a6e83249feb177c8e746618d8e53243308ff4aa43151c290845caa3f03e452354f187d62cc2988c343262142ae3be90aa88a312342285437836650da811c77b20454d2606d9348825b0174096547f8e9653c28f5c77723d547e6354947e91c31afc8fc423f847e23828e1c73f2385547625485a90991232635f91f904962322a8dc6cb0e2954660a78a46a363212445c836f23621d7a88ad1151f223b840e08e50a9bf0d64a6f8d3caa2f0fa459855158f722f7aa89d185140d54461d38b30aa1f127c28448118f7230220fbc21902e6176c46d881103ed1a3e45888b711e2435434783c8aa1b34f457051c78d86471aa85c6cf2905401e0649006aa1343541e455078f8a0c2aa82cb2b2a072b841978aae9af710346bd4d3d86b234f2a80cbfb0caa3022914c0f9245153fe15983c2a9fb2ef42e78bbea9f7110c22e51f79fd242048fb54f98c8e0d5e36686f706ad53de28f924ca5a34b4419851dd8dea47722b8c14d0ae10e1e020803f070d4ee60bb93b8a3ef47dc2cb54f58d461382a70d4e110c9513e2e18790a4bf1ddca2741998f4e066492f51fd886e084a83ed4f30bca41f20ccc7ad0f5e2fac0cc90c08a331c0c28c497b8e0647b24bbc2b70dee0cf419141998332498248cd0d5123221a484185150bc21e6c34485968f2f2f8c0bb8a0e8b2b1bdc192451ba096150a28cc0c906490e162e1937e856b22348fe41998f5e066439d8b26849f46143c686c917e906663d687af07ca103c3a383590eea46545ec8beb12ee25ec89b86c9175a1e3425485a7140a05dc1e2819910ca21a44248847210616542c987230a3614643cb85e929ea2c9c1d3837106de0e141c18147025208e414287fd0fee207c3dd824f056a1af434954f582ee0ac43ba84a90d8a1a4c3cb8592a847) (ReplayFast.packedGroup 6 0x3b49ba9018a003128c6424dd3a1f232460d981a119b532161549560949b184c30c95948c434a3411b815d046201c4526448b89165604ae48375060e184c30c8c0d17f6122cac08f73159e1afc4cb87332b060aac14f839708122cc41258d650c421d6c5c58d6f23f2448c5088a8117e2086469d4c6d84322a02245c48b0c2a184c5fd95b506ea0c1c56786970f1e565cad544c78932150a245c2a92b050dd639886130c2a122c63682ab06ea19ecae7923f0946150a1bac37507ca303c3098bfb0d76265c4cd8c6d09163214ace83b32aee1d8459888c7274e4c8480084c7159d231e196834506822b3c580824b11c20abc4634375932e303c4cd861317f631b4245959d1ba64be41d9957716620dd41a28c9086eb122c6e98b3118da1d844cb899b2b3a4be4607861317f60e84354869705d64e9c5678375098f131c8e54dd389164154636cc0f18da122c642861317f62b3c97c95aa98db265ca7891f9091628444cb8c8518da33d46e98d5f25f606cc0cf8cad274a34e2a78cb8b190a53c42008dd098db31b42458c8525f235dc3098bfb1662092c56790271a7200d48fc8a811ba616346af81cf1a2531b62008c850d521ccc6e8954d18da0f84ae9cc0f29e22e2aaa6cc8509164be46bb8dd10d521a5c65682f12a99573e30986150556127433d50ed8d2e43b2adfcc8f1a820b3469d55bd853e09ea452cd191a3e0b34646448b932e56fc452848b2b7a3214598840123f22a04ae9858d261a573c50855d38e66185430c8399249e0f44210827b053e357c68981cf1a7156f63098bfb2b7a303a245d5bf2b5e122cae955d59a7635141b38d46aba716349a68b30891756bc45295bf2b3a1ccc20382e509160e5c20084230b1a574c59850f9a1f23372ae9d30d2ba3284454095cf84322fc2ae6c4a32ac1572e14d908cab8f13ec2e448a5ab3a185430c95c72b5e03c40ae95cb053609ec19e88a5080648546e2c1f904592296ace95c72b96185430c829b04f60cf4ad7936b02ba03c49a88c850d524b344cb8077181e22946e88dab2aee128c6e2875b1819572eae395af02ba1ccc1cb820120fd0b663ad82d8ab9301bc0369560ab8f4d44ace873301e65724ae390330735571e34b869f0e2a128430986152b8e0a7c0b587670cf557269a8873307320e5c0ae95c78d3e184c34b86150e2a1284079829f256a19eaae2cda31ae60b3465255c39b2e35941668c98ab830a3c1498d6299d335a46d6836b19d156feace869f0d2e492c9998714a38b12ac8e2529da23e56ba19bc29301c20cda642c647253a1d9464255bd8d521a5c1758b311923324456755bb89aa1172adcc6150c2e157423e55b79ac218746c44c858c26321430a95b4ab03567434f86970e294a76323959d0d3e1a5cac0871499230fd46485001ab3a266c4cb93a716624be435d83a10d521a5c483888d06ea2b3c99082ed1f8e025427f8503178e498c8008bb886eb2414424873d0e620fd4125929d06e956ce01c93a6898f1cc426353a78c26185c24c93a71f8d5606ad986152b6a56cc3098c858c2a560464255b59806192c60655b3ab3a1a5c4cd90eda1da40faad8c219142140fe81f80f51f8d56be39986150c320e643eb924ea60b4c1469d448b8d521a5c176833d0686423216cc15909160b6482655ad86aa0fac1b755ab9662092c6bb559dab3a569e604861317f62fc4acd95a70f6e4be46078b311aee0c1cad4c24b159d569e3098615094245e2acecc090c261854ace86752b3e1d9c2518bf10a221edc89b8c0eab4b1edc60755a3853e4232ad0c7310e661cac10081fd2275567e309861500de01b433c559d98121d94a028bf0ab37184c30a8bfb0c92300aacccb01065e2b3aa02c7b92809565e309861905be5656150825aab271a7c354842d149a07fc1934dd39ba6405aac8c22d072e08041cd558f9ae618746f3558d8e62562e24d8540a547001495155898ece128c88d558789c603429a9c10926a55616309861500da140433c46b3855e1acaac1c4a12ac15606601864b17f5539e34e86a50e2949866078c090f66303292cd25929ce2fb292cd25918161eac6065259a4c24962163c2c703125032a1ec0f12879439624f90e4aaff124c03b5097a12e47e4856557d8f56283aabdcaf5065e2b02a3dcbeb0f522fba1eed47b07b942b628e91fea12f108c84b90ad053a01941de803500724d6a7c5c57d0ec53d9e7c58f66aaf3516439b48cf921e233c96d55778ce219cc03b5403832e064c28f801f280541ae37f84ad09f1401683588b29f2b55b48034f8b9f2a18cc7c544458dfa09dc22291ea8a5b14ac802852c8c7f199431f5575808e012c2b4557398121eac5f55427a0f623f2978d2f1187150660c694270e6a5062a2bc0a701561b349b651cd820247329d5c04b275550163d88c0ca7734314a02830a936f0a4c4db51a586aa4ee28ccc3ed2349404ea2b9012861312a48cc430386121a2c18143058dd20c1248cc74b123147de36183f90f1139ae0d98e6a9223074475d43cb8bc2145448c91f707962444ab8c68b0f3550ae28a942aaadf1b2482e556d892611f2ab5c3550e7e433aab4c74b0bde1e6a836c74f20d951f63bd947d0b49559e3a4879aa9bf1d44a6f5565a5823faca3f55638972031c27c54b587d2469e0bb91a6a38b179c2c94fdb8c1a52d267fc2b3238a))))) (q (q (q (ReplayFast.packedGroup 6 0x120ca7884892b72378aa26d24b26360dec6ea837f1a0e03c4819531b99d605441448d6b04720dac13487d310ae0ea2413d24b1ad60dac675823901e208b42c68121039a341c07b837f02964c6c41381268f971f2c3aa8c8509461d6c6f253a79bd6375241dc37706fe0dec6838dd502ba080409d47cb8eb237b2329d44d0742098c091924f06fe0a2402083a9075a4e9c6b5929304720d9c1348dbf0fa620a441d865301b203740708cc9193e366c32bc0810149194e3aa86130c2a1f2c24194791bda194c32b8b70a8f3184c30a8675190a1c1419a8d9aa89b0dfc42b86a10fa64c6c005812703b637a29d3c37f051201043098619075a492c12f93331b360b2c6f680e1066220fc412931b04de000432987cca68301ec30a8617272a138c27293bf1bc54c968238de2a6370a241bf8268a4c33754818c69f1b5737a46b0c7a51a431e641ba4cc58c2a186417a830105023622638cbdb04962b02637c0d901c23302558cbf70f5e2f9a525ca4b180a1ebc6374a4b8f5a1ec4638487b853e560a305c64b0c923012226c70718090f6e69081cf03a232c21ddcd010202338a1bac87b06ea331430584091ac20eec580887b089a1a7c354873306462a042068b8b15620f6a1ddcd610c1610241ba8b0107761a7c3548615202a492c19143bb90f656ac226860b06ea1aa430986970c2a18641dd837b1b56359c6c09031149536ae930887b08010eee43d95ab24c20eec2008daaa4c33584580899721d53586226860b08121aa4399840b082e2a045c5899b132e4a741f14cc595564a54662487b8c320c1c309860b04be11341dd83750c36292c3b2864710f531a61c08d0290f735946bb837b15563582317c7650ece059cabb460b86ea2d843178b010c1631a443d8ab195620eec93086130c2a56243b252958c2a186414d827ca1d74a5402490ea918323046a250eb8d3e1aa421390eb2529182e3058b30a52b1ccc9d351b981ca4a52690ccf903c632da662c3bb0d3e1a5c3b2871524c1182e634887b198a182c8dc8d2102e21cc43998a81142205d4a3e8be4a373182c0b88c6910f633a6354873307c61002305c6a90d3e33148988c6910f60eec1ba86150c16348419183271a4e40546de8ce89a43109c200460b8d521a7c662913118d221ec1dd83750c26185430c860b0b1a46e4192827d155601b40388283205634846598d1f1a720e9401e8407045a566c6018bfb059634543268995264946e66de8d27063a4c6a6dec0350c32185c04481030051182e6628c6910f60dd434f86a90c2a182c80a9333064610041e88dbd1a71182e634887b077633a430590f987a21002878d479289a2742867c1790ba216ac8dc4dbd8c8e569a682c3590562433a662c62f160131a630c83070c26097c6348a4b1ad131a630c83070c26097c43d862f0d2e31a41e88b01149628442138d19150205d482e8be498d321ec18383fc9557185430c829f04f921ee31790f92b6a21ec6de4a4b966256a45fd487b877636acace86a90e6621ec1f08b3121e24a7452595d11a8d292e39986a907c20eec6d5959d166243c494e823090f72cc41dd8dab06ea185430c83a3074a2aac6c0827d05020c7443d901500e20a7c6628d99269a37446348d05149640ac6914a4b80fe078cacd8a4a98d30404aeb4aab877636ac1d383a506ea184c30c837f1a0a2aacaeb807102b609749a04aab877636ac30986150c32185c08081092682348c999825d1ba201d43198dc108f611f4adc81351fc21da45558c6902f22e8aaebc13b039a081c100820b1a46351c66280d926b21f844098221024249aaacec04700925672adad5ab060e2cc456783f3142156ae5988c0f07ee2842ad3c3750c360eec3b255a599fa344c3198d08a637346c67b837f1a41230698d8d3e8c5f0dd430a861905ea0a0446084370c5e3612460c2f506ea1854317861506ea186417a82811b0a10f4ad283d106ea186c30a8c030c262fec1dd87650c8e218446688c10f82569c56788e11661569e3098bfb0d4e1cc41838c0f14222cc435d91870b4e16cc2d18be4ab4b1aa439986190c2e0f840c481851336265c014559d9a0a0dfc6c05599ab323022aa6d54d1aa15656271904aab0312242438e02a63f184c30b931eaa9b34fc3198d5ea9e312342478de4a5db185430c92eca99b378c30e8d6ca74f4a747ef43bb8776569c1ba869f0d2e1c541539323a23a0eda984cc092b4a2fc21a7c2a7069d4bee9828d5ea53b06140c4907a8c37186c606462f960218bc5b050f98c2a300a82dc6130c2a1284984503f8406405a463cd410c0e367a245cb8b08162d821ddc2ab06ea0eec3b083b50e62184c30b807302ca15042a184d308b911361ba8b608777185430982ab06ea19ec03983ba86eb567434f86970916266c4cb83750e2a40fc3b2437586ea0c1c56789971336184c5fd861909165674889825b0ce2231c2268fc70ec22cc407780f304962fc4adf86071add1136ace83750916231c3389323060e2b3c4ca8999132e266c3098bfb0c32444c12d875506ee1d9c87c816121ea2cc4abb824b01aa14146b58d651a762ee422695c120b543e61ba8647060e2b3c3098bfb0e660e6492784092b4610845c58b3111c2533496048c7ab3a122c33886470c262fec1ba8307159e1afc4cb899b0d2e1e3c1f28b31118e55dc7e3929ca0ab) (ReplayFast.packedGroup 6 0x353c0a78a1902360b2c07b80f920f6341c03289c1040a51e409d949d05ea0ddc8ba8d8888fb015406e80d71a9e33241d5c16903f641fa0a9c0f500aa054c06e80d71a9e3554664415381ea015441e90ff0d3e054c04c807b199237a43ce83750f3237541a7c31726cd054e97c8d6b20b637b414887cb005a0b2c125834f0e0a054c0a2816d1bca53c43ab865e82a74be46b580f5054e0b2c82d834f0e0a092c6f682910f9600b430990bd0eaa08dc6a7814f0cbe24b41d54055907a43fc695847d193e069c6628d9b02a6416c02a8dec82a72dcc6a7883d21fe34ac23e8c9f034e33146cd816901f61fb434f86a70236013c0a9814727424d0c6f28d0709820b2c24f93732b7213e4a1e80c920fd015641e90ff1a5611f464f81a7198a366c1538b731a9e05a43548055076a013c0a9814727424d0c6f28d0709820b2c9b98391071e50f49fc907e998b037c42b934280ab2dcc6a792f91ad6015407981691a5611f464f81a70f9620f487f802d0d521a5c15390bd076a1d5466280d7199201146f5830721da0d3490a8cce9bd705a4a4e933f20fd331614893430596092c1a787050cbd01565b98d4f02d234ac23e8c9f034e03ec41e87ed21fe184c02980552686492408d88571b7e366cacb82a720b635ac6f6824b12fe0eaa5b9cd2b08fa327c41e90ff029e4d1492482cb10ae36fc6cd82a701ea416c662447d9a561f2c92792f91ad611f45b9828d0522470223ec6150c2e120c0298deb206237b4a3c84891a0e11f46f187fb08f61f9c27184f1247a33226f5c0ef00663794a788deb090e37b40af8de3055640823e5c0410f964bb46c4524f81de4a32924c0fb107a1fb40d4811b06da4be46b54b7381de34ac07d883d0fda353c998814f02364be46b5836d1b7e2dcc6cd82a720b60b94662c347264648541fe4b73805a353c0a780e11a564cc46f481d52175215e309861905960b349248d6a9077073441d81d11a0e50e4695483d8fee20f49768391071a0ddc6838cc51ba920f65b98d89107a341c0a3924f005a01043fb847d0f92035407c885705ea03543fb887d093e124c2508de51bc637b423f854f0c660734057846b2b0e33225b9cd89107a341c0a3924f005a01043fb847d0f9203543fb883d08fa341c6c4882310fa215c24f8493094237946f18ded0a9e4aac319800d08d1215e6c4883d1a0e051c927802d00821fdc23e87c901f21ccc395861516e637948ef90471bc649dc23f8381039a375441d8d9b01c2215a5b9cd89107a341c0a3924f005a01043fb847d0f922dcc0b680f9028e23cc09581cd0702375441d933d1b3511f668386150c2e120c6f590311bda12246f1847b08fa13c42a48de9199207c4479503185561d84ac14deb89061ccc39586151bca121c8ef9324998b4d2c0f98de8907b20f46cd82a702be33141da483d8d3e1aa41968deb064a03a40af90311baa1aa434f832d1bd60c9410593591b120a1c98d8041107a00b49c18d4f029e4a4c3e4538382be40c46ea86a90d3e0cb46f58325041608d29acc0d5267b0384996c2351a9d37ae8188dd51bd6035406f80e101b6327c6a78cc9010208040654deb9b120a1c98d90311baa057c020883d005a4cb49498deb0f914a4e3098615090651e49498dec9bd7053c6f58d4ea65b3624143931b20623754662883d005a1a7c9968ded28f2209c0a78d4f04021e7421e532dab3e1c1419a531ba06237540af8cc51b120bd498d8d9b05f63324105813b003a03a4065531ba062375415388e6a5274cb419a5031881240c2662c69f198a0e3c6d5cdab1ba9493e143828b2383366c82d8dec998b0ddc3fb8d07028e03e40958b739bd22c562a486150c2e15342a98de52a62378a41dc1cd10763324073831726ce34ac0e78857a02e353a41dc1cd03ae353c0b4907e86270a9c30a861904fa0c4c8468391062a0ddc6ea8d07199207bc9a5482780820a2c3e447cb808200fc6c483911a0d0eaea78848901ea4eac6f141ff800203c41d5837706fe341c0ae81ff04590eae3e583aa83ff08040ff8dd5198a33221d5c0f10742098c399924b04d20eac3b2959116b90eae6b583a102d6058c0ae876919d6493c1b58b1484d3184c30a84a12235000614480410c26186498d803516e620ec3e591c1267a353c0788163104e4a4c1d58d0710ae216c35087d304d2000411c90b91ad60a841708c9f01ae33240228dbd21ca01dc6958de509264e0c6f1533d907647043e58b73051201043098619075a215c42d87d304d2000411c90b91ad603741708c9ea5274c6c0ad8047107647043e58035051203c441383ab2016215c6f687d304d209bc11c86331ad6378c150957ea38305140aa814b1a9e341c078869f1bd21e741ba8799274d45d60208d6b252608e48ba483b96e64c6c01a828900821a9c35486130c320ddc1bf837b1a0e37540238101239a41ec41d81cd0416081c0498d4f199234ac17081552b124d6494991c096e74c6c1d082630c2618543e5933d1a0e493c1bf959d1bda1d945b9864d16e95676241944d8c26185488d533d806a011c0ad9479201637b298dc6130c2a492c98d837f1a0e4cf424194791bda446e389911aa67b492c98d837f1a0e0dec6ea944d1a9e56246758d6b06d6054499e8289008242e442d959b8f960ebaac4c0d901ba332464f820b062e020406a80caa8f3)) (q (ReplayFast.packedGroup 6 0x341c0f880b90fc2204c17c82371a9d0be62fc81bb0292088a179c09904a71cc429f41ff81de136405583070b91026604c8de9000233ac0ff82530bfe353a129c16727b107fe04c8de90bf6379204ccde90132379417c800119d600d4398873303fe1624a3e93a5193e0c4c66482f300ea017c0368071136608bc6a785c103be14249a084e304a50c4e0228dbc85f315242a582211bc50bce6f486150c2e0bcc9e08c21090213946f142f3815a37a40008ceb006a1a7c35384e309f2124c11091df21ea353c0ef934104a722ec2f941ff813237946f4800119d600d439886130c3207fc2a485632aea4f042b0815b020213c4236907b199200f412983070b8e4fb464f802b01ae0bcc87a825b26ea353c6b580f52b0a055c6cd8ded051a51e43e742f3860e4fb464f80d7000233ac0ad806d046e353c0ab81df26821f84409822884a702643988de903fe15849e084f1199255d40008ceb006a158c080907b00f211b4271815b0a9237942e484d909fa13ec64f807701ae094c3f280b9039a077c8d98d4e84a7184c30a8e010ade1d5433a87571bd907fe6f285a70442378c2a58a2903fe31442e484d904a62b4c17992f91b5e1d6c3b38bec85e7184c62586bb0e7a185462686a90d2e0bc41f28789120e23bc30f86470c961d8c5f642538c26312c35d873d23ee241c477862304962cea0ffca29060e171c9f681ff193d088630a86172ad907fe569809718210266000853919d501560b180eb046d000600081ff193e01546a79331036e0c4a02ac0991b3601546ea81ff193e03ac34f86a90c2a186411b862100e2057413e8d071b120c8c1c0885880ab07fc64f80eb0132366c02a8daf02a2185430c8231039a07f410082031a56341c6648de901f62c5409487fb046e18843f3807104fa4d246c441ff8002069c0d98d2b1a9e07fc0fe823083ff01540008099034e34ac0d98d4f03fe36246cd8daf0d3e1aa43998dd506460e5c17c837b15c507fe34f86a90e66185430c81ff236607f40fd81f9064e0e6414041ff8c2a186413e908d2b2608c204cc00100aa36bc30a86190132327c0d986531a9d026602a8daf0d3e185430c809903fe36243eb8daa813300046a79331036a212c6df40578c32185c019955880370a6c18a908c8003000469580fb00aa36bc0a8801b02361fb440a80991a9e015c6cd80e1044207546f4405780aa000469580fb1b5e054400d811b0fe6217402b959a813301546d786150c32194c1988d6b000234ac07d80551b5e054400d811b0fe21f6c6cd8253193e0b3404c4253822a1cc412993ed09b21512129c3311ad6000469580fb00aa36bc0a8801b02361fcc42e87f1103a015c30a82cb04a648d46c489e9075637b443d82f315550eae02a8daf02a2192c1d74331800234ac07d80551b5e054400d811b0fe6217402b93331bda1d641d7409980fa037c04c401b800234ac02a8daf00ae054408a802d0e621ccc39586130c2a186430b836b06d235ac6df803724960974999801b04be41241738d9b00ea37b41658d89193e037c02093430fb21f349bc94791bc64c9c89d400180aa36bc000836b1ad6492c999847c800301541d583310002353c6d786150c321934329c1ff1b121f5c930464d9ad6327c35486971b360bb416689d2875700046a78331193e0eac02a8daf00ae054401686130c2a1864999825f209237b41658d89143201043e489e90c9a279a1d5c0551b5e037c06b8d9b199207fc0fd8d89062a1c42198c1150e62215a000c0551b5e054408a800101c2037406c8d9b193e33249258033109601149a9934d1bd2341c58a81db2451000602a8daf00ae05443098619107608841d58dd500020dac1b48d6b1b7e00dc12e801b04be4124173806d0596362464f8331013201e403d907b199204249b38d0705ea194a198c7d90fba210c41e40578c2618541418297052637b46cd8713094219e2000c0551b5e054441d8221075637540e686150c3221043ec883f0662015c3eb8d8900020bd49ee8cc903be37a202bc055022a35ac6d781511b36247402b9417193d015e01682cd0132286449f800700ae1f2248ec7310d521a5c1768857a74a1512198c6130c32492c6cd825f20920b2c9908d8906620bd417d917f1991210602a8daf02a21fbc08f483b80aa36bc40b8819108220ec6b5883d80aa36bc9258d9b0526054401686130c2a186430b933304be412412e8ded0596362403a93790662378c17d847b09e2332241dc8150fda4e0223ec69f0d2e37b43b2871514850eae0f08de880ab045439880550a89054e17683fc80ab054c6cd847d1a9e0eac02a86a90d2e4e9464f885725f20bb44eb47cb852a4de23c9c0ef01d2327c664885700f6026223ec05501e605a434f847c82a7015434f80f502a60eac6a7816908fb514c6d543ab80aa06cc0db8c9f06274e946f34153a0b637b402a883d0fda184c30c8153193e00cc04182e1109635ac6df836d0626353c0a7811b01ee03e483d80471a0d0c4e34b884b274a1e4c1538169217a0ed44f5891d21d9054e07a8153251a353a0a9c47d107a43fc1d58cc900f6026416580f5054e29346b5834705ea416c6f6829102a61f2c3f6802d0d3e1aa40a7811b01f2341ca3c87cd21721f943fd91fb062620ec19543ab88fa054c82d8ded00aa20f43f6804525f202246b582910756) (ReplayFast.packedGroup 6 0x412a05cc56f17d9024e000809308ae02e2096c40f06e9047627185d9294103ce27185d9129102f665084e5195102ee1258d7481731854271904b1aa213946ad409389fa000405c80930c26185c6a8849108ba13040258039263e1e4c6ab8c8f1ab64ecc93281eb03e207d43ef81cd1a2a33e46a5886f0212500cadc83d11aa6351c2fa85be81270004309861709324c7c079879308ba130404980bb1941024e30986170932117430a904b09f6418c260879301e64c7c056812d012607340fc926523be15f433a8a43195902e627e800108d602f4309861709324c7c079845d098202e405dc85924c902e63c9803d015a32b424480b9192e036c14a80bb023a05740798dc4823b1e4c645811d191208060a3951e823b1e4c645845f0d3e1a9c29d8ca323be153c27c8a1e8177036c24c87930072323405d8c8b03c648f43f287ef0ff2228205dcc8d00fe0a5406d848901e600f4056804721ea057489c80f7020232245238151193240b41518c9519260bec11c80bb255620a43f440b98f26126405680390402323403f8857023a013c05c87e50fde1fe44508c8b008e44e4286810119320544644411d8f264c7c65280f3023a0bd4ae58c95060232748198c8d10ae01fc6458ca90b16154c40242018f26117c34f86a70e6208040fc8c8b0ad213e46548553143d04763c980ad0072323442b807f017e1f943f787f91142322c023913901ee040408e8c8890af07ac6544201a63e03cc09640bd893a02f406b80db0f26513464b40bd8c26185c24e845d098208043ec87e527664c7c0798793289a325c42b80bd10b30734096485785ea0becad18c948403184c30b849d08ba130401e88bb039a49940e687f90fde185c309849d08ba1a7c3538731263e1e4c2ce885909f6215c64688a1191608043d28c9d1a4232a2450d26f01fa322423f88a090af1a7c0fc8ca90f3a215a45dc613093a18540799017046a01c47e5867a90b31fbc309849d0c2a19e48bc8283054a3264649802f2702216464488a18a76328a096c12d045d21c633a91790ecd216624393e088d7184c30a861709324c7c3c9845d191e1304015807b01ae026c93287d90faa07343f080bb05ea11acad18d3f05f6446c6a0446b8fde21c401e8d5f091221646a9853b19ba49bc67c846b1a8a054414b87cc88d711ac1c8c39125d911ae6af848908be553469f846b0602152491d8d4a90b31224412803d0e6215ac9ed85411a8a4be469d829127d233e408091cd24e20ddc1c88d4b275234fa420cdfb0a9e343241dc3ef0f11182e39886130c2e562c22e453d8f0e351a27ec0010c16115c3c98d15191e374c0d7853d1aad115e000931f01e605ae891873108fa1502096c6130c2e01cc038806b02d6115c22e40938d521a9c04980390e621ccc39586130c2a186430b804b0922418c89c845d09fa04b411781351ffe14ec89d412d82d604b23eec7930001115e39884570a82058c9bb81208f27184c30b84992b75182e000879310761f74305483d9c0e37c42a98d0c8c1702b4000869f0d4e1cc430986970c2a185c41e859d2b1a11742a0816b01e608bc6e281cd03fa1e941ba884110ae138c27d84f920c615242be867510b217dc3cc8a4b18f61e346f0860b18f121666788ddb194a3434479807b01ae1fec3f388a090af0dd43988615209615a48718843929e2522420ccf31c0e0704654483da63e00022a5d307107a152c2a68d08907b37bc2a98d0a90771e4c00087e319b91fce023810900ad1f8e309861709324c7c22e8d5709aa070464747938f2611f46ad4793800214f43c9847d1aad1f7604193868f27000429d86150fba412c3c984e508fa35423eec53b015a1a7c35387310c2a13e4831858d0ac51e4e35387310b4e16749e087930d3e185430c8c21129230dc61785e306ea2a1c3d29287086207f4581828116c6099c69f47938bea11f46a9457181fa15c2329c731008e012c2b2464d808a475a311c16726f5188630281bd0f0e28fa2f9c5ad141d15be309861524850dee080907a8697491c1bd834a8903184c30a8a1688fb058c9ec43ab82c641121bdc5ad0b6230621a5d247147e16a450e43318f62282a18ad22f28f50be626c93ec85e728cc2da8a12813316dc2dc8c1480ab1a5c3c640018d4e1cc46f480991bce16741798d2b0b16000464f81af0bee28ba000cde90132379c1798d2b0b161a9c398859d000233ac01a86150c32185c02a804501024cdc01483070202341c58a82f90ad2124c99342f9988a289c2dc8c4680ab0bcc6958099000233ac34f86a70e62332417c84e309f203bc24982210a920c5468380550ac649140b3932c862b1cc4adc853e85f3332404c8de90e620be429f831509ca378c191c49f2b710c566f480991bce0bcc695858b0d4e1cc42ce8c2f0bf24f3c6a742f985e634ac6f48cc903d602646f3858b0d4e1cc42ce86150c2e341c58a8055151a158c2b4849f08f50156179800119d6015410742f38d4e1cc404c859d1bd20004675869f02060c4c1798c9f25fe020c023804b221655d40cd8d0709f20d2c58a90e313410bce0008ceb0626332406b80991bce37a417980f301ea353c6cd81df0bf206ec9a087e30fc243fc4098793044605546d742f3800233ac1798167093e1a9c34b8099012a13841898cc901ae01ec6f38de90d3e142427184f92b72))) (q (q (ReplayFast.packedGroup 6 0x335c65e913d19952286309861911411efe13d8377012605140ab86130c2e000424c845d09821cc42a087dd0072186402280e9125e24b406e87bf11430a0c12e8c428fbf09ec1bb8093028a055c30986170002126422e84c10e6215043ee80390c2a038445087df008a03a40ae87e3123616fc3df892d125f3f1c3b447bf862600ac3e687bf0fb2026c03c8005000e01f41bd8d1b254e33da48dc27b0c2a00043ef815d0fc61cc424c85410626228404980e1028a055c309861708ba13043ee8039123624b449b8043125e24cc49c864b1bf124de015861315721f3416582cd0fb240dc9cd8d188fbf000424c827b1142024c070814502ae184c30b845d09821f7401c87df1176246c496887b114524b66568ca5123b180c51e491b8ed20ecc43748e38c26185427d92a49177184c30b849908ba1854021803d125e24cc6658cd70c92412c27d893690f7123c43d8cd6914700ac30987cd15721f6416582cd276640dc65d48a1852a0a341498d7725f236ea43dc6130c2e000424c845d0982024c30a87e3091e412c27188a11c191f7e04980e1065a09ec0a281570c26185c000849908ba13043ee8d7926721f6c01587df1b2a32f424794748fbf024c3ee86130c2e000424c845d028a09ec3ed802b26720cb46bc80e102ae13043ef8cd719a2123c30182fc8fbf00ac30a93b305f61f643ea87cd0fc21f8caca92548fb71aa434f832d064a329464387df192909ee04981450e62000424c85410fba1a7c354944d0ff215e43ed832504f632546438ca5192e1f7e17d860313bd09ee0008499289a024c0ab86130c2e1174260827b1b46330430193b321fe205411181df1b491f6e2bc87310a821ccc30a804502ba1f7c1cd83970ac24d922bcc04910f509ee04981570c26185c000849908ba130413d8d8f197a180c9eb427b8d521a7c0008499289a0c9413d82fb13b909ee00080930e663344301892b1145051630986170002126422e84c10e6215043ee80930d3e1aa465180dd0fb61f543f0827b289a367c0a28ccd0af222ec024913112360bec6c6457981ba2aac6c682fb23f607340eb891c828b000424c827b0e621504309861708ba13043ee8ca3012637ec02280e9062634bc45d892d11c605142bc82ab2115238e049860511c524b60e681cf123b473468548bb800221ec39885410e66228e3ef858d073521ee555887b0fbe1d9a13dc731000212642a086130c2e117426087dd1946024c06e87db21fe228c0158e0304f61f8c6c68cef104d1f6e04d93b300fa33341898d2e84f71f7465188a30fc6380c6f780430126037401586130c2e000424c845d09821cc42a0827b199a0c4c00d8d2f1b3e01f414a858d0fb509ee06e802b0c2a18649d987d90faa1f8445d827b04fa0bd48fd81dd03ae37641ca8d0a91770a0c14e857926f1228e30986170002126422e84c101261854825815d09c633346ff88a183be4992437c69f0d52185430c829d04f609f4816838d01ea464242ccc9325f2326242bc8571a62067c6784857834a06dc66d48418c2a34bc68c8cf7005e0a4401f87cf0a92153c8318d2c903320640d281a31b910dee023837a903334c40de8d228fbf1274309861522f256ccae7446b8126055c000849d289a1fe430a815d1942010c24382fc8183024c06c86150002477c83187e30fbe4c3c3c984fd018232b46518ca51916328464986030a9e0a443e740c180021e4c27e809301b2184c30b849908ba130401c869f0c2a186403d93b30fb21f543e687e10506310c235804904fa0bd40148077016e03d406081d72b820e346814571990e328c6528c8b19420c4c301854f191a073c2b848058c2a000424c91df20c61f8c98786130c2e117426087310a821e4c04980390c324be427e85f5008a03a41898029207201e414182a70fb61fe607080dd192d1f6e3ef87db0f9243fc04d87e99946180c65247e3ab0237bc2478df88fbf055c0a48d0a8fb742e43e4881921fe088c04d8c8b039e32322fac4fd261e335c6668cd11976321c6588ccb091e055c301829101ba153c3e745bf808601046c545bd908237c22bcc15702aa36ca27ec02f0056324a235c283211a310a22bc7330c2a186413d827d063a0e62226ce0326aa37e2180cd7d18d236b2126cd130912342204fc05d046d024e04980010e62184c30b8457196e011424c931f0f2603a422e8d57191e13042358d5f013e093416583011aa61504300831325f234546a281af00fa13f42bc4301849a357c01c869f0d521a5c98b8d450eca492c3ac8d410e2a1132126cd5f0d3e184c34b861904b629341518d410e2a35143b287070601027e2358d5f093203a43c98d3b0b7a14ec66e87e3013e56fc4458d450eca4c343ac89ec813f14ec66e86130c2e11742608c8f007216fc3f887db103a028404f80df000e3504126888b1a8916fe66e80450d521a5c30a926f270233e46a295b902c24c5c816954d13b516f62358d5f263e355c6a987630c021d5c5f644fda506228a235c793191e184c30b849908ba130498f8d570e6251346a080df08d613f46a985410c020c4c68a81af26861f7c43785bd0b17162c6ad450d855640e227ec793093251342358c8f1a82037c309861708ba130429d903119ba35143f1815101421f643f7811f26664c32235c6130c320b2c7b995be86031d64602415d89e2) (ReplayFast.packedGroup 6 0x513467a80f5028a130401c888b0ae632bc023803b00964ecc66c8ced0fb205249404003813a000401e849b0fba513404986150006037406c8cad190e057400d888b194232549258c990c66324c1b58b46800705140018093029e02744b2409b813a000401e849b0a6e14ec305944d0c2a412c83195b909f615f405c8d1280070274000803d0a6e14ec30587dd028a18541a7827d00063284471904a80070d3c13e827b0126053c1328001007a126c29b853b0c1651340a284c10072088c9d9809b00f2000c0028a4706f2410412680472b7241ec0848d2c849b1854126815d19610de60008cd30c2a05746fa434f84ca000401e849b0a6e14ec30587dd289a05142608093007232b411193b31a72335c02293531c1a4104689427d8086024c0a7802d000200f429b853b0c161f7407a81450982126c01c848904f608043e48a470fda001404d8c8b2496011c64985732702326213dc001007a1f7407a849b00720a5c148828b04f632649c78c9484f7000401e849b0a6e14ec305944d028a130404993b30e1e0b2c5268c43003632ea132c001007a126c29b853b0c161f74a2681450982024c6788ca51c1609ec0a780dd1be2010c24482652766026c3878cd1000a0b2c00d8a47149a310a132c001007a14dc29d87dd0126329406e8cf1029e02740a28964813b1f74000803d0a6e14ec30584c10126087c12d8ca501ba09ec6f88265013a34c213dc001007a14dc3ee8ca50a76182c0a284c109361854825815d2b72138c6688e071a1a07c493242658126000401e85370fba096c65280dd093614ec305944d1c16087c0a7802d028a1304244826519a24ecc3ec90ff0fde4de4413926f052e363c68683911b690996000803d0a6e126c3ee944d04b6382c652821f012600e4022801b26a6363c4ab8d0c84b71814049422381ba027695092190139087e000803d0a6e14ec049860519e1087624490b8828b000401e85370a76024c98981451096087467881bd19cd0876000803d0a6e024c0db81b51b910516000803d0a6e14ec42b8092807b000498f803c826f4be46b1410181ce0d3a060d2a3013502760d0939a80fb16fc1c8930e80f703ec523403d81261cc43ee854100fa03043f481bb034234c4813809d00fa024c060821d043e086439880010a82185401581bb034237ec7058db51a62123c3ae82970626334401e807b27b601643f288ab272a15d4271904b0b1a16f2060c07d0e62150404980c1005603740dd81a11bf634c40ab8313204e33446da803d013a382c247875d052e229a04ec09300fa06ec3988001093215040d08d310626334403d90271b6a0374309861708ba1304a2685792666368c6c795c11ae60bec16692d10139030603e8731000212642a087dd012632940d28c8d204e040406080712055040664c8ca3195a1da43ae8bec81831d9cab0407d8e62000424c85410c26185c22e87dd0126051403e8579018a0304652860312560404ab090390ecd04060008499012632943018c950082513464b82870ff2055c15284fd08d60bf4643848705f604dc65040c181261f74000849900fa51343fc85790182051430986150056040443841378d3e1aa430a815d064a277a080c6470126055c00084990c26185c22e86970c2a13ec3c6904b0b7e181c4f88a37144628fc51c87510dce1aec39e861f1186220431b92db0c6a099424387ce818b1414acf407d8182051430986170002126422e87dd0126185430c80c500da03d407487bf04fa01f43ed40c58182024c0a281570c26185c000849908ba130439885410fba185430c82230ff204dc13e92ed05061da44968805018a477c83187e3261e24dc18988a2818b024c3ee86130c2e000424c845d028a030409b92ed0ed224b430a901509fa186413e828300e20a0411187f902ae13043988541007204041bd813b00f2031404d88bb06f104de11181450e6200042a087dd0126185403e8cad192e1f6c24780ad02ba16342b8407d9af2024c3ee87f9018205140ab86130c2e000424c845d09821cc42a080390c2a1864015813723be418c3f185bf0f922ae487f82cb01364ecc03c807d04b641ec081825f1149096e309861900be011412d85f4844703040a287dd0c26185494a827b008e012c3298935126224a4ad2844d0a9e193c1118ca084f7030494a81450e62000424c85410fba024c4508223125a4f543b4422381824a54049814502ae184c30b80010932117426087310a821f7430a802b01ba04dc8ef90630fc616fc3e48ab921fe0b2c04d93b3149a01f42fa83131a6234e43018840826f024c06e802b02ae000401c810102b60dec09d8079039a026c87f88150446180c7058d8f091e209a060c1450e62000424c85410c26185c22e87dd012600e439986150c3209ec3ef80c10f7e24bc49680dd026e20143eb829b207201dc0ad8398900b36a448e8da28f7f184c30a80f50a0a36a46d18603254904de0008039093209ec45080c1012605140ab87dd0c2a24bc496802b0f7e057445d813706f321ec1bc47bf81261f740008499028a09ec01c80c1125e24b401588a102ae1f8c2df87bf0f9a1f6409b40c184f6011c00c805d26a2201497c80c0826f09ec1bb8093028a055c30986170002126422e84c10fba00e430a892f125a246c04d906300f2477c09b907a923700ac04d93b3000e)) (q (ReplayFast.packedGroup 6 0xdec09a947d250e08841ba80b9013a33cc67080c119d9027604090c901aa033c94383750e661cc4a3e80010c3a0734022803320f603dc00d86130c2a02741b686571b9e36046e080c1a1de18cc63240b9814a49aa04ec04f00a2184c08d87eb0fe2200440e935d04a2346c6c8800721de05fa04dc0030102035401d80cf062e43241348de1250e3484706403b80120114019808120f603dc00182690c32184c17080d50d3e138c278803b0136344c05087a51a42378204dc6190006184c170826901020114019907b01ee002427184f10076035404e81d50135027600d80010d3e1aa439986151a36346467b8d2d26d208e4050863311061e941f18d27170620a41ba84132555026e30c80030c260b841348081008a00cc83d80f70012138c278803b0e661cc4a3e801b00a20354000844b0d3e1aa430a809d01421e941f1809b06ea032c17a80b92b6e1874a6693691ad218cc4418b831052103c13740b98c262a5c2e78aa08143082c18b80ca813b0004309861519f65694929861d0d56319204dc0c90c32000c30982e104d20204022803320f603dc00484e309e200ec399873128fa085c34f86a90f4a08441f183750266026c3cc8dd681370114019808120f603dc001801b0c32184c170804d01361e646c2409b8002110430a863326d22e0c43e80931ad2104c2078ae68127000401886130c2a08e430e87bb02f6319201dc7330e6251f4001801b009a035400080310d52184c30a8d911aea34d46878df51c1a08e401d84410c3a18cc9b48aa518ca21f410587bb07c605ec5cd403b839a074c06583171bb9002600481cf03b634d2004c00301020114019907b0c32184c17080f724a600ec00d804f00a603540008009019e138c27880931b22362c2208553005700ac09440938e621ccc091811301ee000c02780d501262924093854b06fe4eb41538db70aa636c2049c00300a61fec350887f1026024c0d2809b1bea17e4112409b82460004220846526d2154c2a58e0d093e5132049c0011a6a4e1469640098c32000c30982e101020114019907b01ee1cc439981230226494c01d801b00a20bd418b80930ffa00244148d1b1a32026c9d8409381ee000c00d8045009e035452481270a920884049838106fe375c6d6847f054e05948728dd8812703dc6c28d8b06fa11fc6be8d8d054e4eb2004c1a500060c5c17a8081014a0114019907b01ee006c30c861305c2014c02880010ffa1fdc3508829100620844098093013636146c083c1044a06040be85a90012113a04dc6190c260b84019805101aa0e041bf8d691b5a08e4153905b02ca09ac03b8de1092618cc6eb409390da20a404d80931ad24ec46c2409b9b024ec46b340938782107a01dc0030036013c02880d51ae6363c6988239039e00ec06782f5062e376c1c0803da8c6049a01dc123009e014c00084e309e220f46f88129088200ae3fd887f08c9000e0708c6f0ff2020400192531b45000e07087f918de011401e8003007600cc040907b01ee00ac6d2403d836e069467192ff1a3d00ee0ed8da4805717e411288130d4229242a4855304423672001c0450066020483d83bb1a021fcc68f8da5033e075400192a10fda205411240038bfe3692000c02b000200f429b8093000617fc703402d852a0a5c14881371b2d00ae12d8003812600ac0a7802d0006000401e85370a76182c26087930ff24c4c04d809d0142205440b803b192e1f2c65040a18126000401e853b0a6e1e4c98980030ff200ac0a7822a813b026c000803d0a6e14ec30586152096418c27d857d0171026e0498001007a14ec29b87932626000c3fc802b029e027404d938b0126000401e853b0a6e4c4c00187f90056053c30584c10fda00ec08f8c9906d64ccc649409b8126000401e853b0a6e1e4c98980030ff200ac0a7860b0982026a04ec093000200f429d85370f264c4c00187f90056053c30584c12062026e656938b007743fc3f680c08057000401e85370a76182c30986150056412c831857d007613ec33a403b800200f430a802b20c615f404985370a7633c467985f917da412c3058cf509f615ba015c001007a14ec67680930006000401e853b19c6038429b860b0982184c30c8793262632240158cf5206233940aa821f0456205487f80a105960b347b98cde8057000401e853b0f26322401580930a6e4c4c021800319c6038430584c1093600e434f86a90c2a0a54244809b19ca05b4437803b19c203a43198325195e4ecc17d87d90faa2c243e687e1043647ea04dc4890006000401e853b19c60a543c98c890056024c29b931300860384678815505fa17e4679403b8006000401e853b19c61e4c64480930a6e4c4c24d80390d521a5c30a816d205a3384319803b195e011487293170546337c16689da8077000401e853b093605b401c902d19c218cc64480930a6e4c4c0018ce30c16130434f86a90c2a02b49d982fb064a1f644a6882500ee4aac151823919bd000e000803d0a76126c01c80f5289a000c67a809b19da00ec14b828b19ca4e3c670409b8fba000401e853b0006322429b860b028a130404986152096057404d84e3195e075c932403b8126000c000803d0a7600ec67281550fba322406e802b0936513467a809d028a010c24482fc8077024c3ee8001007a14ec0018c8901ba00ac24d85370c16) (q (ReplayFast.packedGroup 6 0xcc30c86170c99002600480df0172477c110800b1b3a340406f8d9f0a9e000422080d71982000c6a080d50d3e1cc439980790626058c68f822f01fa0734101802b01423692005c0b923be088400180d50002112c309861504d202f40058377252a4a3467c8d531abe55346a8854f18aa4be4982400b817a002406b800301aa002c00d928d196d002e05e82690172477c1108003009e014c02880d5000202fc9468d531a7e55346a884410a9e11a49d1888300164d7a05fc0bd04d202e48ef82210012035c00180d50e66185467c8cb12b4a40fc1cf854b16cd02f605c800901ae000c05e95af04d21da48ef82211b86152c5b440bdab5e4a54134876923be088446080bf0182370c06e80bd06fe362c2a78bd281bb1854ad28bfe818356bc94a8cc30602080c83f40bf82c601e205ecdb306fe363205cc0d52246127c00480df01ae000c06a80010896184c30a8cb71a82011404e8269003634fcaa680b90ae600dc97d89ba8173357c67c86151a8a56bc3b2837f0eb22dd2004c0b9039a0024650804b1916000c64780d500021cc430a86190c2e08842a48563017a1254644847b11e6138c3fe87fb103e1f9c06e8c8701b6325c1348cad018256840fe87d700ce00dc6468c95192601fc9f280bf05960bd41a340c199521a7c06040dd9952000c647869f040603066b08c9c817b000c647816301aa08da05cc0091942000c64780d50e6202e4a44856281731ccc3958615214a411a004cc8b00021cc422f84410012322407c8ca90aa615a405c80bd0182321c0f884e5005503062a980010882000c647804f00a60354388915b09c600ac23281f3110a32743ff831d025632541bf9017193102f605c8553000211043988733191a51f40f3802b151e173454640b98aa60004220845f0006323c34f87310e66073401580bd190e080c0fd80a18f4a51f4079837480f3000422587310a85002664580b901aa002464380db192e32a41348cad190e00d422f80010d3e1a9c39886130c2a13942b484f918462674612861d0c92192c42c8c2718520e8431740098006323c0b180010882117c64580d50d3e1cc43998313191a03f4004802b195215a4a3e80f3045e0dd410187a480130c4c64681e71951000e029800101ba03640018009190e09a400d8cad192a027465084410c6601e464580a1191a03f40e780c108d24a7c52440c1813a328405cc55319510286000809d194211041898c891952076c2a9887711e501e606e8009000609a465680d9190e006c64a809d194218cc050804526a601e2050c0010c26185401b80b9137501e600480dd00060364643801b192a09a4656809d194218cc02280010e621aa439986130c2a323403c803502b6028464d83e117060f0464e820b26ca158465490e503aa0a8455280b98c3a324a050c00901ba000c06c8c87003632541348cad013a328431980010c261854acb8c930c3a2fca03cc0dd0012323400180d9190e006c64a8269195a02746508633008a0354000869f0d521ccc30986150172565c649861d00f226ec050907b193a0f8c0e98b83154a04cc3d2812d16e101e600480dd00060364643801b192a324c11c800104d232b464480fb033e02746508633088201340298031003a01e40608c9d03a6003c3de8885100e4da4234817f0bbe32a2060c00104d232b4649861d1912184c1059271195232640ea836b14b102e66468c89033e006c64a8269195a1aa43998c9b07c2030400e80b9193a082c9388ca924964d340ea89c4817318541e081d31706271c31980c701723282060c01b192a09a465680450c2a028464e83c103a6247c5c189c720f618cc09a82211941002630c80030c260b8406c80010c2a09a40048cd7197618740608ccb023e046c666814500924a543eb8377198e05743f9839119661da4661813703a61d746208aa708c604e462b415d998e3334665821700021cc43098cb10aca153c22981d9195e2a4497f820c828b0364004811b199a03046658001000609a466b86190c260b8465d861d0c2a32f431981450ec6320a0a2c2690eae335a09bcccd19ae184c30a876919861d74641411b81b200240608ccb0002000c1348cd70c32184c1708cbb0c3a00cc06a8615093e04dc658811b197a18cc4de85732b5e330c1bf8b70826f127c08f800101b200240608ccb0882000c1348cd70c32184c1708cbb0c3a00cc02980d50c2a011c0b0857300ee330c14d8cbd0c6630fc09b887908a2130428590af1106334c1ba85eb08d104de11c805300a220a440f887504da4d741d3865a823f0024060869f0d4e13e208dc049252a15ccad7402b809e014c01540c18002000c13480d90012335c30c861305c232ec30e80d5009608842498cd3023617fc060411b8002124c22587312b7216342a140c180661cc43098cb10ac615ccad78cc3252a32f41bf8b6c813b13c405c400980124e94000844b008a4bfc04dc7310a89024e000844b299a18ccadb403b8e9a0d641e54009808a00cc040907b0006006c13486190c260b8402680d50e66002401d90c9019e0bd418b8311013602e4049809d250e35d46908d68812703dc00086a70e62185467b8cfb19fa3424ad29253047211049558b830b46024c41140b98c2a185c9df409d8002026c30e808101aa00ec067800321920114019907b00361cc439986130c2a) (ReplayFast.packedGroup 6 0xcc4c44039807242c44cb40358f6e4782019d0af04b500460318069002243043c786d50a21004e0d9819f1c65004612d950b00ce01a4065806504ca19ec13e878b12c200440be90b107fa00ccaa580128023032c12d815300225264009c15d1311004613e878b0b4e096c0a9806507ca004c008819d07fa0c1c01987a5127600d44a940338172018c019803700ce1a943798224852b1e3436b83fc84fb096c3c6827b8d2a1e720a9c0cb04b6542c05c801500ce01a413c8153289242bc33f415380ca019c06583e504b6542c034867b02a61b243798715065a02e44a2898312c22564135c2b30609054e0a9878b0172018c033834d00ca096c019803707fa0bb4352879c82a7032c1f2950b263a054a0aec98d0f7225e20a9c98d12fe555411a406580ce019406583bd04b602e400a8153240e0d6c21286f925a5054e1fd80cb2a1609944c6897f1306248c4a9895912821cec3258353074e549a065c3e504b6542c03380cb2422054c37c9207223a05743238235817225144bf895312821acc4c441538196096ca85806700d2054c212911d215e19e20a9c7a104b504de1ad839e8197096c05c8063006600dc033826b019610c4a4c8152819709ac1f2827b07fa0c1c36b878d0b4e24ec09b80110026064c4a98961006b01940318235002202e4065877712e225e4491821906aa102401a803700ce05e479683c51d8e3a5c1b588691e62420c47383891dfa144c0f8859084f7019c05c806304b600cc01b87a302a71e941a686950d4a054a137c74123cd09ae0338065076a1d9c88e801500260d94a85877700d2099433c86c90f1a14bc1fe83070e6d09968c9825b8072265a129c26720d9086e36486f30e2900e68738991007244dc4b34039aa16086c4bf825312821afc05c8945055e18344c486c90dda1dc401a803912f21ebc4c6878d0b4e04dc9ad897112d612a483488ea84a7542c10d897f226e259c35e860d131202e44a286ed0ee2430490883e512c2248c1598693026e25c2128c4130566413a126c36d06d6398211cc59b033508be01b80390c5508ae05c8063006600dc03386d9057608961a682ec84471bc431f421f882647d2106c35302b50576332911c828b103c1f78d048173051401c815d006a4d6c10f8137017244dc4bc87b10419087e6f9814484371ec44bc420d931234444a0896b12ce25c449182018a2a54420c0c03f040105fe332876282fb1b54019803909621714270417b8bc2473a0b5c2c1242a0d6c851827727f23f4a0aec98d028a1ebc4bc41378a3e00d401c8136817f02fc270415b8c1a44220a2d151132d04de2e18544825b08640ba953e8257432c34891e8823f1b042d7411b83d6078c78b40fb9d5a079c74440f99eb20db47b840f38e6a150a06ecf35243a3c4206ad2f70b21030676f94731e7102fe256850e817b387476d81a11d9902e64b585e112e102c60648703085a0c9c19086ad04ee3e52052c6d1290501fe02480450d5a1a8c1954057892253ea029c18506c63f7a026cb0100571054574401b8eee1df4200400b8a661cda004c003001633e4004800108961cc401593a509b248ac18385c9009a006a015c00b000633e406a816a8017002401593ed09b203540b5800a8057002c06a912300560146000844b04a5013e39886a70b3900ae183800b00121cc49d284d90b9200ac026d24d26e500ae398800b0002112c00dc47d0a85003e01580008017000c02b8d1501fa006c00480d50e621ccc0058019003a044c80c807f009a128428680030012006c02b8d1501fa002c39887330226035400e90190efe003c6a080db196e01fc69d8019009a029469f8239000202746a88441014e1304027805300a223049538873089d0136001800108964bec02640a589420a7c81c845680ff00749298d5705ce14f2026c00300121cc4353801d24a6168c6ab8d150c2601342dc85b318b901366ab86130b1628c2007c01d24a6355c68a800108961aa439986130c320b8413480a525f6351c1f081b113f1002e0018d15001200cc06a80010896184c30c800b196e0f6c06d807f1a820b841348d3b25f60134007804b0442124c8ef820f0ae656bc4608a5e809b186430982e10002112c13492fb1a2a002c1ed80330d3e185430b8049252a572c3eb8029242a083453289cf07e205dc6a38a9705ca136c9f6400f8002000c6a884411abe013402880311a7e553411c800f0f7622144119369016209aa02bc0090006000422586130c2a186405c8057001601240258cb701b63504170826925f655344de40b9800200249d281030055026e00093a50057112c04d401b8012035400d93b7060e00042258731274a00ac08185448057000c30a805700160184024804b137e32dcaa680db289a350200dc0090006000422586130d2e186400d800b196e036c6a082e104d24bec015830701434fb426c878c805734541ed8613041e2aa200dc7310d4e002400e87330226494c2d180031aae035480c830700323454000844b0c2614fc9d6802b00360b9c97c90491a8e0e6c46081b113e5006e06a8009014e130480c80fd0006013c02980510002112c69d801b05ca350406d8cb7013a3544220844f10e64bec818829f118234fc11c92a68057184c2c58c668037127c06a90190066000c3548da11a8e09a42b983430362357caea89ea8017)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf94595824b1fce282a119c7b10f5609d40b588690e4208cc917879107be0bf45c243df87ca19fc1e242338e9a1ec43d5827516b61ec43d582750e962f4491785cf122e1ebc3d887ab04ea301433c8bfd24fe08cc0b5878d0daa015c28e884c84eb1554378851328ce440c33282230cf60f7c0b585cf15fe37dc13a82250cce410c2374667aa364e4c5db8bf900ae199a237c5550de2144ca3391030cca088c1ef816b122e2d7c3a694f3178a13ec112847308de2edc019845d0b522fe47e18f9b0c3a3f1233dc51307be173c48b86790dda1e6c3a586ab1801199e2d48f9e8aab0f7c34945138d420f7e0b594ac85c305dc289416b8aaa05ac1ef878b05c2199c37886608ccf0b842aa83df07ca05ac2d385cf122e19e42e38bb1141219ec9088ac71652245c33c8985106221a4333879b0d161b6c2cf90b517e519ee48b8679170619ec28946678e421d2c5e7857d1f1644ac897864707422ca45f983cb234a2b1c9088b828cc319946dc94670eca1d8c24f816d00710b862aa87b110d2282c1708ac924222e148d28b2a85c315542e789170f62282c2e38bb30cf22ff41ef83e502d620c436282e1012e1e6c595868b05ae091c1258bf50cc641ca1efc5550b9e245c86087b10b4e21a43c7869d0d621b5c36a8bb31592282c04b82e10f361bb457d8661170a0f7caae88872a390f7e0b8817507be109c53d466182ee4662170c5cf122e19e43d88bfd0c2a21a43a68b5b05c22e149608b2a8a27245c43483c50e4e199a0b5c16b0aaa173c48b85130cc21a0430a87af17a62e1c57e90ad0dda227c5ae46818f5e19e45ff45138b9e245c3d7867917fe15540b58661122e1ebc3d88c050d921ddc30a8bd3131e2e1c28e90ad05821cdc5ae836306c21d3428994f3178519863d787b1180a1b243bb91890b9e245c3d7867910d22f4c5ff8a0d0a3a18540bb91a882d715542e789170f5e1ec460286c90b4e19e441888690f2a1d2c28a947f0f361a2c34086890dda23ac4588bff24ae2bf43c78a0d07ca05ac3598b8682d71b243c783e50ee205ac9088b2d16ba2b2c1a9866102b62ac2359c1770ccd15562aa86a18f2a49622aac6a10aaa1eac91786ab8cca3e2c5ea45558d42169c2e789170e9614543cd868911d622c444e922f0446199422f87630ad61552350c7ab0d27173c48b867918010aa63328db91bee0aa488e467f87ca05dca7f89e08cf72e0c0bb8a088cf31b94ab3466781aa0f1c39095708cb7555c2ba42a985520a6c4d5465780420842250c4a10a21194e8ab817727dd193e0b894f68c9b1a142c746438106064a31fc42b0f4518e637284630bd63fc231bc73f02f5114620c84508c6b17bc806462f8e4e0f22315c82f05a118a63a784630dce177c2558515112e139a30fc34b01323182008c01110dd182e008862e86f700441bd4603802243aa2fcc011253917d600895768b8b0044a1345bf80224eaa2dec0112af114b6008852c8b5f004497145a3802254d22cfc01121ad12be00884ae8b1700448ee4475802211d22bcc011285115d600894588ae70044a5f4571802247e22b7c0110b3d15a600890f48acb00449e245538022402a29ec01122f9149e00889b28a4700448ce44b3802212ca289c011244d143600885268a17004489c444980221122281c0111f8d13f60088fd489b7004484944bf8022148a24dc01120f5123e0088fce88ff00448164029802200a203bc01100ed11ae3be877b032d11a637683da88a3099c2284465812212fa22bc73d2185114e008872f06c60d8415d91dc88a341b4837947e889f1cc4396940e824f052c093444d87ee3c7a112c22525790516361814480d30d54034444187d655aa210c41119fd107e39a9060805f00bc3fa43db8e9622d21e5c7412a4d0f0636694c8877b1df48d1402b883a00aa1ddc6c3107502662d68098823b1e5408e439b8dda21aa1cbc40b29bd0e463d7881082d710840b54389850a4ec21c0c06f2b090de6215941886db0d7ca40434f82ca059c3b5434d8ede470a113c773044d0c863a088c886231dcca344305860a2a042ed8bc6860b17742ec8a7082a7054c1fc83f7155d0c061cf8397021a4b9217ec74917fa18543a68b5b05c31d2c8568bd085a705ccaa2427da07a002a132c73d0c3d096e0e88e92846b14742be8540845f07740ec8e948457455c8a3890e844b004437b90150cca0d5c86b9036833b1b2c11191030c2a0bdc6dc8503061a40d438640cd8cce369a045d13301a20334287850901161bdc9e3417d89c60474a5085cd153d057600893988253073c0944153a36a278a065c51d12a102e60648703084e460a052d27f0c8501ee1f382b106aa092c3a086bf120e241447f88ef105e21248018fe305a6551c16b95ad06e60f242468293034e054403d40678aa218e2012c27727f21112010c021004a066a032c2072871018e49090ba806f004401b4039802203d401bd00b0ae61d92019c6c70cd618a200ac6950d4a0bc2008c011132200e44b380cb128202e44a2895307ea032c0528647045e02e4031806700660d3412d8011002a00dc032832f12fe192412589831f2e1be4a2487a507fe109413c40a58072254c01980111322259c065894107ea029411a40cb8172018c0338033069a00441158401288901a639f83eb29c900e60318069006600e4260850a80cb) (ReplayFast.packedGroup 6 0x6d472e489f913e228473781a11e95237e0d881c51c61227e0d181bd113d22ee0cb80bc802722ec00981a11c3104fe0b0813e90eb21d474148d79d4a3c0a270c6970d4e1382464ca09140627fc3148a0086970f4420142f386960bcc517461f93ae0cbc4ee40998132187c2dd85b3182514b615c852c891f0ae424748c183523ce2002c37f0009018e492806290431fac783480382c220823ffc8f91da2068471040bd900602f43ff918b1d8d22ee0098ec8916b38d40d98eca914f298c10c8b7e914b01d494d48a39ba6323c6488c89033e3232450c1bb034a38da44fc1b91c79225e72781ad1e71222e71681b31d85221678a8f8703ca3ce2441c16d2616161a440c3e907ee2e22178c6970d520bc243fc11107a2535243ec69b237921ee34a94c290f321f443c887b1c2e071476f487d90fa06e40da81bd1c4121f6a1f81b70376387243dc1c3286e393a43cce45286e3b6a43bc16722c521d60d981b71c2521ce20a88de90e31a6ca32485995e20cbc55e4367a22e2f1207cc0f91daa3b641b38eda86d34e7c93683688ca321643288bf690df29541978a5090db4becadf8ac48c4b00041748c971b3236a41678d6281bb189406e486b8c2e350a431c49f2521216632a8a4490af08ec977904884f7077c74340dd81ba09ec74b81ef1df9214e0e781d903b63d42426cf1d03aa3c02425c28d05263d621b4c6190e6d0a6e024829b00ed03e607c836906d63d6a418c5151af5189613d862503ba076474347b394c6103c540449d90621ecca9e4443893a110c02b866308f520a63828828817f02fc288484394ee1edc53f48418e0a20f618a930890771bf4a33483197de1ee46054829a27e1edc41144918096124403b413f803a04fa388c2cd0e21209e0ef81d71d890876021821c90472b0c1978af69043042409f431d863a10d240fc0ef0a21081e103909c903b4c6498a849f0a851e4e05b8b008ebb17542e58a348abb1e4c3ae4495892a15740b08586902f1df43bb87ab0f621ebc5d082f7173d20562e88c34902717342ec8be4902339340d68f36900f3d941448f76900b0a6c13c441f86c6107a401c0bd037223da400cea71e66078c78747ff835206b470b40bd9afe02f2312cf051e6a075c74e427b84f607a40e981e51d1109ee06e81d1039e3a42002c2fb0009046e07d811b039e075474a423f93ea27240bc8a0281f708fc08d80fa847f3a5c77e81f11e7503c652b8b270432278a075d3cf01d603c413d87670ec60aac0b483b50c4a08fc82487ff11ce1e823ffc39f086208c2312c7670ec61ffc3c5862510011ffe3c691850dae4b2a075c0eb0ece05a43b187ff202d03c6401876701e2405c94390af2515200e3b381690ec6200c3ce86950d4a1e3c1769303240a0ff2401d289046120067fb823102d21ffea4d93028ff728048ab8a028ff3173c513427b84f61e3a2d4c9fd0b52280a275c2670bda118c27547f7940a1edc50742a985524b3a3fac51522e6548a3f9c2b70da7184c36986ae89d702d437790c52772214c34884ea8aef05342a78576847b08f412c47f18dfa507a08dc1d102350b2674c8f2f03ae3bfa011c023003a0b223f7c1770792436447647ed9d9e3cd40d98e3886cb007c1b247eb824644340e781d71d3d1fa60bb8a668fcf43c453647e5834a067c77d47cb8f2a1f743e547e386aa0d6458b47cb8f962b5a3f0ca290bc228ba3efc2b30ca51f763ee85cf0baa2b423eecad90b962b523edc1a703423b723ecc40f05c1066e088819a8eb31d644fb817517291d660b98179145d1bee37d87591546314c2f18c628faf0ac43294365803a0d9214fc049053e01da3eac53925910b860bb83e928120b823e9c1110e6e066e8c7819a8f9f24343cd47cd837e06e477047cb8bc22b4a3dfc69b0d2a26c23ded35b00ae032a3c9c7930b9e175459c4793967e178459d475d96962d0c2e58b3c8eb31d64a538a948eb317a4a5d467b8bc2179450f446788ce391c7bd81bf1db9119e33d81b508cd1cbe20c89dc8e4339c477a81b31f050b3e16787118c3a2b12387ca4f156e05d44ea46fb8df617742eb85d118911bee37d8a9f0b962a4a37dc5d50b9e2a32368c6d117322dbc2058b0c8da31b445758419169d1b46209840f15c91b0e209840b08222982360c5db0bae30b235ec6b715162a8c2e98a928d6f25742ee85d90baa2a0a350d0e30d41001e0bb8006823b04742e785dd15091ace9ba937703351aae78481d71d411a864218c3318c51a4e48986788d032d441a98b1c8c5f0c6c89986ae8b233fa48408177057e1644348862e8cff166c0ca467b9cd63bc2121c2430d5d199e21287a08cbb0acc20983c68a7f1cdc29f844b000115562318513a58a22ca239c6e91b0511be081819488cf3b740dc8e1e84db06fc721400d8c66197446b88630fa6119c006826c87c3191c131890284ef17542e78c46826709dc09943df8afa2fb216dc0ef05b60bf69b693ae85870f84956873306c6162a15fc5ad27e50a1e30784630d6d09d689b8aee816f5524571840f15d100f63098736800f05ac2e7908e800b0a1c93d87e5016e0014003803c82671bec3228473019210b419582c3057e15d401481332419093e209921e846712a42d8858e82d71eac13a922f122e173c119879b0d161ec43d5827502d620c43c687910dae1b541278ac91766)) (q (ReplayFast.packedGroup 6 0x1a847028bcb17b22fc45f78bad177e44d428a874b0f0622c483e88f108120d448d047858d9a0aec3be8453058646840b884090d9a2f2c5ec8bf108d20f6c57b86e5067a36e45f442778c9a1e2432682770abb3f243038f9084ef09dc3ae83f70ab91ca63268227225213ec3508fc91f2238147e08607177e2f2c5ec8bf117de548c25586eb0e9614543c28783116622c483e88d911e2102415691be8c9b27dc394878704ee180630086051f1d089e3268227171117ce841816a844f089c32685f313f21e2213bc2770fba316a4fcca0f07d22cba2f9c2270c9a17ca3eec5cb0fb91ca630086051efd17ce2f98be28c9b089c32687ab1715193632687290f133efc3038f808e530fc43d58a108c9b16ac3d58be4844f27cc4fb8dc722522f2c5ec8b7f17e22fbc59388510e9614541aa873f0e52089c841864d0f1127de4ea8a0493e72fbca638b7e86d73be47db836b1f3927c675681ef1e2d27b6074950e93d71b3484a49e98e2a140414f49e7a95a0e42404cb5910122dfa4f0cd590342329a445c88b1e29277e4e885390ff1276e5c2817717bd27565ec85b317dd133e16e90b7099e1aba43acc0516b60e9c595433790ea3aaa114c61b16fa2d5c0cc8be081c30cdc070822893a70d4c20c90d293a327447708e51034e3cea4e8c9d11da6068471149d18366067c71f43918722301209bc35b026e0e62045c0e90115273e0b690bc826f05b41db9329261611fc09b4885939e22120ecc9d103b2075c75c49d19e4e077474949cf939e07640e78f4e939f3c1c0e98f26939b1bd427c49cb800212342428df8938f2d541d38b20938b0e9c1cb49c1806a301a1dcc6a70a4e0ee24dfc97d136126f63d58a8093773af40e88f5281bb037449e4341867e0d0403b49b3880626c61a1834500ed196e32d8398934326842e885db1861268654c85cd1511265e25393fe932308541e8820e81871bdc06191ec931f1b3c961498d9fd6093a4c4c01f23b12586343918680f7241c03d955e8dfb1bf4a284319a69e2fc201bc045006d0c3e18783190d5d1e4ea1a89611e56075c75e46ab83d63aa2105c047026a082c28545738f7229f2245c0b709161e4a13dc0e90fd5046e25e857281f7046c07d86ab03b609ea4bcc97914ed26164c18d5d1a2e07ac65c498392fe34dc0ef8cb492ff07440ea8cd492f31ec4540412981fa04a24b3c9671aba345c0f68d4c92cb05f44b247e3821248921efc57d093a1c1489b83df0a0d05f60be8a410bd228ba0bec5d10bba28d208ec17d2942047454544538e66114a180c73506011b06758943a823705c408d441f86b6107a2bbc5dd0d81121e24385768d031f8c3404239812208e2330c6c90cc1089602482248253052409449718ec24df24b5c6cf236100e624f803882571744095496792ce07540f08d2892cf377c0e98d3692cb272c4e885cf139925860ed81df1d2525760ea81df1d3d21ce4398b60902b528408e8814809b47fc733402b809a00ac2088b8a87bf42c41ef4959842a504c084802892af2fc45df85e517b10f7e2be940529a60f7a4a9c77d23c5070671381c11d7d25463be83d30bf21cda4a7ce11038239fa409c813129d25364a68951144a173c51049518b9a176451a494fa9fa2f1a4a6ca41144617945174949940616ac50747dd84ee31aa3e5c7cb0fba2b72425c84b1eae0a3c7b4467b929219ec51085eb144d25265168a350bbe289249fd251268e4e2499b84ad24bd247e60d8c130bc23042114d3d1045123ce4a287f912824a1212bc25725511fe649f87f9034a06ec71f47f99e7606bc728433986760ce403b47e18426083c1c984368ebb1f84520875d14591f863f0875d0ff123064a488c111e63b7c0d18ed091e723cc0d88ec69183252448f81b5118125264a48edb11e63bca4a4c91f1f02067c7a547e592921f9479d81ab1dc11f963f281b71da525267a98efb033e3e424a2d2fd1ab525066ae8e09034a34da49fce791ea606847c848f991f2068c0de8d3291f3372c0d28d248183030447c893f1c620704763493f835e06ac70b493b897231fa49cca110f62281247bc93911ee07540ed8f0692733ce478a81e71f2124de7188e2703ce394248dc0e922fd066e858819a8a774a1ca4f419b8336188c29d87050b064a4229dc19b0a72066c3ce89050a76246a495c5c91193147c2d2486389b2141a0cdd0b103361c1443148b58c5e023214ac295080110c645a81a1033e386a0cdc79d126e1de449591550d3e1e8446483d70ef2066c2188196919324e449b91552162464c2b593cf017a232249cc7a10ef21e7449b892b079a44dc200492b8d3e49d44954937a1622412499c3ed07e22b32497d333125b4d344f1492b8e6e14bc48d4929955a2b3455a8069155d248e1b0802889d7105c275492184562dda48fc1c311e606ac799401380263f9247cc8f9018206940dd8e14923b1b64177491b8d2a53d2489cb890f6e2dfa44bc31721110bce44f88971f01026604c82f29043018402e85868fff0b9488847eb893e1442164c2c90fd607440e78e8a8fd73a8c0f18f0a806f039c01b40c18ffe030212dc8210fd6096c88649058e0a141a47bcf53039e3caa479c1b7037a069476648e78242458c00e901909c1238e78a81ef1d55228647188a11c3206e477248e39ed639040df8ed6800b052c00248a18366) (ReplayFast.packedGroup 6 0x14dc95c85208a6f06340b880a322aa160c2c289b50b4e14dc4af897d17de2dfc5f3834114321cf457b89b9229514864be8bef0a0a2dfc4d983f1143914663988a38834f3b6472181a71e6114165e58bf10bd62efa23fca430e4105667f5865c814728140ac877701464f3c28c82db02b244dc0518385279e15ac29c89d12712083c0918bcb17e22f645d6874b0a2a28fc11942db8a0a1f920acca05107a0bdc9e780a302b2146416d84fb0d9636e423f87150d3e148443b87e48a4314e426c89d088ff15ac323847e8a334f3c051815910a114164a2887685b7172404c87e51c0e250443b41598b0a1deca7b88c922aa147c35389ed0163084c10792b72561028e50285830b0a4f3c2b580b101464304a569195226e1b2429785371b72257c0ac82db0c8e19cc23f85010bea135635983d1282511fe5e58bf117b22fa431c8bbe85b71b2486087150d3e1bd44f683fd23fe200c4c841598d9252b43bb9211060e4e9494781590ce6514412e89ac82b353aca7389eb05da0564a8740a381624f3c05183f505b611fc26a87cb09f61a844ea8fc089ab0fd429c95c70d424e94390447f85b6028c1fa80b1279e4554a03847f25ce21e223fca490a3e45540c682f702e216142d385390a6e1c844af847f14aa1cdc2808351129511fe29b895f0a721c842d38a4922aa06340b885830b0a1d9447e83511296539c37a85010e2a11fc3df85190a061b4421b846685b7028c20342b997962f6442880e1975a080456140a381621c149e781cd05961b3405182b905b603843b094e709aa0bba070c9f710a203847c881551f75135604186cd1b7253aca73835711b2141426a84fb279a148497385448a430d5c2c1858526de1d9483393110b7d0b6e3668585148a2954a7393a505dd0ae605180b10d9a0bdc52482b922a61a8c16d42b9814602c4366853712be4e9443d82e905de538c15c867304b9028e97380b1148e267c17b85830b0a4f3c00787cd09f61a8488a82dd05ce49cc05192790dee295427d918d010613542a287650a4243e423f824512b11f3617b87cd0cd60f945e58bf117b205ee5f78bad17ce2c9c3a0817a8f9b53aca7388d913d61f32523c99f0b0a14bc5228a4714ab25f42fa4a47a9c61a7c4a98400933f063420047cb8132501c7e087cb1cdd252e4cf8c2b129623fc80194cf07911f36350911481634f3c41e9195226e02c43c892010f1e169c29c94070d62214439087cd17962f645d68515203502c641e9137232a4f3c058940707fa4b9c52a852f148d29561e894130bf247fc401827b132102c61f2883d232a484436b878d0b4e02c45e58bf117b22dfc18c91d4816320f48ca913707ca484401086d70f1a169c28380b1149f26e4525cbcb17e22f648ea8b7e94930dd41d88526948f214488a413fa66e4bac09f820e81c33ecc7dd80e11f21291628285c89297286422b9187168916fe03b85bf139a252a521c7cd1ca206d47114a4181da021a4cfcb93133e2e6251fd1712165196ea09865a946f504c28f8a390ef628dc1084087a2aa49a40538087119128e6399852728f928de95888c9023623f248fc35923b51f2e48f80970f9528d675d8fb71f623ca47d4800581b60012511c69f044213e24dccb7f17e2104c57b49b5a32a20f231cc5150c711d0e3a18ffa933f17ac5c6495b83362faa4a5c9b51346256c4dc899f08a2252a0f3cf3303ce3c3a0f2c1e514463e22519ca271e6a07cc77e49c19d4e07ac799428b893a2702006c28b001928c68ff835b0a460f8a517d5210a8119463288bf52aaa301229fc7330e6214fa248cbb717c6455c5ea425780ae095c248425985460962126ce1d049a394a512c6071449279e92c940513cd079651181e4872350141c84a2d861e10ea514cfad1d6a0bec7d249119452074c4884a299ea207747504a239446214c78481e11e09128607a87130941289e0f381ed1e2128962fd8f3a8727042c1c981429447074c0e78f28944307440e78e8e891f1dec25b848f13d519363268bd70ba62f1a093c37d024d287e4138e8483af3aec79481d71f1128767e08f83037639c2471c6b718a62a8c2f68c3c83b30764471949494331aec60b403b82ee00ea50bce45035e3cca0acc06d04b905360a681591e19284e0aa81491e35079679d81e51e2d08f611d823d27f127e61f48b8e9267097417449018a3e150246cc0ef24d11f760a58f1285b70b6c93e47898e961d345b247878f622f422d4c5a90b6e16b45d54785a46248cc55745bb8f622caa27ec3e916410d861668f5a840f2f443d88bd6831f1e4410385bb09fa063c0c8852b06c200a22e2cbef140a0fdc593436186c2171212ac255006514b63bd84b70a5a27aa2ddc277040e2f2c5f885bb13e63f042f592b9177d16ee13b8bef040e28142dd855da2aa2eb213bc2770ab9054e0a98a0f159a0fcc59743f98f0a24cc55a83f917111e164fa89d707de283a394c07324b515762ae85fb0bfe3e32326c5d90baa2eea300c2b900510b6e16d887c85870e2c3b442778bee1802113c77b1201081e41e864d044e1ca413b87851f7e49641038fc1123e3f043e593ed28be1d72103cfc10d9a0aec3be86fb0d42502c83384530586468410393571e424af42a68fa322062d946268267160d1e1613b878507eb2fbc56183f5164d1e1613b87290c9a089c89492590f0a))) (q (q (ReplayFast.packedGroup 6 0x9ce0128169085610bc3cf92d906f21ad44fb8af7164e2f645e58be9177e05848c3860f08c6241c9e1831084ab184428b88f0833b0624218416982d2009494390b117de05844f98b7f17b227dc5938af706aa05dc38c94b883130ca4628416182c22f2a0b4c025014605a424e8bea830b1b8c36e8b0882d3455494384010ece526c3ce876326061a8c035816502d2485c4649269114253a443d8828804b0094502417b8ea60d32012cbf102f644dc01284950571038636490ab23fe444c224912f04c209ca012c0e1004a05ec364920e82f71254070802524b221440c2817b07ea101c84d818882f7061424a925901c2028c0b8817b07ea2f2c5ec89f711da420c95f890909a905ee1fa912f02f5061624a885124b2038401282bb030a1714a068189831206745f78771179625f45ec8b2716b22fa425785150e7e0d4c57b944b08321a4a0c4cbef17962f645938637175906164289259031206140b885c5097a2f2c4be8bd913ee23b4841890909aa09544af8455005112f62e28bef17b22c9c5d684bb8e7e047a24ac025031a0e14012818d1fb200940c694f70a0a03843b880a324b2133c203946d21364ab4a518789097612f424a44cf857601fca3794a30f122fbc25ecaf7164e2eb45ac955b08321f3c47f44bb8cd600cc12c876a88633144630942b187501fe0c6877d0c06014c21392d5058a01fa1eac18d213e1cc492640e1907a009490883d510a244dc070439fa8360e7a1eac83d004a0ec60c683848683108c1ad8571221e28c203fc4bd097601fc0144199968e4b6c599402596fe00945f8413fa20241b2012c02517da06641ea8341027e0fa4593413f827e44dc09f83b10d9210c41fe878e88630f5409f83b10d921e342d38a4f018710b419e90e1018603247f9835687ab04fcab783b08797145410f88ec87670d5439d821e8763009429b434196d62d9418c8b1302ee24648d2421f8eea1a3a0a2c1772855039e28a9422804b04fc1a0802480770894438402597e204fc0128319232a00ea058c2950f2100ee5e58b5900762f62012c13f014644dc3b187670c8e0ecc0a28bf10eea25f45e58b27175a2f64428874b06aa12a42d881770a2a02c42cb87ef085a22cc45882ad056223440ad8ac317ce1b5c012862717d2039c6c94145870a170c8138900827f04fc5bf925917de028c41e817f043e2fc420080a3107a05fc5938bcb07aa0d541d88319028a2144290414596b22c9c28f83cb15860514ab285a71fda2efa1e5c6f70d9a0cf415b835723de0bac80893331bf90ec6593912f0ec61d9c9fd90e90c8e0e841e58ac2843f2fc41d88af7164e087c1a190d510a2242c8aa955b17590f5639f8b26873b10ac3cf41a78862069a051c0a3215e256c05143478d9a133a194cc610bbe30ea0b0cbd90bbe2efa051ca050a8a0e741ea83470a8a028c9e784ef0efa18e436483fb0652160c24f858702c2059c4518211079e22a410743298d920ca441085ea89df0f941ea83470a8a028c9e784ef093e161c0b081670182169c1088409149513be92c86c90eee0ca441084ef0bd702ac80c919b0b8e007c00e8623001e162c2f544efa4b21ddc194830705ba13bc2e393c90c4617aa277d38928ae1bd437b86a10fc24a6416d43d5868e028c1ea449595b6306461d8b491616265c63943d5870a49621a3c545068e0e768608638868f18e41a380a307aa20842fc85450d924f3c3c686c90eee0ca42e3849f0b0e0584a8786f50d5e13bc4c843478a8a18e4364878d068e102432e83e50b4e292a1a3c6390a8a1b243c6865d00424a3c31c80a30ce6151436493cf0a5e171c36886f5068e03244ac94c5092a558a1a3c777065222945f68347060e5354441810907391b46194950e8ce7151431c86c90f1a028c19485450c7219cc36886c90eee22942e3950f0dea1c54ac1887e8da354048aa950e8cfb1bdc8c646738a8a18e4364878d0cba151431c86c901461ddc19488a517da4f3c29785c7093e161c0b0816d2a1e1bd438a958329aa53141cec67d073a202232ec5452ade18e605192588bd71a843f245838d42277a2a2c0a30a6f2fb4a698bea8a432f645f78b7f123e2d620bdcbd902f62f2a070cbd901c22f2a26acbef08ae2f9a18bc5010dea1b3418b8521256a538a1f6d26b1a8d0ec63a5874918990d0e209898d11e90d061f2920116fe0fb456140e78192039a19cc82317d502c65e58af70e9602c2127d071017201241a0415986861aca09fcbef07e22dfa073c703067247b2058c159049d028e051819b29d1028e50280e70162028c9e7813f218252b489b87ff0a7214dc073813f295a14bc2c185850162028c9e784d506ea0ec401c44d5a18213542a245bf9ab633cc0d98ca88a8b43044a983fc8a6f21444e8413f8b06039c0519137252d039e073883d0162028c9e785850b0604fcae3852110a21fe2290c317136213ec888431789f64cea09fc5830b0a039c41e80b101464f3c35089bf13be4154889813e81cf20f405880a3279e039c18b95c710a24b9c88a44d586860d1426a89b0862f03b427d926881cf160c2c2883d0162028c9e786a1137e0fd49ef8407143a14e423f40cf8fda1f6c723819f1c3d02c605193cf232a02c42908a048163161446484bd0d4e53dc28f877b146e02c40738317019d14860c680a31482160c2c289b5279e) (ReplayFast.packedGroup 6 0x22c429083db175e2d4c1068b1e87b714542ea9510858f1454556951115dd091686083fd0cc21b243bb85d50ee21bb41228abb12d22ec4157860f058e145c2b891ff0682167c2918171175e1abc47686bf094a41a2163c6ed0e960f6c3cd8171122a0d044688b5310c2099c32390fd2049091628a90c107fa17548ab88b3210623440b584192a221984a568943158e2acc2b8835b058e47fc889859f08d2148c29782610ec60f8412243f5a1820a6c15c83fd0d921bd49f683e50cc217545928bab15822f7404b83f508a22bd405c823b1cad1146372860f0d8a25d43bb8771055e3f9c415890d11ba19e4252841916ae15c42a291fe87eb091c0198c70857343041f284ff0b5217543a592110a0200ec1938451057247544a383f488a32ddc4b19157210605ac1fac0b70797140c8898fcb00ed0c9e5be82b915e900ee18386f50eee1404a2b80c924be0cf4061803b29d902160518133044e0a6c1e58327010a054c3d5849117122b3445b879706aa1142042c153080e1eac04c85c917c62edc2488acd012e420c737816b081202121e5c0a30266089c14d83cb07ea0fe64408b1907e22cba1fac401014602642e48dc91b961bd43d585011712515c8f783f48797502c15d877d0d9a0a6c37a83cb084615c41ad86af025e443c28084ff0bea26c4a7543cb8f562f8c24884bd0be50a6ea80829b06771eac5ea429baa0212dc247850129ee063429392690baa100414d83f91ce20cec3d58bb68677025c3d58acc853712dc3bd92d505360c9e3d58b2e853717543a587ab171205a457f42278266028c3c3883d044e04cc05185bb098a0a6c91887b1170a2f7c564852d17650a6e2ea874b0b521ec45c2898b17be276c5d983e906aa05a48ea83cb0ca62bec204840f0e820ab4064870324be4fe41938b5b17ea12d425c833b0aea1164097829a898b04cc051883d044e16ec90884c517be2b245d983f322ae1b1404b84a91166223441784cb0896163c57d907101720cb411d82d1049652145fa458f87e61dc437682af27fe3f9c4c78bf48a5b0d543eb44c58f62028a113d501107904ce113813301462f5c5678be5098a14b427d8bb88a5b172c10044c58146089c5f2813326122b3c5eb84958a2a172c2c74311a26e2ee2113c0a3026654045678b3107e6266c2038c0f092a16e45c591cb06aa0ac447f90030c9e0f22099c0a30596165c1138b8b16622f5c1f4835502661bd43308c03073a183ca80913717ca2ee4329952b05661d041888b008267165c1138b8b16620d541f4877517ae1ddc1ba80a3181214b45f285ad0a2a172c0bb80d50b224cac20488e9116622c445b888d21aa0f24a5c86870d161a4458080c909be25ec5dc832d098a1c24225864725de2fec25f86490266300a296d501044f165c113421f843e4caa22cc66f08b24bba247c04500962732113c0a32ba6303c5c58b3117ae16e41aa822717ca05dc2e5932b0e32420c1e4890912c1089e5c58b3106aa266c60795d306ea1dec25b9309044e14b496a82bd1602123c0b894b921aa242caad85c11771165e9088597099f133c60745978146165c15d877d06ea303c5988bd717ca1cfc2e591cf17724f249844597831a53da290c5211565163e89b9511177106be0548739015506960d7858f03760694719458f9e7a068472f41af9e5e3db40d78e408b0750942c181bb034a38d22c1c5831e6106ae0d5858f036e0694765458f9e863bb20d5cf311eee06ac76c4583835e390a2b7ce6127ea3dc22a9c0c107a23bda2a2c5230d5d14863a68773155e2afc55d8ac506a6178428a860d0e8246041194517977210645a9450589f64fb2277cb2516ae0e9c5f044bf96c21d4c25f44d58ea60832267c3f7166112fe598820d17f512f657f841916bd12ce44a87c12ab512be95f8bfa892b0634259856e88d312fc8ff4455881e2d52228c2b12a1106261f4818881cf05dc28a83b301cd0b5616a888f20f106263a281888863485c2a943f5981e361c3cb8bd515fe11a45f1427184e219a43204133907604ca1cec74b0e9e300a1a6caf516ae2f7409fc267027e34f2188cacf06222fea194c99b0b3e2fea188c66b06ad0ae60b48ffb164909ce3a58bbd24822bc20cecb5f08a230020ccd155210e2eca0a2c4630dce177c25585130bbe05120c4c51502ee177c1d9814482d30fa41a1416187ee0fc458d40a3940a0096012816108561e8c01280a302c20de421590a9216248443cf87a50d2a1e342d38bd90ee62fac5df8be915ee2b0c0b484ab0d720abca2e88b2830b0cf4870897725aa4e2480a887082c30584858802482c32f2c012818503124a1c0b04189a32a028a0c2d49b004905860b08b7f17b22efc5ac8af702ee145425594a511b505ee34390528147028c857802482d32f2ca918bbe814700940b4842b06f2028c5f6817b189e31f462f839d18ee4bc42d985150e8a177c23190f30fea22cc468875725b505ee24e80a382d2009496c83790856028c6278c7d18be30e42d985df0956548c45988990f3e31dc3738fcc81472fbc0c28169004a4b641bc80a303121ad43b189f717b22f2c0b0864702f506261ce802482f705ec459908311a224248c3819882f714542c795230d1a2ccc0bd8b62830b05a401292d906f210ac1a08171085e1e7c0c2827318f2314463081891876067423184ab0a25)) (q (ReplayFast.packedGroup 6 0x2b1a052d13700690166029807b0146019c2e98035226e16a402c80a50f722e1c5da8be107d208ac0b440a5814a2f7a02cc5a90ba61ddc38286c90de61e3ca4983e507fa0c1c09b81690ada1d1439d821f02661e7c1d38353250e102402c87730a2a01fc0c488b112d6056c5c040598e761d142b685a90ba625bc5be897317562bd43ba84a70dde23d4433886510d2226442488b904aa1f0c27384e906de0dc408b875f0c12118406c80b30522046402c4169970e2f845ff83550a2a05dc3cf840901a904de3188249026e0d341158189176904de2198184814b2e140c48c0480f7028c03385d300f6029459886eb00a62c942d6819d0f62117c2318b2b04462ca203dc0a300f62cc43d78b2c80f7028c01a816900f6019c09b8be5181a06245c541378146019c01a803b226e04dc28382270f5e2f82052c07b006a00ec05283fd2182451428340a5806a44dc033803b006a028c03d818d014a1bac3a585d30b52141c86083e5028a0804231819d17560c9ca7c88ce849324845be4201860e1d2c3bb8bb117ba2e0c253851520fa09442048af9018606120a2c6f10cc102965c58be50eea0d541f4851500fe05dc45888b721aa469ca5c82b116022b3c0528145180502960528445097d063603d8035025f170c058407b806a019c051807b02d204bc9089137026f174c3d78bb5159608045f0412f8ba6303430d8be50e8a15b409784230b5a145403f8acf116622c4446889d20ee155c5dc81230b8e04dc7e441698b86279a03dc067014600d401d83b102d244dc37585d30b520634908829b033201fc0ce807b116506665d58ac124362f720c6c5d324221ec45ef8bb304022b220b4c3b117ca0c4403f88b3111a41dca94413f8f5e2f9203dc463111a2b1c83b8bb080cf01ec01d8b21014600d49438af1232a2ef428a85cb226e2e9c8ab88b721aa04fc5bc84fd00cd04fe9089511157901ee01d8053177a2f1c051864d006a44dc5d39157210605ac3d88bc121820f941008abd07f62de422a80c304e5014e01a85c3070a06340584035806a2cbc051803500a61edc8578b2a80d305dca6e90d9297100d601a8bd50146014c85787b717a1019e15991a6806b028c1248053006a019c4408b8929364a1c8c98b5f15fe04fc60040678ba610ac1bc879f010a2f8c88b8169180100d61248053014616e43db87b5049e100403480350de652645ae8753250e1e948c9840900cd01a62dc87b7049e0fdc39f85d3250e066403d840900d24ef47fa88b72106435448491a508ae2ddc5c292bf170101a64ba8bdf15ea2df42d180690d762f6a0ccc3f70e7e0662127c42b06f201ee3cf85d30f461e945ef8bfd0db601ea0ccd287215e37345c2819915f5092601d8bc50076028c02987b7215e2f02029c053165e028c02987ab1661016602c87c9117a1eec1248658814b198c05287f10d32215c31641698dce067203fc5ad2a4501ee231819c80a7496401d80a30c9a20f403f807b00a61eac5e28bd51712300462c83670dd605a457f824f176e09c42d380850a3e4b82138cbd5033a45545f1424f921e233c44a864711120d5c83b8acc80a722045e38bd7181e2e2c601839d0e7e0ae4029880e80f720f432686f10cca01ec3d58bd517121d2c0b48aff04e237dc88e407b8446117c33286f1110219345e38999181e2e2c19485b908ae241c47f8899115a400ca6e807b17ca2b3c1ab824e80ff00ec051883d0c9a0aa416287ab178a2f541b386eb00fe2f8c042819d8956144ca91407f831a0d040ce8aff0582109c03f9476858b0aa401d80a3107a2f1c2678bd7181e300c2dc82b917724afc5fd845711fe22b49de92bb17c90ae6259890e855300ec41e829b8446199488182f721ee1d9423c829d223a111c1ad92c6849f2c045c5824f06aa5382127cbc716021bbc96b8fd9177100ee858803a843f2e0c0298bdc80cf019c59787b51659019e440821f18162f4c5ae8afd17fe2e1c39f83530dd2099c159884f0b7247c434188cd00cd087e3da8b5f18022bfc4e28b8882672d5c5a683e900a716b428a835502ee087a01dc03b0146014c5eb87af17a5014e051803b24b2014c09987af0baa2b2ca808be10402091689b8bb48267028c01d925900a62b3c099849517c904ce01d950124b1039e9188785163102e6abd8bde80a7014c37a803b014649643bb830701721ebc5968bd30e9617540998be1044e12b426f907501cd089e2ea874b0f5e49645da9157210605ac9088b8702d2103c57e80c316b904ce25b83d524be039e5c3816915f902e601d80a3181a2cc45eb861b0e8a04bc5c583e901ce2ee48aa8be50b5a02e2073cb310076186c0978b8b07d22f5c60687452a02039c5f2412f8846524205cc51502ee0ecc995405380760e44051403b807613ec02940858b7216b45f14053807644dc41e403b8266028c113829b010a00ec19d86c9218216a45e48b2317522afc4b682a907ca0ff42e784a9012e2f3c372812f15e6180c213805320e202e41de84db065a08ec162803302e22f342c9824b0c5622ca097c0970d8a0abc828403b85360cec860921100762f245d483e516f62bcc2e784a902ee0e6c1284085814604cc113829b0dea1dc43a585d5010a1b2486085a909fe198415c83fd07ea145412282c70c06109c83880b9077a093c19f823b094a3f7401988eb025e) (q (ReplayFast.packedGroup 6 0x22cc36282b48267465489b851d0dea1ddc1fe83070a02535409a81030ace05bc2a182c508da4ddc3368256804300849e7813282d3055c30d8b2715ee2d644e98be8826700d401080e303f2429a010c0352256038c17f803500421e7484c869f0eee14748ca87d2804300d417f80e30312060c3c681170042169c0b89137232a05a41fd813324ae090c30d413382ae0924099416985fe060c8ca83fd049205a2010c253226e4654a039211004106ee280912281c7038c9e780e300de4ed42b490a70069060e10982fe81c70bfc01a80e321623f84895818904a604dc0dd8117034e056c4e841378dea1ddc28283070a0213eca1040e3806a038c2c682f301c6163401a8137047215f417e83fd21320be40c142fd85fe48441838035026e15f40c480e30ab61ddc3c6873706ca494a11cc03505fe44ac109c78f03131a54364879d04a504de071858d05fe1ddc01a8239026e0ff499b8213079a147403c8736826f00d417f912b0472484418380e30b1a1ddc0c4855f10d60c9c1299193026d062601a851d0ac103660c480d884730bfc01a80e30b1a403c8a2851d0a86015c2b040e385fe00d4071823905e7069c4e8912b05fa52c419d42398eee147408b856300aa21da071c20f04221ddc071853b04724cdc15b830705e644ac12943438a3a1634973856286831b24288433f87a20ff219dc4ef02ae17340704169a42205a2195c32b044d01a6034925686570cac3d7832886572cb41f48b8684871ebc5f08acb176a4fc482b907682d305a41214329aa2e2e2a034c07f13720ca45f28b01166201a45c543298f5e2e1c2098afc82d3169c058407fa4ae01fc5f68b7f15ee2fc43a18bd880ff01fc3d78b2d17c22e1c2d6816880ff2f945808b31171601fc47a432789260d1c378847a84a70e4429b4243a4ae08a430d824309561ebc5968b870fb22d720acc34502b1060e01a818304a61f9218cc4fb23190bfe01a912b05ad0bf60ab861b0b9e17642778fe101c10b5e16b828b893a0a2c5f542f3a71213ec33e927885af42bc92c42d582661e6473142c788b6150a162c51d0ace015c2a142b9904a20fa127ca350bf63c9475b8fb51f4e00147d741198d921ddc378824f023109e636487150dea543c2638508819b09e40668280855b068473b42a9a26e06ba08bc51d022d06ee1db87f902b6160a0dbc1bb036e383a14dc0ef05f909462c6876c82b713bc30d85cf02af2fb40ad8b2680430c1c9ce938901061b24010815704a2119437b8290840f15bca0e8206850f0a6c1438e428537068c0dc8e34852347ac8178436831306240da942c826704cc7774207840e3dc2143c1ad1e610a1672c8ee303663d8a139c77d292d05867aa8f61050a3d5a059c16113f202ca113c227164d044e2948363022500a6014850d2a75094e0d5825309dd09c609c8131076909b6179889f11be285a12ac6d70daa501a129c0e10bca186a10ac1390cb5055e10a8213026a51520a6c157029906667bf81991e9108061008f0e84a30084947843712b1093e30a86fc8493204c4ab4243964e0c645f88bbf17b22dfc4ab8168847346348fe422787d22dfa10fc139246e20e2103c26d1db1080676081b31c5106660d08e6c831b39141b08f6a83133b2c0d18ed882d312ac170409f860e027a0adc3a716b104de28e851b0ac104ce7bc81b31cd1046630a93cb02223e6423a82390485045e2c685390ac503864e38bc281b33cfc774819f1ee1030e740819f1d3502ce0b08b36814b4d6c82580ca80df01bc7fe409f85761b5c43d887d0d5d01ee269854280cf18cc640405984961afc16b405380b6027a01dd211295a48548ff852f01c100d6012805900ce18fc01d805317762c8c02c803500ce1b2482e878f17920ff403d928715e501fe86c94dc80cf0164029803500762eec3268bd700ce2f4c860814507ca2f3c052921100fe2afc3a487710dd62c8c25390770d8a025c4438891121a224ca2d88330f3613a415682ff081202b457990df0dee0cb419582d10476092c0198bcc814b05145e7874921820f94a568b230d922dec1fe834315e61bdc8f583570ce2133428480c32021019e02987af17ad0166012803500a62f4401d8bbb00b22f2459185ad00ce4a1c579807b157e0b5403fd137175101ee908920116f60f94034c35500d1019e029820680b300d401d914d0a0d014e05180670ba600d403d805900a62c94255807f116622c445b889911a2211c86a80a5250e2b8437780b31656066c273876708be118c1d08b290df21e7ca498645081210ac588826316321d4c1ac838281674a1c570814529322ca41298b10814b2cb43dc8b2b0f4610ac58c86c929321e3c9438b1107ca543202cc07b0146019c01a805300b244dc2e980a5085648443d2879f0db6066428a84ab00fe155405940a5a50e174c05280d90ee6145403f88b3116222dc46890d5023215ac3b1864725b6045c37c879f0cc6524c20491a5169a13545c041198c52464c08bcb8317622be41f483550fbd03665be8bdf17562bd43ba83e90dc2066c25382b30ec60a1c5ee86630f3e2f6c2048fdb10ce23d2052d2870f4643040a2949908120f94052807f116e43548d28249170502961a68b7c80b3014c03d80a300ce016421580a50f4603645da8be104561e7c5ff40d98ada1ee43cf8bdf0c522ff2059cbb12a22) (ReplayFast.packedGroup 6 0x1443b0892e801301e4000844b0e560024006806302ce004427080f505ca239a008c00d00c61ffc03c81670012185430b857d2a62000422586a70d2e127c07a80bf0a1200dc4e6400d80f2014434f869700221c54006401180f201443b080630022031400689270c15004600486970f1a004404c8009009d018e004800e802300246d186150c2e01e42be95311be2355c24f800108961a7c309869700861c5470587650e0e05b400882711b1e563c03340438002185430b95311be21214021800300a21d5401887611b6a0554890829306ee42ec55581cd1b1e46dc1bf8d0c801301e429c8009026e1a7c3ce837500121d9402886130c32018c7b98a05060e55f2031c00900f215f405b87650c8e185430b80792a6201443aa80010062184c4928a05140e282450089e30dca4c343d580030126283c18382f913ae570c12588e11ada230c242890d00c618d48264093829e0554672400d8176282a004c07900a205b4004800d0073249c01c400d8c2a185c2be9531093e4e943b082710d3e1aa434b871505da1a7c353800d226e4aca03ec9391415003634f883d06961e92004c0790ec2185430b857d2a62272c24f827102da004462180510c26003401c8047126a24c400495a50126060467a400d80f21d842be849f0242185430b9531139601f4138816d0022310c02887550002112c34f86a90c261a5c0c882ed0e2a21b408c815d226e09ec283824f0a160c9427180f72a32338c67a8ced19c21c1c8a0800c82bb014467487f7107a100c21589548233014408c41218d3e1cc440e84d905f21ffca714119947602ee08c893880f31d9c03c8165205601e42c691df04420594090801903064be435486970ec609a40ae82ed070202ea0ffc2f10002184c0ff42718002112c398872b0c260a8c1b442098002184c64d8d670e2237420c8c0031a82037c64741858002112c34b861905464f9a0c1c76302ca1cac140853e8177014434f86a70e62184c3ce85a50a9619ec4f28a2b0176276205bc2732b820a346b2409b883a2722028c09b279e014204dc05101364b9c04d80510afa14e434f872b218e0b6c3ce80210df5026e05b8185013609c209bc2690ec902de00780510afa1a7c09b85bf016e1e741ba8183004a17542e78bc90d2e41720c1c69720ba1bea05bc1370b7e228c30a861700a215f4a98869f0d4e1ccc30c879d06ea064435086fb09f2401c02282050412060c2fc80b71ae1064634f879d06ea01442be86a70322009428c85d50bb20114511899c83231a7c3ce83750c2a185c028857d2a621a9c35b84f9008a0644200413780a2127c17c9319026e0c1c2c2831680a31d9c24b876700f2409c02841ff9a76351c64782cf1abd014602887310e6651f413c80790d3e1e7401082510df5014603c869f0d4e1cac028831325fe018402584f9026e14fa028c7330e6251f40ff805085031364077933b02b909e66ad8d35034232a2139d5c11b2d064635386190c2e06442b2427187da49ac68a81a919b9095e010822c849f018402d85108493042432142438f1e49620d8c8f91ab2345c0d88d48837f39fc0df8e108483018402f95608473181c4638d6f059a328a114c17502e62df210fc1a11cb5085634e82410199084e1498335135e0ea20fec7b51745021604289f683f71bcc14541f98de649e20f7ca77037715cc53d41b790de29ea065c0cb1e81066614394ee8317295c53e83a714b9062653e81878f5e2a020c2d335191e351c0df8cdc83070e7c1cc416fa60214fa0b4c15b1dee07740f781c103b1056e19b81b7129d007e00f8017003a0af42c5415982ee29d20a6c6cd0de603bca1040c381863a9a069c0d30e72034209cc2ad1f1904de26c90b6826b053450987dd1ee904ce0368071265d00d601a8a6882330f7c0cd40e3833220440dc81a31c75032e7ba81a11cc900d60bb8a9a804300d4065857d0232038c0108035076e425c0584119819614e401a81190afa00d4a4d80210196038c4b889cf2652147489b827904a5046601a8021019615f41db40e3819600d42be82d6819700d401080cb0eda3e2c1558270819700d40108ff9076d031e9ad8443019501fe77c81b31f1101a61fe80bc80532bfc58087ab15ed008601a912b006a0084a4d82ff0eee062412980690dea04dc03f81390a4a3f8425b905f2aea061c0c58471077200a42ba86af048243ea03fd09702721ddc28e878f26c655d41fe8471060e16f4a2880c7127501a603493cf05fe465401a8021212e04e403f8657042901fe01a80212936425c204842d04920cac03f4069806a0bfc0c480212936425c10f94af085a1e3c1f2824900d1008601a912b02320084858825303760bfc01a818901c604640fc80210ace11dc0fd90b104a613ec37a878f0fa207f43bb81cd232a01e409984ed04e504ce12983fd251e0614140813310122fb2099c48b026a0b7c1274119806a44ac0c1803501c6147408c83d12826254208cc2ff006a06243c681330afe15ec8ca91370306038c97380212162094c09b86f507fa0464183850102b21acc38a89e9054a191c43883c1052205a409ac61b0452122c3d785cf06d62cb2099c18305fe00d40c4802121621e342d38253026e1bd407181710a3a44dc8ca813307f60f441a180790a8609cc22584a50c360b540ab84ef02b61ebc2c98acb176a))))) (q (q (q (ReplayFast.packedGroup 6 0x550a14dc1750fd10a660378f4c8237046c4bf8d5c8523452418f8238818b119c062847e851b54945dc428781d2456a00fc17502ee29aa000c001003d0a0e000829a83f300040fc414d8002053201dc001007509f6000827c8503000495b427b800228b213cc00129a109ce000830e84e300044a9426980024e42121c00111690906000887684730004317422980020ef2110c0012a71022e000808a842b00041c5420b80024072005c0010015082600090ac83ff000473341e9800242420f3c001215506fe00093ca8323000426f41858002408a0c1c00125a9060600093c882df0004454416d8002458a088c0010221059600084f482bf0004386415d80024b720acc001255d05560009284829f0004385414980021342046c001011904f600088fc820f0004083413780021aba099c0010e6d04a60ba91c4809b000428e877d22561db40af804c8243105c5b0411b9306345a08cc4631411044e39789ee81ef10bc9039205084a0d6c37c916b1fa6506cade876a81df00048ff403980722772066ca8114f61ea453f40c583e60802024c04928f900163938004817f02f49c480c2815708a40ac8a62803b501c00e40a98bd205d48d6401da71202a405580fb003a01ac09e40bb883a2bf205bc415083a2bb204ec17517c9024e0ba87e6810300040b2916280ff287ca184079961e10445d1407780020b0a037c1e703aa076c781400d83ca003451988531e09019e0df8ea680c70784519405580aa018c0f681e103ea3a5a031c05512223cec0f48eac80ab015403186ab1e69018e0ea81df1d3901564888f8880634e2401880fa80a3272420a89f4809f272420d89ee8093046c2d24043863e10ea020c07f1ce900e620989f4806f106c5714031828226040a1402d900a0332008c30d0429003e3898430801b075451340098d9a114a003c03105b100163a78558800716b4003400180024f3c02140018072001400180010bee356a002c0010c0a000a000c009006e0004225800509c24bfc863800300aa27da004c037001d001601b8003000a003c000872b0012003464784c302de0122006c0370006001400780090c0a00dc395816f00f100160018037001e00146af80370a7a00040048cad0986181450a4009806e4bfc9f690c7060e0262002c009008600dc00786230006018c7f980551fde0262001c043006e002400080310896355c001800f02ce0014705848d001a1304270849f0c4603bc97f854900ee34c414180111a1a00fc0a4915f025100462a4803700020c8c1bd8e071be2020427b84e519a1003601b8043001e059c002849f001a00b40278010805b127c01b80090d3e1a5c94b954b2162279a008c0370002010c0078167000a382c2468d57000600c430986191b4600b400892f91b6a0554028806d05321fac6c787050082436c165825e80a3184c30c825c809f03bc0998076802300dc000844b2b1e0042006c0370086003c0b380051c161cac03c816f006e010c0078167000a382c03c8d570002112c30988d927da2064173958f17cd001601b8d570006002400080310c261854800867500c6128c0278da30e0a4dc414f8283054a36d46c781550082001486d916100a2571417a83190019001601b8001090a37c404e83230f2633440028d0c80a300dc6c780411b46000401890db22c20b2cae292230019013e00495cc809312040048a1a80871cac29f80378086014c01b4043806e00e600482410096012402387310c261854aba88210a9626a44d189a5134e192c2fe954c806f00dc004869f0d2e1e741214037808600e41d58009008600e401b9597009e01446e18bed0d3e1e741ba80090002112c309809301762ac2027c269008700e423e804f0d3e1a5c02140518a7200e2027c0670012185430986752b0601c401c8539017e42bc18386191ee6013c01c87310e66045c815802128fa1bec13c403980ce1a5c3c7805100ce0c1c526803900de02fc34f873104620ff4049879d0042254405b40bf860e0be2037c00900de3212028c69f0d2e1e7405f871500a102fe01c8009276a560a05dc5ff25f502de39886a90e6651f41f1894d12ca1d74892820b0226126a049c69f0f3a0dd400480010c2638346ba861d156101e60048a3c80c70024ae440398d3e1e7401c86970f1e002492c40438e2a018a01cc69f0f3a0dd4033830705f2010c451833f0071019e004869f0f3a4962031c79d00a30024129404f93ae281411c95be8087002450687af140900e62df87991ae100de153923e801300249e7807880231aa4309869705da5714562400d9b46363c17d8cd08013003409b8008801b002403c805102da00e2004c009006e0034000844b0022138407780790d2e0144354872b0eca4ccc175892d02ce239a01bc07902da0034000844b0022138407780090d2e1aa439592f905d6239c0078011801200443548697001a1364177807900a2184c30c87651ee614e4496401180121aa434b800d09b20bbc03c86130ec206143c7862502a60822006c00900f21a7c35486130d2e1e3c00887150eca4be4175800d093e207c0ff86250412188400086131c1635cc1678ca4801b003429c80788023003400486970f1e01e429c857d0022026497390c6802301e46ab80431b45003600680790d2e1a7c38a800108961a9c283827b26b6288a006c00900f2) (ReplayFast.packedGroup 6 0x18a01ac14901ca058c11b401f806a1eb43d38157053652b400f4157953a52b454c41498182043e0108230801f003c9e984a103224bca076c0211175030e06180ed03b6077c71581551d2103b60eb81551ce9030e7c48f111c8e07c40aa8ea8810f2f2c2f78bf080b72fc420e841508362bdc5bf921516b1002e3d0805b068e043c28e834b05ea29dc3bc8a05010e030c2128231076e055c06c83d70016081c9a3808328d63a32005c58d0016158a06cc0d90b1a0bca061c08700b60d1c0878a0500620d2c17a8a770ef21d640cb823113e6032c799829903be163474d93470179021e1a3805b23562814087803114ee1de41188401084a0f3c1db815705e616340d381ab0b9207ec0a4405ba1621de41a3810f2956045c28e8a0500620d2c17a8a7704621e8402d8087017a459406189f302ca1b02061c425076e055c103408780b60d1c502810f00621e8411894ab022e100421283d1076e055c0d3405b868e2814087803100b61004a59805b868e043c043932900d645549c487a1046229dc061842500b6055c86e8e8c81870d1c087808701da45549c48a0500621e8411894ab022e0d2c17a8a77086a27cc3608249072a024c06181eb1451043e858810e82cb0a0421a410f821e0d1c150410fa15e0d2c17a834714ee281408790b102ca2f641328197058e0ce405882a70b4e2efc8e28b7f116e435416942c781d642c417a8a77058e3cbc8448e97016a2efa163ca77114e2efc19a84210d620d12132c3470696043c85880eb02ca2f643b982f514ee281490883390692099468e82c9177e169c5f58ac3095640148e242658ef21e841eb815c82cb0d1c53b81651409043e1a38a77140a05945f78beb05da14745028bd90b661ad41a38a770ef242c48958f8b177e191c0878081238a172489382c71166112c5f388ef04c90d362ae8bd88697454457b4347804228121a2c3e507e21e3c5f74343a2de3f2a19dd12b225e02043de400589d604942f6846300090cde2608904866b104425585e702f247cc39187170e3a1c94a2341e98dfe07a208cc11913fd0cae19e82b729810abe2f19540817308c405c41b7a26e2eca05cd205295a211490a8349041206dc05c82c913ba0f9450589d713c6280450886df083a0abcab48915105e44b4a8942c99dce06942c69337059102e69029215108a02e4acc85e906560c1c505432ba42a211405c92052b3217a4183861e836f44dc4e494ad108a48541a481b70e8e06920d7c7f9035e1f92193c2ed0ecd0a7e15d935728020a7c12e43258b9e17a453b42e785ce1bea184c1750b4e23b41848ba8864705d4184431f8a8214c42a3431992262e12121c6c904850c5e2e1801686271474140876c82b7154c0ad81f522290c3e1f49166835306a47c1430791e61f9408a80d28387070c36042ff88764822088c1110c8500ae015881b1501090e074824285cf00843ae40918d4a1a74074808c802f1dec295937f22a6147c0998091002d0b563d58a76821f44ac0408234802f005c08742b5802e0b9a107c0170569012600b80488077005c01d400f802e003a0c7c017031d037600b89b080c3005c2cf4009802e002202fc0170be9017600b85ae80b7005c2bc4053802e1122025c01709b5011e0428948808b04f42e44017802e016c030850f00960bfc4c58017802e1dfc18390af133500960ed8ea88033009453b40179326006406e8017008a064c16a4045aade016c02e805f01ba01843598045008e014c107430d8de604da06ec92700420374ab7910a81bb0c3402e805b045a011402380dc861b1b2416a83d10f1d0b5602d805d045a011402382d4860f264c3d5897c85ff266c3d8897c85fb0e3c0ac917a85434554292877b0afa0a843b642f98ea211ca01ec5250ef600f2087c10f1246064a179d433109a076c0e78f44849f464c5fe404b808a012c835824e85e3077c74042cd87f2283c1fc82cd07d627d2166c3f913c50a9e1f2920113e503560bc851506b21034166878301a9085628e87770eda08543bb82a70ed90bbe2c682410ac5082e50281e594221ebc50641b981121b020dacf23039e3e0a0b2c17517b1034e07d858d03c9032e79d8f4d036a06e47698e3f0b1a055407d409385323ccc7a6858d05e100c617791372422199c8548157076e0bcc3d082310eee29dc1e883cd079e082c0188583034e1e2c2c6853901f650cc06580d3109a05940498bca85e7464c860900f06920ce433a86511f550bc60ef80be85df02c42e390af2162141a176c57d03350bae34a878e852f013437d421d852e0872000c6cd00010b9e27f83ca823b205408e42df8042278a15fc6c903cd000e0bb800302d61c7c3939083057e1a4434494da85b74124a7642d993a246ac23f42d7941e0fac4f142d581f624f2167c7b3083610345c542cd8ea620c2162c15913850b0e08387d484d3447c13442a182b201dc0638215239901de3b4807722f5085610a912a84171474105423d847a08ec15094a8857b0d54158954e825716ac09541c597421ebc5d241bd838a06f4a1742b5857a18020f2c1e51dc239fc0f58ec683cb079474281d11da507960ef81d51cf9024e2a7854d1f71018e87889fb01262e5a006c1e500c60032156c18322664382155c41d15dd0a9e88f81fe829b05349f642a593ae0f9490042a38bd254b214fc06d0542)) (q (ReplayFast.packedGroup 6 0x6945ef41bf866e27f20ded2df25961d920ddc2fd04d2441414041af80be08645ec41ab97161ea45c441a994160696382849d034a1ee412981a7806228120d2c49d034a091438284c109c6141a0d2c705178642c412940d58bc61d4c3b780d50f02069200ac70123ca00520d2c359081a145465f82af0a2a535a0cfc38d0639015e02b85c8824310740904037806e2c020c4c1bf0cfe04da0bfc1db1c49053610c953e8253073411882a2822f16cc094408d8efa44cc07481e70119044e0898a1081033e2c0ae857d0886020407940cb82ea032a085d0c104a5033601082310eee1e3c3c88255052e0b0c23f4073804201cc5c581972a2e3cca00dcb3117ca2fc402f85d102ea086411883e5019a006c5dc84bb181e0fec0cb8f3a80372fc402f83e5019a006c0ba85ad226e100415d810b11fe22b497a8bc7030220f2085cc0f08ae4964257883c819b0f945678407062201de2e8832324263f5a039cb31201e50045fd9201159e097c1f9807280bf034402f925d14f9017e068805f00ee29ec17b80cd14e629dc3d58116819b034402f807714f605fc53c86e5019a29d4085814d14e2118c0728a76829b033453a851500be01dc53d817f14f2034419289c90f2a13ec53782332106245c33c814d14fe1404a8882b514a2297490882ce829b0b54068411794fe44dc19d410b9392033453a85ad14ed034603b81a514f5017e068849f00bd0346085807714f61b243c685390462272453b9137019a29d42c2857f14fa29cc3d785cb1502053416c87a280bf01dc53d80d114e21bd402f40d180ee29ec53b80d114e615f453e90af030d0346085913714de01dc53d8a77019a29d42a4822b0b0e051453c405f81a229cc03b8a7b0a02017a068ca770afa42c40c4405f821644dc537807714f6272453b80cd14ea152428a85cb0b0e544402f80d114a1042e03b8a7b14fe069c53b407780ee1c1453b897905da06ea03bc8430eee06a40cf85c714de06ac28e815d0ac6045c0858077018e42c44bc41ab94ee27240668a7514e614542e591572a2222dc52890d50f622a0490887a114c604e4204830f14ad06a638281ee819b06a40d5813d019a1e441e98294819b03344218a7a835706a49bf40cda15e03320d4c0cd035242bc53d41a98b86210a066c1a9019a170c0cfc19f226e29ba0d4d56f14fe26f453b41a78f5606968578a80833f001c4e4419d8bf629da05dc0bb181905de5a08a5b0bce42c459a416f800e2eca0b4c153013e0fe20a4c395259904d63c981bd0d8101fea1888271cf6076c03f409f90f61e7415d94bd013e20f2098c7790619046e08e89d08047008c0a440d3839a046c06580d3033e06a206ec2cf14b9034606e94e280e34554501405780ae42bc0388a0501731edc505407384963d6a038c5c7141d015e02b8a1080b30ac41f785d102f21c6409583c921061c6c48483ba80af171c507803f8f56281201ac46301c9001e98e84c127da001c10b8791006a008401f8a770bfe445201fc007007e1e4401a82170982008453b85ff035d00fe260902b00e601ac1a0878c806b13049f683fd000e085c01a815703c2445201ac11507ca001c10c919515862f6436280970b6212a40ba81cb1016132200cc2b102621f1c02c4007803216dc26085b1006a025c0878007007e4fb4060403f8f1a1b243c882950042501c19f803f01a208d402b920b1c4d015e0108a77024605a4044901f04e100fe8c28a2f0932151a003c78d0d921e448c2858d0552389c01f80b9204e0cfc81592e71c8604d472380710cee39341be875b04c2212c00383ad1c92217c02b88ab090e392a05cc2a90b1a389c3c686c90d361e4414a80210b4202e40688a7716d608540928c44806b00642db8ac28033043c0b78097004200d400c81770f220f941e89471033a16348138f1503b23ddc044837d203e03bc559419d8f1a1b2401a80190f220f440b78097230a2b14564819d159619543d68f93105a2b3a0cec4c1063e0bb456187b1159d05de0108a50803300840b78097012a0064060858d04b6294201ac035004246540cb403582de025c0108f39070a00d20b7c4c1021e4fb472740d184a600c61a38030811b034437a808c82cf1774806416386b20acc374826710c2536442a88d503c6541a0a6c7790299055e2a98878829311ac13c4139815608fa001c5cf000504c61f382bc813f1df404f412782ce09f2082c2052a6503f62c0807302624462072c5cd033902de0e287ab03f9022e28e830080f302dc03c401f811634ca00cc019003e00840aa808b8efa1dec055401f803234cc0108154803300840a491b90292006479c858d1ea623dc2ff8a768033007c07281490b1a23dc00c858d0ace124c27889e10042022a00cc2770031039600f89e104820522048c4f3047202440b7401f803e05240728163040608b200fc149003e39cc0d08f8701ca058c12b40358e1e05dc0b98a52803f00d40a4826d003e160c8b78105052a0f8c34e878d07b9007e01a81490b1a069c07e815704da0e841be814b024e1ff442e8139003e0eb41448293034a3abc10f8806803f00d40a48157003d04e601a81490b1a069c07e8157024e1ff442e814b06fa06ac14783ad003f1d543ad801f048204e200fc0210efa1de43bd801e83573d740d08e54834f38b40d08f1482af1634442401f803e) (q (ReplayFast.packedGroup 6 0x65c09c8019043207ba00cc02117b244dc08540078072006401d8003000e008402f8bd902ea17a49088ac3230a169c3678231226e01345d6801d061212a404b86c51c7e22cc8b5888d23a24ba201dc0190072000c9088007201e0f94010805f0f6244dc01d8bb317be01dc564403b8042013402f85dd0432484411881450cd600cc4af803b17ba08ec8318f668033000c2e19184800f4614807802101160062001c0390042022c00194ad2182001c00cc5c30035001e01c802100be00642ee8219000e484400190c107ca051436482312ade44dc01d8bdb158231c45ee8bab0dca025c0288b57201a2454477888d105e238483b82d10c8e2ef4196900880a3484488982611ebd00ee02f85dd0432484486083e5028a014403b8323158e420c3a486e5122e48840b38aad00762aca028c05f226e55bc86083e5046201445a9841b01510146ab790c107ca08c401d82ab01510066003921100060514a5680390042017c0458bf117ce2b0c5f487710dca170c89b829717b22eb4254832327fe420c57b8917007640345ac4007800643041f28145295a00e4010805f0116001c5f88be916fe1d2437291690b862f62003c08b0072008400190c107fa0f94a56805f0432001c5c585dd046255bc09f40078042017c10c808b000e169c3bb835502e646bc0e38869022a20340e48095003210ec37b832b067a090c16d40198462033c2e18196800f1ddc20482ad0055000e01c802100be022c0038c0917d60064028921124062e1400185c317bd014601c80210462001c5f5895517ea017c0458c090bba2b2412581bd1ebd00668ae816e800f00e4010823100be022c3bb800724021e448a2805117ce2b0c5d683f3012e00645bf85c3052e03340658bd880a3001c01c80210462017c0458219289e1ec4010805f013a01ca027c0870bae17745eb400780720084118805f011644dc0278bf117ce2eb436f80070b862f642f48323116e420c86a8917115e40345bf8b592422082456181bd012e092c00e8e56809f44dc02787b11771013e01080070b861ec400d4039811600e4ab7807c8073022c50891370072281419887770afa0cea01cd13713fa2814040803913fe022c5088a030ee228043fd85150e9622c4841816b0f62102450590c1009e014406490e107fa08f401d803313de083450340518226140415a404f80a2013c04d803b13b902062d3915d0b5100e650184e30eee00e4a918a01226e15f4895815d010240ea01cc08b14222814459908311de23440b580a5140200e4504814500f900e6204808b142228143d88a0b0afa1d8c8978647140e240c470826313ae25dc9088038814b1bac2718a050f62282c07281450231022e3bb808b01b202ac05885a7058603ac4fa8a0306aa034494389dd056603dc05288b721aa0f0c20487a0814b42c44ff95231402464c05240f787ca480407340d181b203ac501808b0162169c3ca80d1027203dc4349083238a04b207bc0d901d6022c09c87a1081227d41aa92c1054a0f12075c0ab0116036401081970f2a034407587770f4242c48a890290376452407d40ab81b2022c3ca801717da2f84506802101560344118819702990366097808ba1320c5c8578795213203440458a0b17d62f7c9088ac907e601dc0db408b8f2a426406880170eee022c5f68a0500162f2c5ec9211215205d40cd82690f4203dc561833906922d641f981251e3246ac77f408b81161e5484c80d101b20864096d0b113fd0366854921101160364858885881c30fcc03b40d9a42242a41a487952132034404595510ba208c47b7408ba13208c43ca80d10bb6022caa9921121520d24abd8f6e8117138c84c808b226e06fa045c4ab0f2a03442ed85ad02ea164c8549211116622648dd8aad07e601dc13a4017802e022c0108755215e06a2045c01700421d541054017a32a005c5028017226e03640458a7701c205d409683fb175a2fc456185b109520c9404b86c520b2164a096c01701c244dc04580b1032e169c085ca77175a2fc45bf805b09520c9417040e1802e2f6206cc08b0eaa042a045c755034e005e3aa81a5030e42bc50581870f2a034406c808b0bae176c2e88017043208c43aa8187035e0edc0708f770b865542070c4ef2a02038206cc08b0bae176c2e8818701b2170c0f140d9a95a0764a8094611775022e00b82190462061c7c8808b0b8604fa045c21904621d542e1808b0cce071409683d10f41022e10c823127fa43041db8f79034a21d200bc21904621d540c385a70b5a17dc1838017108a46540e280d922d6109490380ef0d9e504431d808a802f08c41838017032d06be077948f0412147c60f41878eaa061c2d389e6830f061c3d781e518da08c40d78be4830f061c3d781e518da08c42c4817500e507963aa81e480e7006c03941af8b863f447c884b7060904fe0cb81391e7503660fd8bd916fa04fc56086d707f6280c01081af021e29d40fe8be529160edc27781c501b2176c14f81e9177907f65f087af17b107161db84ef1ef104fe5f08bd9027e2f6c1658be103f62df45ec81c509de2d5c1a987b917be07f419083e52181071647d81c483fb2f6c5f086472a6e192c5ef8bdd04361e8c84289aa83f72f841df81e317b2280c5f280210462065c09c8a75035e07be2ee8f3a83c742bc0ecd51517b1072e0d28c04838b) (ReplayFast.packedGroup 6 0x283450287b5014901c64fa807113ba281400880a480e30bdc37b80710d9a0adc141806923dd01c605286f700c228144fa80e70f56284450389d70f4610bc943873d081227bc4e48359219e471c2da807113f9046e05a85db20c904667bd81cd1d663bac0e890dd1e8d005600a887a822b03ec1e881348217042c8b283e282271bdc36682b705060caa002c2670dd20012088c1112162000a088c9a114ee317c2f38c3881572eb405587ab177101662d58058804b07c4012410b8582467a020c7e3008216340eb410784ee281207fc013215e036a07bc439044210f202bc06f036a3d32000c00100ad0116000804481e300040b440b7800202da076c0010631011e000804681d7000449540e580020b32059c00101650386000815281bb00041fc4029800200a206dc00105150216000808481b3000449440d180021fda04cc0010131033e0008840819b00041ee40cb80020c52064c00128ed02ee00094428173000489f40b18002441a057c00117f102ae0008bb6815300045af40a780022bfa052c001141d02860008c00813b00045c4409b80022f1204ac00117a902460008c0e81170004603408780022f8a040c001080d01f6000840480e724dc03981d502fd01ce71781cf1c7d01a6000840080a723040888878807706e40c94033807600cc02981e103da3cca029cf7b03aa3d1a01dc96700aa07340aa800d0b1a02f400082d702a648b44fa40339f7a3d340e98f82806300042e4402d800206ac5c2402791ca4594006401f88d6007a00bc7f31265004e0009258800f0564a0a4003907a00060398001232a008401d823100fa000c07383fd00a5000e001800704a601cc0018007002e00c2001c07d005a01cc0108231000200cc00980bd07fa42a400140138eee041c013400380d201f40168073004208c400380010006004a013c777004d01a60348001000e0d248a8808080d300040038677069201f40168073004208c43bb921502da01a2040c081000e000433b807d005a01cc0108231232a1ddc8bb912b05ce05b44e840818002001c1a490bf04a601cc03e802d004208c401d8001232a10bc85480e707fa3e0c07681990b1a01bc0c5407d806601cc010807c802f005c0e5407da32a1e843ce91ab05d5000e001950480a704e47994033800e000c0198b2b0f6201f2016c07d000200b43ce8695014100b600380030b7600ca00bc01700e60084118803b000e00048ca90a9069254147b787b902ed001e039802100be001c8578032800f01cc010803b04621b248ca8795000601f4040800702ea430409f814d07ca02a48b5802d083a03bc570805303cd02068ca80031649012e0488290804f0d0c0b6400180e60084908803b046200048ca8003164a01f459185cb027d00060138073232a00049088196800348040458735013600ec118919507f60004005804b00062c940a6805e8097465409c40018dae1e341fd804b05ca0004431804b127e08c48ca809512f6021a025c231010202540678039009600aa04dc77705dd025621d84390097497c1ae835f009502068ca811a80030fec11891950eee0b74040800103021404053408b8eee0572043c02b02720bfa040c11d027d01f60018b2680ef15dc47140738006278a01bc121006d01461138a048077000c0784039859e21cc06e403380062cc2016c41b00062c42013c00305bd004600890af007500463d583bf0efe574c17a83bf0066122c3d58999132a2d8401381cd00761edc3da82b30ede34f4433886521aa20d4468890b0022300c37482670ea20e5c135886105f20c2c42782930912036c0a5865f043a1cf442d8039075d004630d877f0de2440c008806117f6115c2d59263030a2f92013c3bf0f5600cc34086c300761edc3bf861b00be574c8678be5004e00b488186650eca0a7488e402d8566017c5b090d110ce20d436183bf05ea10fc60186e904ce1d447d0830b109e09fc056812323663baa013c2b3077e574c5b090d110ce234441a8b311332265430d82f507fe0b2c3668051004e300c3748267072e058c13582f906160e941d18489015e436a013c2f72206088c3328011005a18f43b584ed004e15f49c640518c360bdc5b082f507420e5c601910304461bc400893970c7a13b40c2872880771edc3d58c0900661edc3b78b5b130e102c01d8b2b0e7e0fac8fa886710ca20d44688039049d00ee3db803321622f045ad81f7017100e642383550dd20acc1338751072e09ac8e4886105f2213c185838705260e9407f80db0aa21224a4640338f6e00cc595877f107a0acca4d90b100be2f0420886ef0bb602d48fa8867113200e4220868509d100e62dc80b880671eac857803300422842019d0af00721eac15982f5077e1dfc92c802b1662110435d8bfb0cd600cc3b282470742465a01cc7ab0b7242bc508401d87e2104415985b32285006e12586bf0e82219c432882f109244b4aa3826f06e605444db401986aa10541e24003802e022c0018bed181a2834010805f046208642ee81a5180a00645e186eb232a2f8409f817502524bd48b59083122e05ac80680bb16ba0afc02980ee8033005c001808b17da3034506802100be08c40d28c050bba086427d8bb5232a2f8409f921101c22b2a003c5d10bba2f92001c003230a170c0038003230a169c8078039004208c402f808b0036)))) (q (q (ReplayFast.packedGroup 6 0x166c23f8051288211ac02f800f05c609cc0b2400f80ce391406b82071db6054416580351eb64aa40178483001e11747be403d81aa0064a20820f032e01c403488790b36262423580eb0152016403a806d0079005e00c80d500e201a406e846b00be1b040298069003201c406e80d5032e00ec02f86c1020221ec43c859b131211ac02d80171235016e235807500da456c8bf8191007900ee03880dd00d2035400c805f0b1a040c01d405990f60ba4369825c80af08642ee85db00ce0bec582405380c2012a028c19708d6166402940338382222a016c02503c207d47444019805a006402d80e501aa017c03c806900a2016402b8033006216340d284dd26b61bec91d832680f300b400c805b00e2035402f806f00a201f416e807901324e24073407980de017c0578029023a0c1a037c4d90061016e016807100b601a405e405b81aa00b42c680e500be016c034806e80b701a402cc02d01ca002c7c14051805a039403880d500be09b446081b10b1a0554091402d81aa08c2005c07101aa017c10c800b016100663bd807101aa017c7ec94f700d200cc00c80ad02aa225c07480c9017d006603880d500be034c00c80510bb602ca00cc05f01a627040ea809280172dfc016800b17b22dfc06a807100a22c9c5f8805f02e6006486a890b2ab64554055404f977e17c45f8402d81aa017c0058071164e1e842048173061e4354485955b0699002e06a805f005a013c00580590bce178c8588c2080b3013c02880d50b12065c038805f02ea01a47a6404f80e2035402f821901ba03542c4819700be01c40ba806904623cca016c02d0f5601c406a805f005a013c5bf402d80b21edc01694d317d900b606a805f00b216240cb802d0f6e016c5a5405980b202dc02c8b1d00e20ca406a805f02ea2e642e884bb16ee16cc04a8b9d08ae23fc456811700522e4202ccb3100e20ca42d980d500be05d439f80590ba21c64a5a817b0255016602c80d50b12065c02f805b80b6035402f8071065216cc0ba8589061e028c86a82e712160944aad845726b6306c22d8c7480b303540388329118a1cfc1aa8589032e16cc02f817517da17448678059023e34dc7a9807915be3074266809a81ab008403840038b2a000a002c705000900b6382802c802b1c1400a40cb8226000a063c0f7000502e60988002811b023400140b5855a000a057c0c7000502a6a5e8002814f23ec00140a1844a000a004c0090005027611080028137060c0014095a57e000a045c15f0005021e38280b8810b42bc00140618d9a000a026c6cb0005011e3638002807b1c1428840398e0a0d22015c33d000500a627d8002803b42bc002c01d0852001401c80a6803b001400187a50e0200a457b4011810a011c50240058f42109421590b12326017c0158011177e2fa45ac8005179500468c987a1084a00ac21590b100060074008805f0006027400287b7012900ae3d0842b00be42c421284090006002c05080a90116099c03082f927c6117c20f803d016a00ac04d403d80061b8c18188371136007402684ab0f6e021c01e80ae8153004400140a1a32602763db80a081171e84215805f2162102413380610e0e2182030c6e311a6235444d87c502360072026c5db09d100ae3db8002803b1edc04d40118f6e02a2001c003039a018406d87a1002210945ad90a915f602742c4808b0f3a42c402691930db600ac6278c39000a31da008c0ed00c21e8420487790006073404e8589011600440ae811106a2476c50540118006022c04e801116b603545e8401180c2000c1df809d011610bc57d8011189e007403840a382f2028a064c3e501e1031e3bc81f8804b07cc01240a38e320f1c3439012809f05d42d985e923a5000e0278a7b01fe000c858949b232603f47c593032255013e53d804f0006028c04580ed250e049204ec00317be42c48aa850681234554063876280c355cc045404fa132000a01bc04f006e3ad40ee8fbc809f3dec75381f51f0500de0f094ca806b03e412681b305e100ae3db8bdf17822f445fe85ab006900a63db80a68037027400d87a10121006e00d80610f4600a404e805f006e00ac1ad87a317e2017c50882312b6216e4027804509f60c145e3810b2141013e7c882770afa013a030c7a1000500e657d87b715ed006e00d914f0005006e04e87a3003600e43d182f7055a2cc41608acf17e21bdc02f8a11046256c404080c90b723e048b6817106c611340c486cb0519006e3d182f7055a2b3c37b870505ea017c3aa837700c22fec0968b8b05622cc41aa801b2a9e284204ec79500be105420e841b013a2dfc01480cb16b21df4097409d80be105440b87ab083610743ca809d0052032c054812f855a04b604093ba81d7083c48e40e980e616348dc805700bd038e26b804a80e746e41f2815500e609b404481030326065448d9133215216748668533031d01ce039808908de166c081819301d2246c14390a9058208a426b814f00260d3c8154073a3720f942c681550a72038c07581ad034601cc0ce8e5081d744cc8dc83e502aa14e407180eb144a135c53b804b0065027e080809e801f3524246800f1f0904a66ae8d37034232aa05bc0b7173101de03b86bc824b004457d41239002288446b41218bae22fa073c0e71e723aac0f58f9081cf25744dd407180e20344505407180e2) (ReplayFast.packedGroup 5 0x18415b80cb005602d40258003014203fa003c02500290006005801d001a001c00f82c5001a00742c6800102aa08c400880c1020d0046006801d000e007c1628010803f0d6c14080cc80230074006858d000200b401884d301c603cc06640078e6a0334006810d003a00040aa82310b1a00b428e8143000e109437d89d1140a09dc0718030800308c4016805f00220034118805f00aa007c00e8281005a08c402f8055001a007c212858d0a3a1bec000806f13a100060168000803f007c006803b089e00e201dc01f0a3a00e600e802d001a0b14018858d00f5007e016823100be004600880e6803b08c402f898500be1de43be802d003a494408e81291a6e28144fa80630f5602ea00ec77d005a13c400e81391a6d00763bc872d005a017c0be86fb0ac200741ef8028803b00c404c801e801b002c00e80cf005a017c11880390efa03ec006804d009500e6018809911ed00b646484b7226612c402f87292472015407d802d0a4a00e4024813a807312c4394805f2472015407d803b005a1dec2c6836d058a00e201dc77b0b1a12c439492390d361ab4351828313a200ec0a08077240e002a01dc4b10ef61ca401d831303fd00ee351879d002500e602f84b10e5248e407d858d0d4600b4048879d041500b61c9813c804b00b40128e9103be3c4201ac05f0df6005600a81d6805f10240ab858d0229008e0e1879280330f443be8155013d005e030808c802b08bc4f8400f8efa0f640a7400d801a084402f400b81aa08c4005806901aa006403880dd08d6017c01b952f020a055408180c4801701a406a801908d601c402f80dd001609240aa86c080171024034807101aa017c01d88790b4e002c007801500722284a8180870d6a03648c3832f11fe2ba48019360802b003c8a880ce801f002c034807101aa006401d847f01ba262402f800f04021b040ed8017002a1a74352831b0045005e08080dd1ed6391406f8259033e06347ad828502c2021421d843905ea0ddc19982b90711005600c807101ba01a406a81970076017c00786c1020211fc10081db1ed6391406f8edb028e002c43c859b131211ac1038085087610e402182f506ee04dc023825f01f2084a007c01901aa00ec0829159011e003c042843b08720e54001400f80e201a400c808f01aa065c43c859b08d6022a005c01901aa065c0388069007621e42cd944108d6005c084820f007a002c03080b904f5002e038803b0032005c084803d00d221e400784a10015003e06a80192882042410781970b3611ac36c827b031203d400a400b801601c4034803b01ba035400c8989002e042401e936b050a0194082819710f2)) (q (ReplayFast.packedGroup 4 0x4c000846b000a00540118003234200248b2800700020054012d11f21b9008e000846b00be0054070801b08ce020c0aa901900d6046200ec05f000211ac00a909d000e030c01191330039008e0008015213a017c055809715662b0c0908abe803f000c21e4019810a001606780050015005600580250002008c00f800b27761df400c80e1004e0084118805f014e00540229417123600a4266847f006e1b0408e805d0292022c14288a100ae013a00ac01f0046002c053800100320384010823100be005443c9407266e52dc360920b031d008e00c8080803f006404080210462008c093846b003d008e011802786b6002a011c001004208c409e8103032e499c9fb820901de14d40c740158042017c00a80270fc6001c03f83d10045009e0ad8878802b0064010805f01124cdc0ca81570212005200cc02b00420004235802700be08c4016800b27d60d6c09e82970266232c00c802f0a6a0b62016c0130057009ca43800a804f009c07f400180420002013c02707ca0084000800b0cce0f4401582e7005a033c00b402d80420004118805f006a006c020402b80160d6c09e40278412002a012c005019d007e29c81b0803b017c00380cf013a00a40134015a22a07840f980328023029401f80d1010a2842006c05f0efa1b040ae909c8007) (q (ReplayFast.packedGroup 2 0x11ac00280150006007c009800100060f440708015000e0f5c0064007800a000400183d122660054063846b02aa0f5c003804510f1001e0009133205601ac007834e80070004235805f000a00540098003239a409c895800700e6005c00d801c8007017c0098001000a00540018081002e0094003400380be) (ReplayFast.packedGroup 0 0x11021e008400c800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32221 : (runProg 6 (evenMask 217) (s32221,get4 s32221 0) p32221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h104 h106 h111 h112 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32221 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z737,(R (R (R Z4829 u32 32) u78 78) u96 96),Z737,Z737⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5645 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u64 Z2466 64),(R Z6680 u111 111),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3647,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z969,(R (R Z4990 u32 32) u96 96),Z969,Z969⟩,⟨Z1817,Z5853,Z1817,Z1817⟩,⟨(R u53 Z2721 53),Z6891,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1146,(R (R Z5246 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u104 Z2066 104),Z6186,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2847 117),Z7177,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z622,(R (R Z4448 u32 32) u96 96),Z622,Z622⟩,⟨Z1358,(R (R Z5515 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2278,Z6410,Z2278,Z2278⟩,⟨(R u64 Z3170 64),Z7449,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z779 u32 32),(R Z4851 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1590,(R Z5718 u112 112),Z1590,Z1590⟩,⟨Z2582,Z6744,Z2582,Z2582⟩⟩,⟨⟨Z254,Z3725,Z254,Z254⟩,⟨(R u68 Z1008 68),(R Z5036 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6002,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2743 117),(R Z6929 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1176,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6250,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2922 57),Z7253,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z654,Z4592,Z654,Z654⟩,⟨Z1394,Z5584,Z1394,Z1394⟩,⟨(R Z2345 u111 111),Z6476,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7588,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3548,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z849 65),(R (R Z4888 u78 78) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u123 123),Z6781,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z310,Z3763,Z310,Z310⟩,⟨(R u117 Z1064 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6054,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z7043,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z544,(R (R Z4138 u32 32) u96 96),Z544,Z544⟩,⟨Z1218,(R Z5393 u90 90),Z1218,Z1218⟩,⟨(R (R u106 Z2185 106) u122 122),Z6302,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z2955 57),Z7348,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z670,Z4708,Z670,Z670⟩,⟨Z1450,(R (R Z5604 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u106 Z2379 106),Z6542,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3331,(R Z7763 u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3589,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z916 u90 90),Z4965,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1770,(R Z5821 u112 112),Z1770,Z1770⟩,⟨Z2693,Z6829,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z351 4),Z3806,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1114,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1114,Z1114⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨(R u53 Z2809 53),(R Z7079 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4370 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1279 121),(R (R Z5442 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6350,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3098,Z7411,Z3098,Z3098⟩⟩,⟨⟨Z715,(R Z4780 u78 78),Z715,Z715⟩,⟨Z1498,(R (R Z5629 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2413,Z6594,Z2413,Z2413⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3451,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z745,(R (R (R Z4833 u32 32) u78 78) u96 96),Z745,Z745⟩,⟨Z1553,(R (R Z5649 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2476 u40 40),(R Z6692 u111 111),(R Z2476 u40 40),(R Z2476 u40 40)⟩⟩,⟨⟨(R u65 Z212 65),Z3672,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z978 4),Z5008,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z5958,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z6902,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3878,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1154,(R Z5293 u112 112),Z1154,Z1154⟩,⟨(R (R u104 Z2078 104) u112 112),Z6206,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R Z2882 u40 40),(R Z7185 u111 111),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z639,(R (R Z4454 u32 32) u96 96),Z639,Z639⟩,⟨Z1368,(R (R Z5519 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2295,Z6418,Z2295,Z2295⟩,⟨Z3183,(R Z7458 u111 111),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z783 u32 32),(R (R Z4869 u78 78) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1594,Z5722,Z1594,Z1594⟩,⟨(R Z2608 u122 122),Z6754,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z279 u78 78),Z3730,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u68 Z1015 68),Z5045,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R Z6018 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z6937,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z515,(R Z4016 u78 78),Z515,Z515⟩,⟨Z1180,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2125 121),Z6260,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R Z7262 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z658,Z4612,Z658,Z658⟩,⟨(R Z1415 u32 32),(R (R Z5589 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2350,Z6486,Z2350,Z2350⟩,⟨(R u64 Z3266 64),(R Z7602 u111 111),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z873,(R Z4894 u78 78),Z873,Z873⟩,⟨(R u65 Z1703 65),Z5795,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z6785,Z2667,Z2667⟩⟩,⟨⟨Z327,Z3780,Z327,Z327⟩,⟨Z1070,(R (R Z5123 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z1948 u40 40),Z6070,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2781 117),Z7056,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4226 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1230 u96 96),(R (R Z5401 u90 90) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,Z6312,Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z7357,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z676,(R (R (R Z4738 u32 32) u78 78) u96 96),Z676,Z676⟩,⟨Z1472,(R (R Z5617 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R Z2398 u78 78) u112 112),Z6554,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3351,(R Z7843 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3595,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z938,Z4976,Z938,Z938⟩,⟨Z1789,Z5836,Z1789,Z1789⟩,⟨Z2701,(R Z6836 u111 111),Z2701,Z2701⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3827,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1123,(R (R Z5222 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z2001 u40 40),Z6134,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2819 53),Z7118,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4424 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1300,Z5478,Z1300,Z1300⟩,⟨(R (R Z2241 u111 111) u123 123),Z6366,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3102 u122 122) u123 123),Z7423,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨Z719,(R (R Z4794 u78 78) u90 90),Z719,Z719⟩,⟨Z1506,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1506,Z1506⟩,⟨Z2417,(R Z6618 u111 111),Z2417,Z2417⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z754 u111 111),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1567,(R Z5673 u112 112),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6716,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3679,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z986 4),Z5023,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z5972,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),Z6908,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1158,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1158,Z1158⟩,⟨(R (R u104 Z2082 104) u112 112),(R Z6224 u111 111),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u104 Z2901 104),Z7193,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z645,(R (R Z4462 u32 32) u96 96),Z645,Z645⟩,⟨Z1375,Z5541,Z1375,Z1375⟩,⟨Z2318,(R Z6438 u111 111),Z2318,Z2318⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7483 u111 111),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3533,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4877 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1598,Z5728,Z1598,Z1598⟩,⟨Z2613,Z6764,Z2613,Z2613⟩⟩,⟨⟨Z291,Z3737,Z291,Z291⟩,⟨(R u53 Z1032 53),(R (R Z5081 u90 90) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),Z6034,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,(R Z6989 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z526,(R Z4028 u78 78),Z526,Z526⟩,⟨(R Z1203 u32 32),(R (R (R Z5351 u32 32) u90 90) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2164 106),Z6278,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2942 121),Z7296,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z662,Z4648,Z662,Z662⟩,⟨Z1429,(R (R Z5593 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2357,Z6506,Z2357,Z2357⟩,⟨(R u64 Z3272 64),(R Z7657 u111 111),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3575,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z888,(R (R Z4908 u32 32) u96 96),Z888,Z888⟩,⟨Z1735,(R Z5800 u112 112),Z1735,Z1735⟩,⟨Z2671,(R Z6790 u111 111),Z2671,Z2671⟩⟩,⟨⟨Z332,Z3789,Z332,Z332⟩,⟨Z1097,Z5157,Z1097,Z1097⟩,⟨Z1959,Z6086,Z1959,Z1959⟩,⟨(R u117 Z2785 117),Z7064,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4252,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1235,Z5430,Z1235,Z1235⟩,⟨Z2204,Z6322,Z2204,Z2204⟩,⟨(R u57 Z3014 57),(R Z7367 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z707,(R Z4750 u78 78),Z707,Z707⟩,⟨Z1476,(R (R Z5621 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2405,Z6562,Z2405,Z2405⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3620,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z950,(R (R Z4980 u32 32) u96 96),Z950,Z950⟩,⟨Z1802,(R Z5840 u112 112),Z1802,Z1802⟩,⟨Z2709,(R Z6845 u111 111),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z377 68),Z3837,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1127,(R (R Z5236 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u104 Z2010 104),Z6154,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2833 117),Z7128,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z599,(R (R Z4438 u32 32) u96 96),Z599,Z599⟩,⟨Z1311,Z5494,Z1311,Z1311⟩,⟨(R Z2264 u42 42),Z6384,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7434,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z723,(R (R Z4806 u78 78) u112 112),Z723,Z723⟩,⟨Z1510,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1510,Z1510⟩,⟨Z2421,Z6638,Z2421,Z2421⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z762,(R Z4844 u78 78),Z762,Z762⟩,⟨Z1571,(R Z5691 u112 112),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6736,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z249,Z3684,Z249,Z249⟩,⟨(R u68 Z999 68),Z5032,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5986,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2739 117),Z6920,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z452,Z3886,Z452,Z452⟩,⟨Z1164,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1164,Z1164⟩,⟨(R u57 Z2100 57),Z6238,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2917 57),Z7228,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4467 u32 32) u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1390 u123 123),(R Z5571 u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2328,Z6454,Z2328,Z2328⟩,⟨(R u64 Z3221 64),Z7518,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3543,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u1 Z814 1),(R (R Z4884 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1602 u96 96),(R Z5734 u112 112),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2639,Z6770,Z2639,Z2639⟩⟩,⟨⟨Z303,Z3749,Z303,Z303⟩,⟨(R u117 Z1056 117),(R Z5108 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z6044,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),Z7005,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z538,(R Z4039 u78 78),Z538,Z538⟩,⟨Z1209,(R Z5382 u90 90),Z1209,Z1209⟩,⟨(R u106 Z2175 106),Z6286,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2948 57),Z7303,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z666,(R Z4672 u112 112),Z666,Z666⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5597 u32 32) u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2364,(R Z6524 u111 111),Z2364,Z2364⟩,⟨(R u64 Z3281 64),(R Z7715 u111 111),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3583,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z911 u90 90),(R Z4946 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u106 Z1752 106),Z5809,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2689,Z6808,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z339 4),Z3799,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1102,Z5171,Z1102,Z1102⟩,⟨(R u104 Z1965 104),Z6102,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2789 117),Z7071,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4318 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z6336,Z2215,Z2215⟩,⟨(R u64 Z3070 64),Z7400,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z711,(R Z4759 u78 78),Z711,Z711⟩,⟨Z1487,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1487,Z1487⟩,⟨Z2409,Z6582,Z2409,Z2409⟩,Z3375⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,⟨Z964,(R (R Z4986 u32 32) u96 96),Z964,Z964⟩,⟨Z1813,(R Z5845 u112 112),Z1813,Z1813⟩,⟨Z2715,(R Z6878 u111 111),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1134,(R (R Z5242 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z2029 u111 111),Z6174,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2843 117),(R Z7142 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z615,(R (R (R Z4442 u32 32) u96 96) u112 112),Z615,Z615⟩,⟨Z1344,(R (R Z5510 u32 32) u96 96),Z1344,Z1344⟩,⟨(R Z2268 u42 42),Z6402,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7441 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z732,(R Z4820 u78 78),Z732,Z732⟩,⟨Z1520,(R (R Z5641 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2458,Z6646,Z2458,Z2458⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3443,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z739,(R (R (R Z4830 u32 32) u78 78) u96 96),Z739,Z739⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5646 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2467,Z6682,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z206 65),Z3649,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z970,Z5003,Z970,Z970⟩,⟨Z1818,Z5854,Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z6897,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1150,(R Z5261 u112 112),Z1150,Z1150⟩,⟨(R u104 Z2068 104),Z6190,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2848 117),Z7178,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z623,(R (R Z4450 u32 32) u96 96),Z623,Z623⟩,⟨Z1363,(R (R Z5516 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u106 Z2282 106),Z6412,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 Z3171 64),(R Z7450 u111 111),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z780,(R (R Z4852 u78 78) u112 112),Z780,Z780⟩,⟨Z1591,Z5719,Z1591,Z1591⟩,⟨Z2585,(R Z6745 u111 111),Z2585,Z2585⟩⟩,⟨⟨Z270,Z3726,Z270,Z270⟩,⟨(R u68 Z1010 68),(R Z5041 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z6010,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),Z6934,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z493,(R (R (R Z3998 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨Z1177,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6254,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2926 57),(R Z7254 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z655,(R Z4596 u112 112),Z655,Z655⟩,⟨Z1396,Z5585,Z1396,Z1396⟩,⟨Z2346,Z6478,Z2346,Z2346⟩,⟨(R (R Z3261 u111 111) u128 128),Z7593,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z854 65),(R Z4890 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5752,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u123 123),Z6782,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z315,Z3775,Z315,Z315⟩,⟨(R u117 Z1065 117),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,Z6058,Z1942,Z1942⟩,⟨(R u53 Z2762 53),Z7049,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z545,(R (R Z4140 u32 32) u96 96),Z545,Z545⟩,⟨Z1221,(R Z5396 u90 90),Z1221,Z1221⟩,⟨(R (R u106 Z2186 106) u122 122),Z6304,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3000 57),Z7349,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨Z1469,(R (R Z5605 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u106 Z2380 106),Z6544,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3337,Z7772,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3591,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z917,(R (R Z4966 u32 32) u96 96),Z917,Z917⟩,⟨Z1782,(R Z5822 u112 112),Z1782,Z1782⟩,⟨Z2694,Z6830,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z361 68),Z3808,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1115,(R (R Z5209 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z7097,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4372 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1280 121),(R Z5457 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6354,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7413,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z716,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z716,Z716⟩,⟨Z1499,(R (R Z5630 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2414,Z6602,Z2414,Z2414⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3455,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z748,(R (R (R Z4834 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨Z1564,(R (R Z5650 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2507,Z6694,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z213 65),Z3674,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z980 4),Z5011,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z5962,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z6905,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1155,(R Z5296 u112 112),Z1155,Z1155⟩,⟨(R u104 Z2079 104),Z6214,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u104 Z2891 104),Z7190,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z640,(R (R Z4456 u32 32) u96 96),Z640,Z640⟩,⟨Z1370,(R (R Z5520 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2299,Z6422,Z2299,Z2299⟩,⟨Z3204,(R Z7471 u111 111),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3527,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z784 u32 32),(R Z4870 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1595,Z5723,Z1595,Z1595⟩,⟨Z2609,Z6755,Z2609,Z2609⟩⟩,⟨⟨(R Z280 u78 78),Z3732,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u68 Z1016 68),Z5055,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R Z6020 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),Z6942,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z517,(R (R Z4024 u78 78) u112 112),Z517,Z517⟩,⟨Z1181,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2126 121),Z6262,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),(R Z7287 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z659,Z4620,Z659,Z659⟩,⟨Z1418,(R (R Z5590 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2351,Z6494,Z2351,Z2351⟩,⟨(R u64 Z3267 64),Z7641,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z882,(R Z4895 u78 78),Z882,Z882⟩,⟨Z1712,(R Z5796 u112 112),Z1712,Z1712⟩,⟨Z2668,Z6786,Z2668,Z2668⟩⟩,⟨⟨Z328,Z3784,Z328,Z328⟩,⟨Z1076,(R (R Z5124 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1949,Z6074,Z1949,Z1949⟩,⟨(R u117 Z2782 117),Z7057,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4228 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1232 u96 96),(R (R Z5402 u90 90) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2194,Z6314,Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z7358,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z677,(R Z4743 u78 78),Z677,Z677⟩,⟨Z1473,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1473,Z1473⟩,⟨Z2402,Z6556,Z2402,Z2402⟩,⟨Z3352,(R Z7849 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3596,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z940,Z4977,Z940,Z940⟩,⟨Z1790,Z5837,Z1790,Z1790⟩,⟨Z2703,Z6839,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z371 68),Z3830,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1124,(R Z5228 u112 112),Z1124,Z1124⟩,⟨Z2003,Z6138,Z2003,Z2003⟩,⟨(R u53 Z2820 53),Z7119,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4434 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1302,(R Z5481 u112 112),Z1302,Z1302⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨(R (R Z3104 u122 122) u128 128),Z7424,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z720,(R (R Z4795 u78 78) u90 90),Z720,Z720⟩,⟨Z1507,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1507,Z1507⟩,⟨Z2418,(R Z6620 u111 111),Z2418,Z2418⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z755 u111 111),(R Z4841 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1568,(R Z5680 u112 112),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6727,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z225,Z3680,Z225,Z225⟩,⟨(R u4 Z987 4),Z5028,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5974,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2736 53),Z6913,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨Z1160,(R (R Z5320 u90 90) u112 112),Z1160,Z1160⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R u104 Z2904 104),Z7197,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4464 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1379,(R Z5552 u112 112),Z1379,Z1379⟩,⟨Z2319,(R Z6440 u111 111),Z2319,Z2319⟩,⟨(R Z3208 u128 128),Z7484,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3534,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4881 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1599,Z5730,Z1599,Z1599⟩,⟨Z2623,Z6767,Z2623,Z2623⟩⟩,⟨⟨Z297,Z3738,Z297,Z297⟩,⟨(R u53 Z1038 53),(R (R Z5089 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z6038,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z6992,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z531,(R Z4031 u78 78),Z531,Z531⟩,⟨Z1205,(R (R Z5366 u90 90) u112 112),Z1205,Z1205⟩,⟨(R u106 Z2166 106),Z6280,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2943 121),Z7297,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z663,(R Z4654 u112 112),Z663,Z663⟩,⟨Z1430,(R (R Z5594 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2358,Z6514,Z2358,Z2358⟩,⟨(R u64 Z3275 64),(R Z7682 u111 111),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3577,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z890,Z4913,Z890,Z890⟩,⟨(R Z1736 u42 42),(R Z5801 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2674,Z6796,Z2674,Z2674⟩⟩,⟨⟨Z333,Z3791,Z333,Z333⟩,⟨Z1098,(R Z5158 u112 112),Z1098,Z1098⟩,⟨(R u104 Z1961 104),(R Z6090 u111 111),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2786 117),(R Z7065 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u57 Z1239 57),(R (R Z5431 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6330,Z2207,Z2207⟩,⟨(R u57 Z3015 57),(R Z7392 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z708,(R (R Z4752 u78 78) u90 90),Z708,Z708⟩,⟨Z1479,(R (R Z5622 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2406,Z6564,Z2406,Z2406⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3632,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z954,(R (R Z4982 u32 32) u96 96),Z954,Z954⟩,⟨Z1803,(R Z5841 u112 112),Z1803,Z1803⟩,⟨Z2710,Z6852,Z2710,Z2710⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3840,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1128,(R (R Z5238 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u104 Z2013 104),(R Z6158 u111 111),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2834 117),Z7133,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z602,(R (R Z4439 u32 32) u96 96),Z602,Z602⟩,⟨Z1313,Z5496,Z1313,Z1313⟩,⟨(R Z2265 u42 42),Z6386,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7435,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z724,(R Z4811 u78 78),Z724,Z724⟩,⟨Z1517,(R (R Z5638 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2423,Z6640,Z2423,Z2423⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z765,(R Z4846 u78 78),Z765,Z765⟩,⟨Z1572,(R Z5692 u112 112),Z1572,Z1572⟩,⟨Z2560,Z6737,Z2560,Z2560⟩⟩,⟨⟨Z250,Z3686,Z250,Z250⟩,⟨(R u68 Z1002 68),Z5033,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z5990,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z6922,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z461,(R Z3984 u78 78),Z461,Z461⟩,⟨Z1169,(R Z5329 u90 90),Z1169,Z1169⟩,⟨(R u57 Z2102 57),Z6242,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2918 57),Z7243,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4468 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1391 u123 123),Z5572,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2330,Z6462,Z2330,Z2330⟩,⟨Z3237,Z7535,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨(R u65 Z840 65),(R (R Z4885 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),(R Z5736 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2646,Z6774,Z2646,Z2646⟩⟩,⟨⟨Z304,Z3754,Z304,Z304⟩,⟨(R u117 Z1058 117),(R (R Z5115 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z6046,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R Z7006 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z540,(R (R Z4070 u32 32) u96 96),Z540,Z540⟩,⟨Z1211,(R (R Z5383 u90 90) u112 112),Z1211,Z1211⟩,⟨(R u106 Z2177 106),Z6294,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2950 57),(R Z7304 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z667,Z4674,Z667,Z667⟩,⟨(R Z1445 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2368,Z6526,Z2368,Z2368⟩,⟨Z3319,(R Z7727 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3585,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z913,(R Z4948 u90 90),Z913,Z913⟩,⟨(R u106 Z1755 106),Z5816,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2690,Z6814,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z340 4),Z3800,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1108,(R Z5176 u112 112),Z1108,Z1108⟩,⟨(R u104 Z1966 104),Z6106,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2806,Z7072,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z574 68),(R Z4344 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1274 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,(R Z6338 u111 111),Z2219,Z2219⟩,⟨(R u64 Z3071 64),Z7401,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z712,(R Z4763 u78 78),Z712,Z712⟩,⟨Z1495,(R (R Z5626 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2410,Z6586,Z2410,Z2410⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3642,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z966,(R (R Z4987 u32 32) u96 96),Z966,Z966⟩,⟨Z1814,(R Z5847 u112 112),Z1814,Z1814⟩,⟨Z2716,Z6884,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1135,(R (R Z5243 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u104 Z2059 104),Z6178,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2844 117),(R Z7167 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z619,(R (R (R Z4443 u32 32) u96 96) u112 112),Z619,Z619⟩,⟨Z1346,(R (R Z5512 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u106 Z2270 106),Z6404,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7444,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z733,(R Z4825 u78 78),Z733,Z733⟩,⟨Z1535,(R (R Z5642 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u64 Z2460 64),Z6674,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3445,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z742,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z742,Z742⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5647 u32 32) u96 96),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u64 Z2470 64),(R Z6689 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3651,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z973 4),Z5004,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z5861,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z6898 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3876,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1151,Z5267,Z1151,Z1151⟩,⟨(R u104 Z2072 104),Z6194,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2859,Z7179,Z2859,Z2859⟩⟩,⟨⟨Z637,(R (R Z4452 u32 32) u96 96),Z637,Z637⟩,⟨Z1364,(R (R Z5517 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u106 Z2284 106),Z6414,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 Z3173 64),Z7451,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z781 u32 32),(R Z4858 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1592,Z5720,Z1592,Z1592⟩,⟨Z2602,Z6748,Z2602,Z2602⟩⟩,⟨⟨(R Z275 u78 78),Z3727,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u68 Z1012 68),Z5042,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z6935,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z512,(R (R (R Z3999 u32 32) u78 78) u96 96),Z512,Z512⟩,⟨Z1178,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1178,Z1178⟩,⟨(R u121 Z2121 121),Z6256,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),Z7260,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z656,Z4600,Z656,Z656⟩,⟨Z1397,Z5586,Z1397,Z1397⟩,⟨(R Z2347 u111 111),(R Z6482 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7594 u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z859,(R Z4891 u78 78),Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5789 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2665 u123 123),Z6783,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z321,Z3776,Z321,Z321⟩,⟨(R u117 Z1067 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u40 40),Z6062,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2763 53),(R Z7050 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,(R (R Z4202 u32 32) u96 96),Z546,Z546⟩,⟨Z1224,(R (R Z5397 u90 90) u112 112),Z1224,Z1224⟩,⟨(R (R u106 Z2187 106) u122 122),Z6306,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3002 57),(R Z7350 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z672,(R (R Z4735 u78 78) u90 90),Z672,Z672⟩,⟨Z1470,(R (R Z5606 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨Z3339,Z7792,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3593,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z926,Z4973,Z926,Z926⟩,⟨Z1787,Z5823,Z1787,Z1787⟩,⟨Z2697,Z6834,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z365 68),Z3809,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1116,(R Z5215 u112 112),Z1116,Z1116⟩,⟨Z1995,Z6126,Z1995,Z1995⟩,⟨(R u53 Z2817 53),Z7108,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4416,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1282 u90 90),(R Z5474 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2239 u123 123),Z6358,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7419,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z717,(R (R Z4790 u78 78) u90 90),Z717,Z717⟩,⟨Z1500,(R (R Z5631 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2415,Z6610,Z2415,Z2415⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3456,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z752,(R (R (R Z4835 u32 32) u78 78) u96 96),Z752,Z752⟩,⟨Z1565,(R (R Z5651 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6702 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3675,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z982 4),Z5021,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z5966,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z6906,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1156,(R Z5297 u112 112),Z1156,Z1156⟩,⟨(R (R u104 Z2080 104) u112 112),Z6218,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u104 Z2895 104),Z7191,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z641,(R (R Z4458 u32 32) u96 96),Z641,Z641⟩,⟨Z1372,(R Z5535 u112 112),Z1372,Z1372⟩,⟨Z2306,Z6430,Z2306,Z2306⟩,⟨(R (R Z3205 u122 122) u128 128),Z7479,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3530,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4875 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1596,Z5724,Z1596,Z1596⟩,⟨(R Z2610 u122 122),Z6760,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z281,Z3733,Z281,Z281⟩,⟨Z1023,(R (R Z5060 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u117 Z1900 117),Z6022,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),(R Z6943 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z523,(R Z4026 u78 78),Z523,Z523⟩,⟨Z1182,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6266,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),Z7293,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z660,(R Z4624 u112 112),Z660,Z660⟩,⟨(R Z1419 u32 32),(R (R (R Z5591 u32 32) u96 96) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2352,Z6498,Z2352,Z2352⟩,⟨(R u64 Z3269 64),(R Z7649 u111 111),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3569,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z885,(R Z4898 u78 78),Z885,Z885⟩,⟨Z1724,(R Z5797 u112 112),Z1724,Z1724⟩,⟨Z2669,Z6788,Z2669,Z2669⟩⟩,⟨⟨Z329,Z3786,Z329,Z329⟩,⟨Z1088,(R (R Z5125 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u104 Z1952 104),Z6082,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2783 117),Z7058,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4236,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1233 u96 96),(R (R Z5418 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2196,Z6316,Z2196,Z2196⟩,⟨(R u57 Z3012 57),(R Z7359 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z705,(R (R Z4744 u78 78) u112 112),Z705,Z705⟩,⟨Z1474,(R (R Z5619 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2403,(R Z6557 u111 111),Z2403,Z2403⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3611,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z941,Z4978,Z941,Z941⟩,⟨Z1796,(R Z5838 u112 112),Z1796,Z1796⟩,⟨Z2705,Z6843,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1125,Z5232,Z1125,Z1125⟩,⟨(R u104 Z2004 104),Z6142,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2821 53),Z7124,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4436 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1305,(R Z5488 u112 112),Z1305,Z1305⟩,⟨Z2248,Z6374,Z2248,Z2248⟩,⟨Z3105,Z7430,Z3105,Z3105⟩⟩,⟨⟨Z721,(R (R Z4796 u78 78) u90 90),Z721,Z721⟩,⟨Z1508,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1508,Z1508⟩,⟨Z2419,Z6622,Z2419,Z2419⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z756 u111 111),(R (R Z4842 u78 78) u112 112),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1569,Z5685,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6732,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3682,Z228,Z228⟩,⟨(R u4 Z989 4),(R Z5029 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z5978,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z6914 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,⟨Z1161,(R Z5324 u90 90),Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z6234,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2907 u128 128),Z7198,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4465 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1384,(R Z5559 u112 112),Z1384,Z1384⟩,⟨Z2320,Z6442,Z2320,Z2320⟩,⟨Z3211,(R Z7486 u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4882 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1600 u96 96),Z5731,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2634,Z6768,Z2634,Z2634⟩⟩,⟨⟨Z301,Z3739,Z301,Z301⟩,⟨(R u53 Z1043 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1909 117),Z6040,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R Z6998 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z532,(R Z4032 u78 78),Z532,Z532⟩,⟨(R Z1207 u32 32),(R Z5369 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2169 106),(R Z6282 u111 111),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2944 121),Z7298,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z664,(R Z4656 u112 112),Z664,Z664⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5595 u32 32) u96 96),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2362,Z6518,Z2362,Z2362⟩,⟨(R u64 Z3276 64),Z7700,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3579,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z897,(R (R Z4924 u32 32) u96 96),Z897,Z897⟩,⟨Z1744,Z5802,Z1744,Z1744⟩,⟨Z2677,Z6802,Z2677,Z2677⟩⟩,⟨⟨Z334,Z3792,Z334,Z334⟩,⟨Z1100,Z5164,Z1100,Z1100⟩,⟨(R u104 Z1963 104),(R Z6092 u111 111),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2787 117),Z7068,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u57 Z1242 57),(R (R Z5432 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6332,Z2210,Z2210⟩,⟨Z3052,Z7398,Z3052,Z3052⟩⟩,⟨⟨Z709,(R Z4754 u78 78),Z709,Z709⟩,⟨Z1481,(R (R Z5623 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2407,Z6570,Z2407,Z2407⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3633,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z956,(R (R Z4983 u32 32) u96 96),Z956,Z956⟩,⟨Z1805,(R Z5842 u112 112),Z1805,Z1805⟩,⟨Z2713,(R Z6853 u111 111),Z2713,Z2713⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3854,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1129,(R (R Z5239 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2016,Z6162,Z2016,Z2016⟩,⟨(R u117 Z2835 117),(R Z7134 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z603,(R (R Z4440 u32 32) u96 96),Z603,Z603⟩,⟨Z1314,Z5500,Z1314,Z1314⟩,⟨(R Z2266 u42 42),(R Z6390 u111 111),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7439,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z725,(R (R (R Z4813 u32 32) u78 78) u96 96),Z725,Z725⟩,⟨Z1518,(R (R Z5639 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2455,(R Z6642 u111 111),Z2455,Z2455⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z771,(R Z4847 u78 78),Z771,Z771⟩,⟨Z1573,Z5706,Z1573,Z1573⟩,⟨Z2576,Z6738,Z2576,Z2576⟩⟩,⟨⟨Z251,Z3719,Z251,Z251⟩,⟨(R u68 Z1004 68),Z5034,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z5994,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),Z6923,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z3988 u78 78) u90 90),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1172,(R Z5339 u90 90),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6245,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2920 57),(R Z7245 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z651,Z4520,Z651,Z651⟩,⟨(R Z1392 u123 123),Z5576,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2342 u111 111),Z6466,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z7536 u111 111),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3546,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z843 65),(R (R Z4886 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u96 96),(R Z5737 u112 112),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2658,Z6775,Z2658,Z2658⟩⟩,⟨⟨Z306,Z3756,Z306,Z306⟩,⟨(R u117 Z1059 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),Z6050,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),(R Z7031 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z541,(R (R Z4072 u32 32) u96 96),Z541,Z541⟩,⟨Z1212,(R Z5389 u90 90),Z1212,Z1212⟩,⟨(R u106 Z2180 106),Z6296,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2951 57),Z7339,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z668,Z4676,Z668,Z668⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2370 u42 42),Z6534,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3323,(R Z7738 u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3586,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z914 u90 90),(R (R Z4953 u32 32) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1761,(R Z5817 u112 112),Z1761,Z1761⟩,⟨Z2691,Z6819,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z345 4),Z3801,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1110,(R Z5177 u112 112),Z1110,Z1110⟩,⟨Z1968,Z6110,Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z7073,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4364,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1276 121),(R (R Z5440 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,(R Z6340 u111 111),Z2224,Z2224⟩,⟨Z3072,Z7407,Z3072,Z3072⟩⟩,⟨⟨Z713,(R (R (R Z4771 u32 32) u78 78) u96 96),Z713,Z713⟩,⟨Z1496,(R (R Z5627 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2411,(R Z6590 u111 111),Z2411,Z2411⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3644,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z967,(R (R Z4988 u32 32) u96 96),Z967,Z967⟩,⟨Z1815,(R Z5848 u112 112),Z1815,Z1815⟩,⟨Z2717,Z6885,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1137,(R (R Z5244 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u104 Z2060 104),Z6182,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u117 Z2845 117),Z7173,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z620,(R (R (R Z4444 u32 32) u96 96) u112 112),Z620,Z620⟩,⟨Z1347,(R (R Z5513 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u106 Z2271 106),Z6406,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7445,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z734,(R (R (R Z4826 u32 32) u78 78) u96 96),Z734,Z734⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5643 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2461,Z6676,Z2461,Z2461⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z743,(R (R (R Z4832 u32 32) u78 78) u96 96),Z743,Z743⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5648 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u64 Z2473 64),(R Z6690 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3671,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z976 4),(R Z5005 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5954,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6901,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3877,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1153,(R Z5278 u112 112),Z1153,Z1153⟩,⟨(R (R u104 Z2077 104) u112 112),Z6202,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R u64 Z2877 64),Z7184,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z638,(R (R Z4453 u32 32) u96 96),Z638,Z638⟩,⟨Z1367,(R (R Z5518 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2293 u112 112),Z6416,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u64 Z3174 64),Z7457,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z782 u32 32),(R Z4868 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1593,Z5721,Z1593,Z1593⟩,⟨(R Z2607 u122 122),Z6749,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z276 u78 78),Z3729,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u68 Z1013 68),Z5044,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z6016,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z6936,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z514,(R (R (R Z4000 u32 32) u78 78) u96 96),Z514,Z514⟩,⟨Z1179,(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),Z1179,Z1179⟩,⟨(R u121 Z2123 121),Z6258,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z7261,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z657,Z4604,Z657,Z657⟩,⟨Z1398,(R (R Z5587 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2348,(R Z6484 u111 111),Z2348,Z2348⟩,⟨(R u64 Z3265 64),Z7600,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3564,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z864,(R Z4892 u78 78),Z864,Z864⟩,⟨(R u65 Z1700 65),Z5794,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6784,Z2666,Z2666⟩⟩,⟨⟨Z322,Z3778,Z322,Z322⟩,⟨(R u117 Z1069 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1947 u40 40),Z6066,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2780 117),Z7053,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4204 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1229 u96 96),(R (R Z5398 u90 90) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6310,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3003 57),Z7353,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z675,(R Z4737 u78 78),Z675,Z675⟩,⟨Z1471,(R (R Z5607 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u106 Z2391 106),Z6553,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3341,(R Z7812 u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3594,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z935,Z4975,Z935,Z935⟩,⟨Z1788,Z5826,Z1788,Z1788⟩,⟨Z2699,Z6835,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z366 68),Z3823,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1119,Z5217,Z1119,Z1119⟩,⟨(R Z1998 u40 40),Z6130,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2818 53),Z7114,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4422 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1299,Z5476,Z1299,Z1299⟩,⟨(R (R Z2240 u111 111) u123 123),Z6362,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7420 u111 111),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z718,(R (R Z4793 u78 78) u90 90),Z718,Z718⟩,⟨Z1505,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1505,Z1505⟩,⟨Z2416,Z6614,Z2416,Z2416⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z753 u111 111),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1566,(R (R Z5652 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6713,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3677,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z984 4),(R Z5022 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z5970,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z6907,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1157,Z5311,Z1157,Z1157⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6222 u111 111),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u104 Z2897 104),Z7192,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z644,(R (R Z4460 u32 32) u96 96),Z644,Z644⟩,⟨Z1373,Z5540,Z1373,Z1373⟩,⟨Z2316,Z6434,Z2316,Z2316⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7480 u111 111),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3531,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z4876 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1597,(R Z5725 u112 112),Z1597,Z1597⟩,⟨(R Z2611 u122 122),(R Z6761 u111 111),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z289,Z3735,Z289,Z289⟩,⟨(R u53 Z1027 53),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z6030,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6983,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z525,(R Z4027 u78 78),Z525,Z525⟩,⟨Z1186,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1186,Z1186⟩,⟨(R u106 Z2163 106),Z6274,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2941 121),Z7295,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z661,Z4644,Z661,Z661⟩,⟨(R Z1420 u32 32),(R (R Z5592 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2356,Z6502,Z2356,Z2356⟩,⟨(R u64 Z3270 64),Z7655,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3574,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z887,Z4907,Z887,Z887⟩,⟨(R Z1734 u42 42),(R Z5798 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2670,Z6789,Z2670,Z2670⟩⟩,⟨⟨Z330,Z3787,Z330,Z330⟩,⟨Z1093,(R (R Z5126 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u104 Z1954 104),Z6084,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2784 117),Z7059,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4248,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1234 u96 96),(R Z5424 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2198,Z6318,Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z7366,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z706,(R Z4745 u78 78),Z706,Z706⟩,⟨Z1475,(R (R Z5620 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2404,(R Z6558 u111 111),Z2404,Z2404⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3613,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z942,(R (R Z4979 u32 32) u96 96),Z942,Z942⟩,⟨Z1797,(R Z5839 u112 112),Z1797,Z1797⟩,⟨Z2706,Z6844,Z2706,Z2706⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3835,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1126,(R (R Z5235 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u104 Z2007 104),Z6150,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2822 53),(R Z7125 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z595,(R (R Z4437 u32 32) u96 96),Z595,Z595⟩,⟨Z1310,(R Z5493 u112 112),Z1310,Z1310⟩,⟨(R Z2263 u42 42),Z6382,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7431 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z722,(R (R (R Z4800 u32 32) u78 78) u96 96),Z722,Z722⟩,⟨Z1509,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1509,Z1509⟩,⟨Z2420,Z6634,Z2420,Z2420⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R Z4843 u78 78),Z758,Z758⟩,⟨Z1570,(R Z5687 u112 112),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6733,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z248,Z3683,Z248,Z248⟩,⟨(R u4 Z990 4),Z5030,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z5982,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z6917,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z446,Z3885,Z446,Z446⟩,⟨Z1163,(R Z5326 u90 90),Z1163,Z1163⟩,⟨(R u57 Z2097 57),Z6236,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2916 57),(R Z7199 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4466 u32 32) u96 96),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1389 u123 123),Z5565,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2321,Z6450,Z2321,Z2321⟩,⟨(R u64 Z3219 64),Z7502,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3542,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4883 u78 78) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1601 u96 96),(R Z5733 u112 112),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2635,Z6769,Z2635,Z2635⟩⟩,⟨⟨Z302,Z3741,Z302,Z302⟩,⟨(R u117 Z1053 117),Z5107,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),Z6042,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2756 53),Z7004,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z535,(R Z4035 u78 78),Z535,Z535⟩,⟨(R Z1208 u32 32),(R Z5371 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2173 106),(R Z6284 u111 111),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7302,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z665,(R Z4668 u112 112),Z665,Z665⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5596 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2363,(R Z6522 u111 111),Z2363,Z2363⟩,⟨(R u64 Z3278 64),(R Z7702 u111 111),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3581,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z903,(R (R (R Z4939 u32 32) u90 90) u96 96),Z903,Z903⟩,⟨(R u106 Z1749 106),Z5804,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2680,(R Z6803 u111 111),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z335 4),Z3793,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1101,(R Z5165 u112 112),Z1101,Z1101⟩,⟨(R u104 Z1964 104),Z6094,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2788 117),Z7070,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4286 u90 90) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z1245 57),(R (R Z5435 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2212,Z6334,Z2212,Z2212⟩,⟨(R u64 Z3069 64),Z7399,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z710,(R (R (R Z4755 u32 32) u78 78) u96 96),Z710,Z710⟩,⟨Z1485,(R (R Z5624 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2408,Z6574,Z2408,Z2408⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3637,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z961,(R (R (R Z4984 u32 32) u96 96) u112 112),Z961,Z961⟩,⟨Z1808,(R Z5843 u112 112),Z1808,Z1808⟩,⟨Z2714,Z6874,Z2714,Z2714⟩⟩,⟨⟨Z387,Z3860,Z387,Z387⟩,⟨Z1132,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1132,Z1132⟩,⟨Z2022,Z6170,Z2022,Z2022⟩,⟨(R u117 Z2836 117),Z7141,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z609,(R (R (R Z4441 u32 32) u96 96) u112 112),Z609,Z609⟩,⟨Z1341,(R (R Z5509 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2267,Z6394,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7440,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z729,(R (R Z4819 u78 78) u112 112),Z729,Z729⟩,⟨Z1519,(R (R Z5640 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u64 Z2457 64),(R Z6644 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z773,(R Z4850 u78 78),Z773,Z773⟩,⟨(R Z1574 u32 32),Z5717,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2581,Z6739,Z2581,Z2581⟩⟩,⟨⟨Z253,Z3721,Z253,Z253⟩,⟨(R u68 Z1006 68),Z5035,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5998,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2742 117),Z6928,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z3994 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1175,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1175,Z1175⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6246,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2921 57),Z7248,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z653,(R Z4528 u112 112),Z653,Z653⟩,⟨(R Z1393 u123 123),Z5582,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2344 u111 111),Z6474,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7561 u111 111),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3547,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z845 65),(R (R Z4887 u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1605,Z5738,Z1605,Z1605⟩,⟨(R Z2660 u123 123),(R Z6776 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z307,Z3762,Z307,Z307⟩,⟨(R u117 Z1062 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,Z6052,Z1919,Z1919⟩,⟨(R u53 Z2760 53),Z7038,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z543,(R Z4127 u90 90),Z543,Z543⟩,⟨Z1215,(R (R Z5390 u90 90) u112 112),Z1215,Z1215⟩,⟨(R (R u106 Z2183 106) u122 122),Z6298,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2953 57),Z7343,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z669,Z4704,Z669,Z669⟩,⟨Z1447,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1447,Z1447⟩,⟨(R Z2374 u42 42),Z6538,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3327,Z7759,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3587,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z915 u90 90),Z4960,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1765,(R Z5819 u112 112),Z1765,Z1765⟩,⟨Z2692,Z6825,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z346 4),Z3803,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1113,Z5191,Z1113,Z1113⟩,⟨Z1970,Z6114,Z1970,Z1970⟩,⟨(R u53 Z2808 53),Z7078,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4368,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1277 121),(R (R Z5441 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6342,Z2230,Z2230⟩,⟨Z3076,(R Z7408 u111 111),Z3076,Z3076⟩⟩,⟨⟨Z714,(R (R Z4777 u78 78) u112 112),Z714,Z714⟩,⟨Z1497,(R (R Z5628 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2412,(R Z6592 u111 111),Z2412,Z2412⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3645,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z968,(R (R Z4989 u32 32) u96 96),Z968,Z968⟩,⟨Z1816,(R Z5852 u112 112),Z1816,Z1816⟩,⟨Z2718,Z6886,Z2718,Z2718⟩⟩,⟨⟨(R u1 Z402 1),Z3873,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1143,(R (R Z5245 u32 32) u96 96),Z1143,Z1143⟩,⟨(R u104 Z2062 104),Z6184,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2846 117),Z7176,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z621,(R (R Z4446 u32 32) u96 96),Z621,Z621⟩,⟨Z1349,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1349,Z1349⟩,⟨(R u106 Z2272 106),Z6408,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3158,Z7448,Z3158,Z3158⟩⟩,⟨⟨Z736,(R (R (R Z4827 u32 32) u78 78) u96 96),Z736,Z736⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5644 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u64 Z2464 64),(R Z6678 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32221 ok32221)
