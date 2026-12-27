import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s30166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 15637749925) (lf 1080990363332509798) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 1135032458745249876) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 87971265249306) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 138550948364346) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461164236816) (lf 15234875406) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523751535) (lf 13959299134) (lf 8523751535) (lf 8523751535))) (node (node (lf 7748434236364146507923) (lf 17046741118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577257623) (lf 139654083887216) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769431) (lf 118753900298302) (lf 66526963769431) (lf 66526963769431)) (lf 8121131093)) (node (node (lf 6375530511) (lf 113258758045774) (lf 6375530511) (lf 6375530511)) (node (lf 12617908384) (lf 9298122885732774887482) (lf 12617908384) (lf 12617908384)) (node (lf 6510338137) (lf 792711603903922190) (lf 6510338137) (lf 6510338137)) (lf 139105000063164))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 113261241024556) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 9371954913417183887446) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 10737926176) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918828891648401540) (lf 11543814188) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 123159127523406) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966672) (lf 1022408385213284378) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 127557308317776) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910037) (lf 1116987274514333740) (lf 1677910037) (lf 1677910037)) (node (lf 2039993) (lf 9371981911925203976236) (lf 2039993) (lf 2039993)) (node (lf 136904298930329) (lf 811102) (lf 136904298930329) (lf 136904298930329)) (lf 8523817079)) (node (node (lf 12013838499) (lf 123154362794068) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1135019264605585484) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709555343520) (lf 118756785979406) (lf 123709555343520) (lf 123709555343520)) (lf 3178761))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 117659421818926) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 9298185957018279116896) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 7674728330355460833316) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 13825515598) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 119861129461846) (lf 12550824099) (lf 12550824099)) (node (lf 5704933397) (lf 1022418281489170468) (lf 5704933397) (lf 5704933397)) (lf 8892402629997261095088)) (node (node (lf 14563877013) (lf 837768495663366196) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 9298140893534214635566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510305357) (lf 9395748876) (lf 6510305357) (lf 6510305357)) (lf 2039929)) (node (node (lf 8412526037914533249156) (lf 1008923973201428566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 9298239989218691383372) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 8560136008302017871892) (lf 128108474179749) (lf 128108474179749)) (lf 3408159))) (node (node (node (lf 1384581) (lf 3375473) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 125356405981236) (lf 34637770711055) (lf 34637770711055)) (node (lf 936862535504150670) (lf 9298276037806919712880) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7315693645) (lf 114361021104176) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 15301640197) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 126458870415456) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 15235153968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2007251)) (node (node (lf 2214813711) (lf 1026922978548154426) (lf 2214813711) (lf 2214813711)) (node (lf 12685058221) (lf 9150611980239078457396) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 675618015739559950) (lf 69825498701911) (lf 69825498701911)) (lf 2056315)) (node (node (lf 8486285992611741450374) (lf 1135026961791287386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 9371954909019137376334) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 720658407912374294) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260721)))) (node (node (node (node (lf 548899) (lf 3293509) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1135039056419192944) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1117024657037197396) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915945) (lf 103364428267546) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 117661435084876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353743) (lf 1022418280415428628) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449927759) (lf 8560181070686570725444) (lf 7449927759) (lf 7449927759))) (node (node (lf 810731505810817156) (lf 810742499852582956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986675349635222) (lf 8264952087519248678956) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426865737) (lf 15235317828) (lf 66526426865737) (lf 66526426865737)) (lf 8389566517)) (node (node (lf 10551960982613844508686) (lf 1026933973664432206) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5033730115) (lf 8486529196882861523002) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 8560117990604973473806) (lf 53332690018337) (lf 53332690018337)) (lf 14093884496544902398014))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 9298167939321234718810) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 10738188320) (lf 909411) (lf 909411))) (node (node (lf 3154239499) (lf 12080021509) (lf 3154239499) (lf 3154239499)) (node (lf 16174686353) (lf 136353267253326) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 1022431474957811738) (lf 5839167571) (lf 5839167571)) (lf 62129454063665)) (node (node (lf 2214797333) (lf 837765197128482862) (lf 2214797333) (lf 2214797333)) (node (lf 16711622837) (lf 837765193840148526) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962432152) (lf 78074720927756) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 8523800663)) (node (node (lf 29140078370853) (lf 126452897726548) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 8412697194487219961932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 82473304375316) (lf 1892579) (lf 1892579)) (lf 3293449))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 126455514972206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 9372026976508780085344) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859787) (lf 118758262374436) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 688135) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 131955757547606) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1022431475628900388) (lf 48933972254741) (lf 48933972254741)) (lf 974965)) (node (node (lf 7969822190145161576596) (lf 981883683739484212) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126003273486450842) (lf 8264979113515059462196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8389353549) (lf 936825694615896076) (lf 8389353549) (lf 8389353549)) (lf 13872496543863466033208)) (node (node (lf 56628003282983) (lf 1035945570965700694) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489772093574) (lf 1080977167783460942) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8707908163813707907236) (lf 7674728321559367811092) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195173))) (node (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 138550545711156) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071970524325265550) (lf 1022399588180606988) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7315497005) (lf 846777889176649784) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 15436128358) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 139653010145376) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 1022435875017654328) (lf 119311441649815) (lf 119311441649815)) (lf 2023635)) (node (node (lf 4228128791) (lf 1144016568860000314) (lf 4228128791) (lf 4228128791)) (node (lf 1135011022429913260) (lf 9372062981116543303732) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523620447) (lf 693632412101591054) (lf 8523620447) (lf 8523620447)) (lf 1007675)) (node (node (lf 7046766631) (lf 1117015860944044039) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 1008923970718318676) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 101165136543766) (lf 62129454243941) (lf 62129454243941)) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 1144050653720461432) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 1144052852273938516) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899593) (lf 972862188216320026) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030849709) (lf 126457528238156) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 81370505003028) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449731119) (lf 118760409858116) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966248267908) (lf 94566926155820) (lf 98966248267908) (lf 98966248267908)) (node (lf 66524279119897) (lf 8264979109117012951084) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297584074776) (lf 16845946950) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16980582645)) (node (node (lf 6509830161) (lf 1080977169327194190) (lf 6509830161) (lf 6509830161)) (node (lf 14161584323) (lf 8043708269816829296716) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 78071634313230) (lf 6510223393) (lf 6510223393)) (lf 140204511772910))) (node (node (node (lf 303109) (lf 3342681) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 136350985551916) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 9371972930014716657754) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007659) (lf 96768029491236) (lf 1007659) (lf 1007659))) (node (node (lf 113811198713999) (lf 12482723845) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959840787) (lf 14630469716) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 16845586458) (lf 6107586579) (lf 6107586579)) (lf 132507192074449)) (node (node (lf 5972959257) (lf 963865986829303854) (lf 5972959257) (lf 5972959257)) (node (lf 16711622809) (lf 8043708253324154880046) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 82472767504396) (lf 6376087579) (lf 6376087579)) (lf 16712130775)) (node (node (lf 88255274414894044227608580) (lf 136347495596039) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 47834058006599) (lf 8855446073854818779212) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 8560027921910960783380) (lf 57731139018789) (lf 57731139018789)) (lf 3260685))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 139649654702126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 9298240002412830916708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1663147) (lf 11140579366) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 14362001415) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 123159932829786) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587207) (lf 16845668388) (lf 48934106587207) (lf 48934106587207)) (lf 974931)) (node (node (lf 120409073868947) (lf 1080962875541815348) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548349) (lf 8265060178308352278580) (lf 1548349) (lf 1548349)) (node (lf 8389304397) (lf 127552744914956) (lf 8389304397) (lf 8389304397)) (lf 136905641238713)) (node (node (lf 11342766243) (lf 1144031962157006934) (lf 11342766243) (lf 11342766243)) (node (lf 5436416071) (lf 8412679181188222074958) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 108861583835156) (lf 57731273252903) (lf 57731273252903)) (lf 3375405))) (node (node (node (lf 7379454317793767374980) (lf 3473779) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 792729753094504590) (lf 12482936890) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62127843434569) (lf 124803965501452) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177901) (lf 12348801080) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 16107233392) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 138553766936676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972895731106496662) (lf 1022435875286089788) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056371)) (node (node (lf 6375858209) (lf 1026932874152804428) (lf 6375858209) (lf 6375858209)) (node (lf 8523341871) (lf 927843783457488954) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451407) (lf 720654012013346830) (lf 69825364451407) (lf 69825364451407)) (lf 2056379)) (node (node (lf 7046832169) (lf 1035953267681312868) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1035947767908483156) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 8560172038198548529174) (lf 66527500738633) (lf 66527500738633)) (lf 3309881)))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 95669054717996) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 9298140915524447191126) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579048063176) (lf 127553684439066) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686383) (lf 139651667968076) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 16845537300) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 13288325190) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429659287) (lf 1008900883457245228) (lf 14429659287) (lf 14429659287)) (node (lf 1515701) (lf 1080958476085788716) (lf 1515701) (lf 1515701)) (node (lf 123709622509721) (lf 1044959922616074328) (lf 123709622509721) (lf 123709622509721)) (lf 16980549813)) (node (node (lf 123156108083344) (lf 117656670355540) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042054213) (lf 1008918473160163404) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709555343520) (lf 891790797853736974) (lf 123709555343520) (lf 123709555343520)) (lf 3195139))) (node (node (node (lf 1351813) (lf 3195229) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 102266258800686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 9372026973210245202010) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 103365099356196) (lf 1941731) (lf 1941731))) (node (node (lf 7600842263877932630150) (lf 13690830853) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170899) (lf 16107044948) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1022435873407041568) (lf 14698569923) (lf 14698569923)) (lf 132507057660081)) (node (node (lf 12416393367) (lf 1116988374025961518) (lf 12416393367) (lf 12416393367)) (node (lf 32439015923739) (lf 1080959575597416494) (lf 32439015923739) (lf 32439015923739)) (node (lf 137453651968154) (lf 90169349013516) (lf 137453651968154) (lf 137453651968154)) (lf 2089207)) (node (node (lf 125906229469349) (lf 138547525812308) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393167559) (lf 8855473095452583051340) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 828743699457835028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277077))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 26941189349391) (lf 12080283700) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967751) (lf 9298240003512342544486) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389533805) (lf 8560136023695180660784) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 15033171973) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 136354072559706) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 1022431475763118118) (lf 52232641372183) (lf 52232641372183)) (lf 111830139851395718072385586)) (node (node (lf 119859250946194) (lf 1144013270325116980) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570810925) (lf 1135006070466052148) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034767) (lf 5682272792713718054926) (lf 53332690034767) (lf 53332690034767)) (lf 1121531563521802424)) (node (node (lf 11745419427) (lf 1026940570868416602) (lf 11745419427) (lf 11745419427)) (node (lf 5973286981) (lf 8486484171881704013902) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 5903651740395191353366) (lf 131407277777095) (lf 131407277777095)) (lf 3359023))) (node (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082833550) (lf 125356808634426) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62127843418129) (lf 1044959917515800588) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484301) (lf 107764756545596) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 16912523388) (lf 12013723795) (lf 12013723795)) (node (lf 12416606359) (lf 138553901154406) (lf 12416606359) (lf 12416606359)) (node (lf 1108003719927611542) (lf 15235252284) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9224480056518695862450)) (node (node (lf 4228079631) (lf 1135019265209892940) (lf 4228079631) (lf 4228079631)) (node (lf 12416589985) (lf 1008908577555513402) (lf 12416589985) (lf 12416589985)) (node (lf 6376054863) (lf 90169483231246) (lf 6376054863) (lf 6376054863)) (lf 139104664527037)) (node (node (lf 12416524455) (lf 1135032459349426276) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 1080987063388209236) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 10067099670) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473723))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 12416589993) (lf 1117019160351539302) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1080990361923141716) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404873) (lf 792718203121172506) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688721) (lf 139650460008506) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573325) (lf 16845488142) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211023) (lf 14496235582) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 17046683655) (lf 1220629) (lf 1220629)) (node (lf 101167016493206) (lf 138555109113976) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526426882121) (lf 138003205521470) (lf 66526426882121) (lf 66526426882121)) (lf 8121131061)) (node (node (lf 6375858199) (lf 963883579015348302) (lf 6375858199) (lf 6375858199)) (node (lf 12349472928) (lf 8855419042361449857082) (lf 12349472928) (lf 12349472928)) (node (lf 6510338129) (lf 8560081961807954444302) (lf 6510338129) (lf 6510338129)) (lf 2089087))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 11543412780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448781) (lf 9298239994716249522262) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052578913616040) (lf 891800693458386976) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1171471) (lf 11543830572) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 125358150811726) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906933904) (lf 124804905025562) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718383) (lf 14496284760) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797335) (lf 1135001673023848492) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 9372062976718496792620) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570696) (lf 1859678) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8121147495)) (node (node (lf 11476983971) (lf 125353251864660) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 8043744298613848326220) (lf 125907840344261) (lf 125907840344261)) (node (lf 827491) (lf 9530228750) (lf 827491) (lf 827491)) (lf 3211529))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 119858445107246) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523139655) (lf 9371972933313251541088) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056431) (lf 7969876235535350530084) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 13825531982) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 123159664394326) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 1022420480512458788) (lf 46734814781461) (lf 46734814781461)) (lf 1085498367919390896)) (node (node (lf 12416458905) (lf 918833288956182580) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 9298167915131978907694) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402715) (lf 882782499087351820) (lf 8389402715) (lf 8389402715)) (lf 66527500640313)) (node (node (lf 8412526040113556504708) (lf 1008923970718318599) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 9372081008709192351820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705543946405) (lf 103364025614356) (lf 134705543946405) (lf 134705543946405)) (lf 3490079))) (node (node (node (lf 1646725) (lf 3408241) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 126455917625396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 9372081028500401651824) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693613) (lf 118759067680816) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 15301910628) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995749) (lf 131956428636256) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038389123694614) (lf 16845766704) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2007219)) (node (node (lf 4228128795) (lf 1026922978682372154) (lf 4228128795) (lf 4228128795)) (node (lf 16980091061) (lf 9298185932829023305780) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 82472901722126) (lf 6510338135) (lf 6510338135)) (lf 1024123)) (node (node (lf 2751782949) (lf 1135026961925505114) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 9298194954321929224270) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 720658410059857942) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1135039055815114759) (lf 3154485291) (lf 3154485291)) (node (lf 14698537163) (lf 1135039055815114836) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 84668704079898) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795094032) (lf 119860458373196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573265) (lf 1022420479438716948) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449927727) (lf 936856480941473860) (lf 7449927727) (lf 7449927727))) (node (node (lf 83572884127876) (lf 837764097616855084) (lf 83572884127876) (lf 83572884127876)) (node (lf 135252279607446) (lf 8412526040109193527340) (lf 135252279607446) (lf 135252279607446)) (node (lf 66526426865689) (lf 16845930564) (lf 66526426865689) (lf 66526426865689)) (lf 7852564565)) (node (node (lf 10551960982613844475918) (lf 1026933973798649934) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 5570617411) (lf 9298239979323086733370) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 101164599672846) (lf 53332689952801) (lf 53332689952801)) (lf 14093884496544365527102))) (node (node (node (lf 1089541) (lf 3227993) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 9371954915616207143002) (lf 112713566560397) (lf 112713566560397)) (node (lf 909387) (lf 127554087092256) (lf 909387) (lf 909387))) (node (node (lf 43433863536651) (lf 12080685108) (lf 43433863536651) (lf 43433863536651)) (node (lf 8855234388183685070992) (lf 138552290541646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107603027) (lf 124804905287706) (lf 6107603027) (lf 6107603027)) (lf 13577312605488510992464)) (node (node (lf 3825410069) (lf 918829990421299246) (lf 3825410069) (lf 3825410069)) (node (lf 136901614280873) (lf 8043618181331607306286) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454455960) (lf 6936642381429482881036) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 7986798679)) (node (node (lf 55528894308389) (lf 131950321729620) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 8486484170782192386124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 87970862596116) (lf 1859779) (lf 1859779)) (lf 3326217))) (node (node (node (lf 1630343) (lf 3539301) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 131953073193006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104501263) (lf 9372081019704308629600) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 11006623780) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 1106004) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579221) (lf 136353804124246) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704818709) (lf 124805576376356) (lf 5704818709) (lf 5704818709)) (lf 958563)) (node (node (lf 1269787) (lf 1026919680013271092) (lf 1269787) (lf 1269787)) (node (lf 1126003273486385306) (lf 8412553066105004310580) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510256205) (lf 114358605185036) (lf 6510256205) (lf 6510256205)) (lf 113643491687329514818043960)) (node (node (lf 10846892702916925472774) (lf 1080981567239487574) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466157489704943750) (lf 1135020364117213262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003056068993060733092) (lf 882786897133862932) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227941))) (node (node (node (lf 1384601) (lf 3359091) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 139650057355316) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1022401787203895308) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 103366441533496) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 15435874311) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 126459138850916) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 16845832248) (lf 118211661586583) (lf 118211661586583)) (lf 2023603)) (node (node (lf 6375612439) (lf 112159112200268) (lf 6375612439) (lf 6375612439)) (node (lf 4228341807) (lf 9372080995515052818484) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938767) (lf 693632414249074702) (lf 52232909938767) (lf 52232909938767)) (lf 2072827)) (node (node (lf 3288670245) (lf 1135030260460388448) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1135024762163740756) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 103364159832086) (lf 66527500755045) (lf 66527500755045)) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 1144050653250650119) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 8265123247394833252438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899561) (lf 118757591285786) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887797121270329483268) (lf 3383707) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702697) (lf 131955086458956) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556881) (lf 1044959918052671508) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 13154107460) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 94563637493767) (lf 1237015) (lf 1237015)) (node (lf 1405154423310975000) (lf 8412553061706957799468) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103972048137830297449857048) (lf 1044959922079203408) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 16712114405)) (node (node (lf 1297089471455625232) (lf 1117005966212005966) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 9150512914241415659596) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 1044913185855356942) (lf 53332287299617) (lf 53332287299617)) (lf 17114808566))) (node (node (node (lf 565253) (lf 3391835) (lf 565253) (lf 565253)) (node (lf 59926672416781) (lf 138550008840236) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 8855473103149164445786) (lf 130305886822541) (lf 130305886822541)) (node (lf 614443) (lf 828752495550857252) (lf 614443) (lf 614443))) (node (node (lf 113811198697611) (lf 12483338298) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482931) (lf 15033172052) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 1022418281220735008) (lf 14698602707) (lf 14698602707)) (lf 132507192074417)) (node (node (lf 5973155865) (lf 981880385204600878) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 9298086850338686091310) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 693631314737446924) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2040055)) (node (node (lf 99517413499043) (lf 138546787287045) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 9298167931624653324364) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 90169885884436) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162383))) (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 102266661453876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929432590) (lf 9298276031209849946212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023323630321834) (lf 11140841510) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 14362402902) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 125358956118106) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 1022413883576811558) (lf 52232775721031) (lf 52232775721031)) (lf 974899)) (node (node (lf 120409073868939) (lf 1116991672560844852) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064504365) (lf 1008905279020630068) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567305452923551820) (lf 666610816484802574) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 136904835801273)) (node (node (lf 11745435815) (lf 1008926172224684122) (lf 11745435815) (lf 11745435815)) (node (lf 5973286983) (lf 9298122896727891165262) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 118757188632596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440941))) (node (node (node (lf 1006739467) (lf 3539315) (lf 1006739467) (lf 1006739467)) (node (lf 1071953480082866342) (lf 117660227125306) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192783) (lf 1022425976460066828) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 882808885621538876) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 16644087928) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 139653278580836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068054) (lf 124807186989116) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1859795)) (node (node (lf 1812127759) (lf 1035940073407561804) (lf 1812127759) (lf 1812127759)) (node (lf 12685090993) (lf 9298086856935755857978) (lf 12685090993) (lf 12685090993)) (node (lf 6376087631) (lf 87970459942926) (lf 6376087631) (lf 6376087631)) (lf 2072701)) (node (node (lf 7046897705) (lf 1080989263820882020) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1135026961187029076) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738601) (lf 891795195900248086) (lf 66527500738601) (lf 66527500738601)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 98967589650476) (lf 12550791339) (lf 12550791339)) (node (lf 5167996997) (lf 9371927891819419615318) (lf 5167996997) (lf 5167996997)) (node (lf 9150666052579048063144) (lf 96767761055776) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030849681) (lf 13825114190) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609906966728) (lf 1044959918186889238) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718439) (lf 972891875030270032) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 1026915281966759980) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 9298167914032467279916) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 15235481688) (lf 136903762043081) (lf 136903762043081)) (lf 16443547829)) (node (node (lf 2617548835) (lf 119855693643860) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 1026932871938080844) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101264032) (lf 8560181040999756775438) (lf 15101264032) (lf 15101264032)) (lf 3416479))) (node (node (node (lf 1613957) (lf 3277149) (lf 1613957) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 112161863598126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062963875027697804) (lf 9372081016405773746266) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056429) (lf 90166262218788) (lf 2056429) (lf 2056429))) (node (node (lf 927837190414786694) (lf 13691297868) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1532083) (lf 16643981396) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 1044959918857977888) (lf 14698569875) (lf 14698569875)) (lf 132506789224625)) (node (node (lf 14563877015) (lf 1116988373152940039) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 1135002771931168814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020317460381850) (lf 8560081960708442816524) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 16577781975)) (node (node (lf 125906229502117) (lf 139646903238740) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151171) (lf 9150621000632472748108) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132933) (lf 101165002326036) (lf 130307766132933) (lf 130307766132933)) (lf 3293461))) (node (node (node (lf 1646727) (lf 3441003) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 117659824472116) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 9298276032309361573990) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 11811668016) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 15033475168) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 138553095848026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 124805710594086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023669)) (node (node (lf 119859250946186) (lf 918836587491065914) (lf 119859250946186) (lf 119859250946186)) (node (lf 12685107381) (lf 8265105214304626065460) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 5903633721598635327502) (lf 69825498701915) (lf 69825498701915)) (lf 9187586568371679461560)) (node (node (lf 127005338427555) (lf 1035947769988956250) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 8855419053356566134862) (lf 7047028805) (lf 7047028805)) (node (lf 128108608413863) (lf 693636810148102166) (lf 128108608413863) (lf 128108608413863)) (lf 3457327))) (node (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 126456320278586) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192721) (lf 16845471756) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484269) (lf 972880879913992252) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 16912449543) (lf 14161207443) (lf 14161207443)) (node (lf 12416508055) (lf 139653412798566) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 16845865020) (lf 1777753) (lf 1777753)) (lf 2007157)) (node (node (lf 6375563279) (lf 1144026464464650316) (lf 6375563279) (lf 6375563279)) (node (lf 103366442483872) (lf 1080966172667183162) (lf 103366442483872) (lf 103366442483872)) (node (lf 8523604055) (lf 7674593210272011567118) (lf 8523604055) (lf 8523604055)) (lf 139105000128748)) (node (node (lf 15637749927) (lf 1135032459483644004) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 1135030259721961556) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404901) (lf 127553416003606) (lf 132506789404901) (lf 132506789404901)) (lf 3506491))))) (node (node (node (node (node (lf 548875) (lf 3227973) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 1144040758115811430) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 1117019159478976596) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404841) (lf 96767358402586) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 113263388508236) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595533) (lf 1022405086275698708) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584210991) (lf 770110) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 17046757502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135252279705766) (lf 139654620758136) (lf 135252279705766) (lf 135252279705766)) (node (lf 66526426882073) (lf 16845094974) (lf 66526426882073) (lf 66526426882073)) (lf 8389566565)) (node (node (lf 6375858191) (lf 981897977390645326) (lf 6375858191) (lf 6375858191)) (node (lf 103366442483872) (lf 9298140900131284402234) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510338081) (lf 96766553096206) (lf 6510338081) (lf 6510338081)) (lf 14093884496544902529118))) (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 9372026971011221946454) (lf 5167947789) (lf 5167947789)) (node (lf 909421) (lf 114359947362336) (lf 909421) (lf 909421))) (node (node (lf 3154255887) (lf 11678031918) (lf 3154255887) (lf 3154255887)) (node (lf 132503030833297) (lf 126457662455886) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 137999044558874) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040714415) (lf 15570108510) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410071) (lf 1144008872278605868) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 9372080991117006307372) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 2056286) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8121147479)) (node (node (lf 8338730055520019054755) (lf 125353386082388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 9298122895628379537484) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 127552879132686) (lf 843875) (lf 843875)) (lf 3227913))) (node (node (node (lf 1171591) (lf 3424613) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 123156980039726) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784583) (lf 8855473106447699329120) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958091) (lf 107763145932836) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 688133) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 125358687682646) (lf 1482805) (lf 1482805)) (node (lf 5973385285) (lf 1022424878559035428) (lf 5973385285) (lf 5973385285)) (lf 1085498367650955440)) (node (node (lf 14563942553) (lf 98964972666932) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 9298194936729743179822) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107603021) (lf 107761535320076) (lf 6107603021) (lf 6107603021)) (lf 13872496543863466164312)) (node (node (lf 8412526040113757855876) (lf 1026938371710943318) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 981897974504915022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 81370169196564) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244321))) (node (node (node (lf 1253521) (lf 3441009) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 131953475846196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656526) (lf 9372081032898448162936) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389501005) (lf 11811930160) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 15301927012) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 136354475212896) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 1022420481854636088) (lf 119311441748167) (lf 119311441748167)) (lf 2056439)) (node (node (lf 6375612443) (lf 1080966174076698682) (lf 6375612443) (lf 6375612443)) (node (lf 16980091053) (lf 9371972909123995729972) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701903) (lf 5903651735997144842254) (lf 69825498701903) (lf 69825498701903)) (lf 1040507)) (node (node (lf 3288670247) (lf 1144034161046044762) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 9298239990318203011150) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 87970996813846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 1144046255673950320) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 1144046255204073556) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388489) (lf 10335272986) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217707533) (lf 3473789) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124826914660876304) (lf 123158993305676) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556937) (lf 81370504740884) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 114362363281476) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 918828890909671468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135251876954262) (lf 9371756731943835041836) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526963769417) (lf 124807858077766) (lf 66526963769417) (lf 66526963769417)) (lf 7852564533)) (node (node (lf 10551960982613441822734) (lf 1035941172919189582) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 13356277955) (lf 9372062984415078187066) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 8560136005003482988558) (lf 6510288977) (lf 6510288977)) (lf 115457101795695841518534718))) (node (node (node (lf 106501) (lf 3277145) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 126455380754476) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 8486529214475047567450) (lf 130306155323589) (lf 130306155323589)) (node (lf 909355) (lf 7231916400593078714404) (lf 909355) (lf 909355))) (node (node (lf 5301985295) (lf 12080021511) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 139651802185806) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 137999044821018) (lf 6107619411) (lf 6107619411)) (lf 13577312605488510992432)) (node (node (lf 5972893717) (lf 927837189676056622) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280857) (lf 9297996778346138517550) (lf 136901614280857) (lf 136901614280857)) (node (lf 1794139) (lf 7674512144379207122956) (lf 1794139) (lf 1794139)) (lf 17114800375)) (node (node (lf 55528894341157) (lf 131950455947348) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649892996) (lf 9298140910026889052236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 738671706910261268) (lf 1859747) (lf 1859747)) (lf 3195149))) (node (node (node (lf 139271) (lf 3359079) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 136351119769646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 9298194966416557129828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056395) (lf 127554355527716) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 14362001413) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 138552827412566) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 1044959919126413348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 958515)) (node (node (lf 6107389979) (lf 1026919677798285319) (lf 6107389979) (lf 6107389979)) (node (lf 9224218816401005428890) (lf 9371783757939645825076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402709) (lf 118756651761676) (lf 8389402709) (lf 8389402709)) (lf 136905775456473)) (node (node (lf 88859811084653856798556166) (lf 1117010364258517078) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 8043744299713359953998) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 107762072190996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407))) (node (node (node (lf 1646745) (lf 3391859) (lf 1646745) (lf 1646745)) (node (lf 131403519221903) (lf 112162668904506) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412365) (lf 1022407284762116108) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980517101) (lf 101161378496568) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 15436144742) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 131956697071716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1022425979681292348) (lf 135804116066455) (lf 135804116066455)) (lf 2056419)) (node (node (lf 4228128783) (lf 963882479369502796) (lf 4228128783) (lf 4228128783)) (node (lf 69823216705583) (lf 918836584202731578) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 84671925010446) (lf 69825364451415) (lf 69825364451415)) (lf 2089211)) (node (node (lf 3825541157) (lf 1144037459580928096) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1008926169741606996) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 82469680824342) (lf 66528037642343) (lf 66528037642343)) (lf 3211577)))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 1144052852743716988) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 8412697199984778100822) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 1044919782925385754) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835723) (lf 3408255) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849705) (lf 136353133035596) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579089) (lf 9932922900) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 127556503011396) (lf 17114734831) (lf 17114734831))) (node (node (lf 5838675991) (lf 963864887183458348) (lf 5838675991) (lf 5838675991)) (node (lf 11511308765289616048152) (lf 9371783753541599313964) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 15235416144) (lf 123709622509769) (lf 123709622509769)) (lf 16712114357)) (node (node (lf 15100813465) (lf 1144027563976278094) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 9298086866831360507980) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 9529966606) (lf 123709622460577) (lf 123709622460577)) (lf 17114808558))) (node (node (node (lf 1155205) (lf 3490139) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 139649520484396) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 9298194960918998990938) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 109412288176133264657432618) (lf 7231952429390097743908) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 12482723847) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550840499) (lf 15301640276) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1022420480244023328) (lf 14430134467) (lf 14430134467)) (lf 132507191877809)) (node (node (lf 10268893333) (lf 1035923580733145134) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 963865983540953134) (lf 33539064487979) (lf 33539064487979)) (node (lf 137453652033738) (lf 7231862344203410636812) (lf 137453652033738) (lf 137453652033738)) (lf 17114783975)) (node (node (lf 125905692565667) (lf 138547391594580) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 9298185946023162839116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 6936768486617095995412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195157))) (node (node (node (lf 1187975) (lf 3211625) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 112162266251316) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 9372063007504822370404) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 127554489745446) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 14630821978) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 126458467762266) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 1022418281623388198) (lf 52232775720983) (lf 52232775720983)) (lf 811059)) (node (node (lf 102264984453258) (lf 1116991671687872519) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 1026919677798547508) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846489043020) (lf 8559955861018387841038) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 1121531563521933528)) (node (node (lf 127005338443943) (lf 1008926172358901850) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 9371909873022863589454) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 9932881940) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457325))) (node (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 119859250413626) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434513) (lf 1022431474018287628) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676941) (lf 1044938474622795836) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 16644104312) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 131956831289446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1044959920737026108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1859763)) (node (node (lf 4228079639) (lf 1080976069681348684) (lf 4228079639) (lf 4228079639)) (node (lf 12685090977) (lf 963872580610719802) (lf 12685090977) (lf 12685090977)) (node (lf 8523604059) (lf 738668410522861582) (lf 8523604059) (lf 8523604059)) (lf 8389500989)) (node (node (lf 11342766245) (lf 1117018060839911524) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1026943867054456916) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642313) (lf 114359276273686) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 102266124582956) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 8486511197877514797142) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 103364830920736) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 117661569302606) (lf 11879686313) (lf 11879686313)) (node (lf 8265082710607389065360) (lf 16845553686) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 118761215164496) (lf 16040911055) (lf 16040911055))) (node (node (lf 963853893275631750) (lf 1035922481221517356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515689) (lf 9298185928430976794668) (lf 1515689) (lf 1515689)) (node (lf 136903762043033) (lf 16846094424) (lf 136903762043033) (lf 136903762043033)) (lf 1135043461982748852)) (node (node (lf 11208532131) (lf 119855827861588) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 1035940071327039564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101198496) (lf 108861181181966) (lf 15101198496) (lf 15101198496)) (lf 3514795))) (node (node (node (lf 122887) (lf 3318163) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 113261375242286) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 8486529217773582450784) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941707) (lf 1044925280483262500) (lf 1941707) (lf 1941707))) (node (node (lf 927837190347636870) (lf 13690830855) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466531) (lf 16912449620) (lf 1466531) (lf 1466531)) (node (lf 5973385299) (lf 15235022880) (lf 5973385299) (lf 5973385299)) (lf 1085498367919587536)) (node (node (lf 10805780629) (lf 1135002772535476270) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 8043744282121173909550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020317460381850) (lf 96766418878476) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2023655)) (node (node (lf 6641602578041397330052) (lf 139647037456468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 9298194953222417596492) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705812644037) (lf 846758097967349780) (lf 134705812644037) (lf 134705812644037)) (lf 3326229))) (node (node (node (lf 1187973) (lf 3457387) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 119858847760436) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 9372063008604333998182) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194605) (lf 107763951239216) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 15033171975) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593222676) (lf 139652607492186) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 16845684774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056437)) (node (node (lf 981886983751221386) (lf 102263507550266) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107373) (lf 8412724202890844700724) (lf 12685107373) (lf 12685107373)) (node (lf 6510338139) (lf 675618013592076302) (lf 6510338139) (lf 6510338139)) (lf 1121531562716496056)) (node (node (lf 15503515811) (lf 1080983766262743130) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 9298140911126400680014) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 693636812295585814) (lf 135805189808295) (lf 135805189808295)) (lf 3178801))) (node (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 936826794463068174) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 12617236540) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 16912539772) (lf 12013756563) (lf 12013756563)) (node (lf 16577405079) (lf 136355548954736) (lf 16577405079) (lf 16577405079)) (node (lf 53332287348821) (lf 114355853721662) (lf 53332287348821) (lf 53332287348821)) (lf 8389599349)) (node (node (lf 6375858203) (lf 1144026464598868044) (lf 6375858203) (lf 6375858203)) (node (lf 12617973936) (lf 1135009369000935482) (lf 12617973936) (lf 12617973936)) (node (lf 8523604047) (lf 8560036925811680657422) (lf 8523604047) (lf 8523604047)) (lf 1139548161054703804)) (node (node (lf 11879653541) (lf 1144039658604183652) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1144037459110920276) (lf 6107553867) (lf 6107553867)) (node (lf 136904835916005) (lf 720660606935629850) (lf 136904835916005) (lf 136904835916005)) (lf 3522875))))) (node (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 1135039055815114757) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1135033558256894036) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 828747000140202010) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 62125695672337) (lf 13690896460) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573321) (lf 1022407285298987028) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735143) (lf 15570108478) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981044251920580612) (lf 783720902088310828) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135252279705750) (lf 139654889193596) (lf 135252279705750) (lf 135252279705750)) (node (lf 66526963769429) (lf 2056254) (lf 66526963769429) (lf 66526963769429)) (lf 8389566549)) (node (node (lf 10551960982613844508694) (lf 1008919575154917454) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4765294659) (lf 9298167921729048674362) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 828740403070435342) (lf 53332690018385) (lf 53332690018385)) (lf 14093884496544902529086))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 8412724223781565628506) (lf 114912724082885) (lf 114912724082885)) (node (lf 892971) (lf 118757993938976) (lf 892971) (lf 892971))) (node (node (lf 43433863553039) (lf 11678048302) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 131955220676686) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 1022425977399590938) (lf 1728595) (lf 1728595)) (lf 1974385)) (node (node (lf 5972893719) (lf 810743599364210734) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 7600896323561772761134) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454570648) (lf 15571116136) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8523800679)) (node (node (lf 1351717) (lf 126452763508820) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8265123241897275113548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 675621312126959636) (lf 1876195) (lf 1876195)) (lf 3260681))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 125356003328046) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 9298194964217533874272) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958059) (lf 8560181053094384680996) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 1089620) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286643) (lf 126458199326806) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973385237) (lf 882795695173042212) (lf 5973385237) (lf 5973385237)) (lf 1085497268139327664)) (node (node (lf 14564139161) (lf 98961684070407) (lf 14564139161) (lf 14564139161)) (node (lf 1126003273486450858) (lf 9298239972726016966702) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8389353557) (lf 8560181039900245147660) (lf 8389353557) (lf 8389353557)) (lf 13872496543863466164280)) (node (node (lf 1368103) (lf 1026938371845161046) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1008919572671791182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 9932619796) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178789))) (node (node (node (lf 1384593) (lf 3457393) (lf 1384593) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 136351522422836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074416623758) (lf 1022395190134030348) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389500973) (lf 127555160834096) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638256168252850316) (lf 15435874309) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 138553498501216) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 138001057824824) (lf 119311441748119) (lf 119311441748119)) (lf 2023651)) (node (node (lf 2214780943) (lf 1135009369605242938) (lf 2214780943) (lf 2214780943)) (node (lf 139100905971885) (lf 9371981916323250487348) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338127) (lf 6493947546356924235790) (lf 6510338127) (lf 6510338127)) (lf 1007707)) (node (node (lf 3825541159) (lf 1144034161180262490) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 981902372551442516) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 96767089967126) (lf 1908841) (lf 1908841)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 1135043454465704056) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1135043453861691476) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388457) (lf 8560172040397571784730) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 125358016593996) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 1022431474555158548) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735087) (lf 972885277960503364) (lf 8523735087) (lf 8523735087))) (node (node (lf 98966046916740) (lf 927836090164428844) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515577) (lf 837764094328520748) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 15235334214) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 7852433461)) (node (node (lf 1318945) (lf 1080977169192976462) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9372080998813587701818) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 103363622961166) (lf 6510288929) (lf 6510288929)) (lf 140204511772910))) (node (node (node (lf 172037) (lf 3293529) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 131952938975276) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 9298185953719744233562) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 8560081973902582349860) (lf 811051) (lf 811051))) (node (node (lf 81605370723237347941498886) (lf 12080701492) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 14362001492) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 1044959918455324698) (lf 5839151123) (lf 5839151123)) (lf 13577312605488510795824)) (node (node (lf 3825475609) (lf 95666437783598) (lf 3825475609) (lf 3825475609)) (node (lf 16711622825) (lf 927837186387722286) (lf 16711622825) (lf 16711622825)) (node (lf 6376087627) (lf 81373255860236) (lf 6376087627) (lf 6376087627)) (lf 16712130791)) (node (node (lf 88253503491431971867082756) (lf 136348368306260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7231862348601457147924) (lf 1876069) (lf 1876069)) (lf 3244301))) (node (node (node (lf 335889) (lf 3408231) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 138550143057966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364581849158054887438) (lf 9371981942711529554020) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056363) (lf 96768163708966) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 14362386518) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 139652339056726) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 15235055652) (lf 1761367) (lf 1761367)) (lf 974947)) (node (node (lf 50031738707979) (lf 1026919680147488820) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126002723126591642) (lf 918833285667848244) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402701) (lf 9396011020) (lf 8389402701) (lf 8389402701)) (lf 136905641238745)) (node (node (lf 10847144904496058220550) (lf 1144031962022789206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4899528773) (lf 8265105228598277226574) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 8560181044298291658772) (lf 1892455) (lf 1892455)) (lf 3309863))) (node (node (node (lf 1646761) (lf 3424627) (lf 1646761) (lf 1646761)) (node (lf 131403384938639) (lf 113262180548666) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 1022408384273760268) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177933) (lf 12348538936) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 16107217008) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 136354743648356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068102) (lf 1022431477239513148) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2056403)) (node (node (lf 6375612431) (lf 981896877879017548) (lf 6375612431) (lf 6375612431)) (node (lf 8523341883) (lf 9298077849736501100602) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 720654009865863182) (lf 6376087639) (lf 6376087639)) (lf 2056411)) (node (node (lf 3825606697) (lf 1035953267547095140) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1026940568519524436) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 10066837526) (lf 66528037642341) (lf 66528037642341)) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 1144052852877934716) (lf 11611234443) (lf 11611234443)) (node (lf 5436448843) (lf 8855419057754612645974) (lf 5436448843) (lf 5436448843)) (node (lf 136905372803241) (lf 10335535130) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 138552156323916) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353737) (lf 15234924564) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 114362497499206) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256777027746147745798) (lf 981879285692973100) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405189058262794264) (lf 1008900880974118956) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136904298930391) (lf 16846028880) (lf 136904298930391) (lf 136904298930391)) (lf 16980549861)) (node (node (lf 15100813457) (lf 1144027564110495822) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 981896874993287244) (lf 1613893) (lf 1613893)) (node (lf 15101264080) (lf 107761669537806) (lf 15101264080) (lf 15101264080)) (lf 140204511772910))) (node (node (node (lf 1220741) (lf 3539291) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 98967723868206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936861435992506508) (lf 9298239996915272777818) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958125) (lf 846766894060372004) (lf 1958125) (lf 1958125))) (node (node (lf 927820697673220230) (lf 12483354682) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170915) (lf 15435874388) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1022431475360464928) (lf 14430134419) (lf 14430134419)) (lf 132507057856721)) (node (node (lf 10805780631) (lf 1080959577006932014) (lf 10805780631) (lf 10805780631)) (node (lf 33539064487963) (lf 981880382318870574) (lf 33539064487963) (lf 33539064487963)) (node (lf 137453652033690) (lf 7674584201973245181964) (lf 137453652033690) (lf 137453652033690)) (lf 17114783959)) (node (node (lf 99517413531813) (lf 138546787287047) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 9371972922318135263308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678058756990325784612) (lf 96766955749396) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3227925))) (node (node (node (lf 1253511) (lf 3309929) (lf 1253511) (lf 1253511)) (node (lf 26941189349415) (lf 113261777895476) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 9372081021903331885156) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 101166881374256) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 14630838362) (lf 11879456911) (lf 11879456911)) (node (lf 64325524299797) (lf 131956025983066) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106488855) (lf 1022420480646676518) (lf 48934106488855) (lf 48934106488855)) (lf 679987)) (node (node (lf 119857170497674) (lf 1135006071070359604) (lf 119857170497674) (lf 119857170497674)) (node (lf 68723570860077) (lf 1116991671688134708) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 81373390077966) (lf 53332690034775) (lf 53332690034775)) (lf 1121531563521933496)) (node (node (lf 15503532199) (lf 1026940570734198874) (lf 15503532199) (lf 15503532199)) (node (lf 5436416069) (lf 8265123242996786741326) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 127553281785876) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522861))) (node (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082866318) (lf 123157785346106) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62128917192781) (lf 124803965763596) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 12616974396) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 16912449541) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 136354877866086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270018969750) (lf 12617277500) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1728691)) (node (node (lf 6375563287) (lf 1117004866700378188) (lf 6375563287) (lf 6375563287)) (node (lf 12685025441) (lf 981886979388637242) (lf 12685025441) (lf 12685025441)) (node (lf 69825364418639) (lf 8560027918612425900046) (lf 69825364418639) (lf 69825364418639)) (lf 14020088513050675347516)) (node (node (lf 11879653543) (lf 1117018059967332359) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1035951066443415636) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 118757322850326) (lf 66528037642281) (lf 66528037642281)) (lf 3440955)))) (node (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 112161729380396) (lf 12550758563) (lf 12550758563)) (node (lf 5436448837) (lf 9298167937122211463254) (lf 5436448837) (lf 5436448837)) (node (lf 9150634525732254580904) (lf 87967238963232) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828891447050372) (lf 11543085061) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833321) (lf 119860592590926) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855378520966094717072) (lf 1022407285701640218) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911023) (lf 13959413840) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 1080958477495304236) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 9371972904725949218860) (lf 1515673) (lf 1515673)) (node (lf 136904298930377) (lf 127558583386206) (lf 136904298930377) (lf 136904298930377)) (lf 2023543)) (node (node (lf 11476967587) (lf 123151745449991) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 1080976068271833164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709555343520) (lf 114358739402766) (lf 123709555343520) (lf 123709555343520)) (lf 3383707))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 11677630510) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 8855464099248444571744) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941675) (lf 11006361636) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 13691314252) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 17046683732) (lf 1466515) (lf 1466515)) (node (lf 48933972369477) (lf 16845635616) (lf 48933972369477) (lf 48933972369477)) (lf 1085498367919587504)) (node (node (lf 12416393365) (lf 1144009971790233646) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 8486484154289517969454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510305365) (lf 103363488743436) (lf 6510305365) (lf 6510305365)) (lf 2023639)) (node (node (lf 8412490009117514285188) (lf 981902375437156438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 9150666036628746534988) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644005) (lf 846758100114833428) (lf 134705812644005) (lf 134705812644005)) (lf 3162391))) (node (node (node (lf 1253509) (lf 3285391) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 123157382692916) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416656582) (lf 9372081023002843512934) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389501029) (lf 108863462883376) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 15033491552) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 125359358771296) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 1022418282294476848) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007267)) (node (node (lf 2214813719) (lf 981886982274367546) (lf 2214813719) (lf 2214813719)) (node (lf 16980091067) (lf 9298167918430513791028) (lf 16980091067) (lf 16980091067)) (node (lf 53332690001999) (lf 7305586271203111387150) (lf 53332690001999) (lf 53332690001999)) (lf 1121530463204868280)) (node (node (lf 15503581351) (lf 1117012563281772634) (lf 15503581351) (lf 15503581351)) (node (lf 7047094345) (lf 9371927887421373104206) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 84672461881366) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244337))) (node (node (node (lf 10403045515) (lf 3473785) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 136351925076026) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 1022431474152505358) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211047) (lf 108857959956542) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 17046683653) (lf 14161240211) (lf 14161240211)) (node (lf 12013854871) (lf 138554572243056) (lf 12013854871) (lf 12013854871)) (node (lf 66526426882133) (lf 124808529051710) (lf 66526426882133) (lf 66526426882133)) (lf 8121131109)) (node (node (lf 4228046863) (lf 113258623828046) (lf 4228046863) (lf 4228046863)) (node (lf 12617973920) (lf 8265105217603160948794) (lf 12617973920) (lf 12617973920)) (node (lf 1843297) (lf 91268994875406) (lf 1843297) (lf 1843297)) (lf 139105000128700)) (node (node (lf 12416524453) (lf 1144039658738401380) (lf 12416524453) (lf 12416524453)) (node (lf 99739700883462732043010058) (lf 1117018059967332436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608659657) (lf 720660609083113498) (lf 128108608659657) (lf 128108608659657)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p30166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9419087570c2a185c7e88af1197e276432686430d86345c7ea80e100e23c340228d1108c6320c223898a938f1b7437283210eae180430a86170eb23f44578876f0c8627fc5d786c31a2e271c28b8c26938f3f543268643173601c4786804513e2271c68884630766262a5cdc0dd18f6345c3b7864d0876108c5d4854717352ebe30a861713b31dbc5f7876f0a8e15345d789d893ff27fc36e86e506421d5c30086150eb23f44578876f00be015c290851d0276050464e8c9918622f4424283ad1a16132c5f7cfdb0a862fba5e8c76f079234946888bd109b23052618c76f1a2e309e2c88c270a8e2fd24ffc76d1fa21b7437283210eae185c30a876f18621d6457889ff0a86310a4ffc76d13fe27f432185211fa63f2424c86c293b327644eb807097a315b42b88bd09fbb258c4b08fc8975f1dbc24a8499175e152461347a780a21e9c4164fdb97de2fd42a4849117353f663d2887510393f5e15280709fab345c326803b006a10e46858c7b084225c23e5c8750f953f4e4fe89ff00e13f4637286430dba182c35f8fcf86e61d5a7e6c0d900e13f2e0e3830882b7051c038415982b600740ac4fc985520a9c0384fc7841a0d5c19f4fc585223f0e34c82769f83049409984dc906f0cfc41b85329f7f0c3418280f7027204720f5c1eb035d3e6e3b786a108161e5c3748534906f1ff440088368f231db439a869b0f213d4e7cd8790904f21f441348598c6a1aac7a988589f7b03940384fbb90021ff27dcc28f04e5214e43488529e7718d479d87f8912322443f987878eca1e1c369833a9f6f12844424fb58d5a09f41394fb38ee21df437183469f630d7c3bf4f3d8b4a3cf27d7c7270d0e1e127d6c0d7016d3eae32486f30a753ea610d8f5c9f4f0ecc2e94fa384363b3e3b8835f1d9d3da6336877c9dd712142314eab880210d2161c7711f460d3475582c105863da23bfc7710efe1e043718eea9f4b1e9c0284fa38ee2194410f82211d513e863b8835f0f013e7e0568da28fe320f43f84f9d8bb6187a7cdc6eb068d3e6634087849f2f1a64361485d90ba18d23c7c6950f1d3df6338840b1ef93e5634c82729e6f3cdc3bf4f938e6e1e3a7c8c3b31d313e3e25c8028910f1dc429b86f7069d1e6e3cd88869f1b11bc357479f8f3e22143bb434b8ee2086c1a54f8b8436194a779c77102a610447798f888f171d943c54f898ee208840a9834c9f0f01a47c2c06d03313e0e1e08ea69f031a343c547958d2a1e52760c7711d813aee27e84dc8a4f1dc475d45238a4601b42934f7f8e7e13e227bc7710c3513c627b86e909e13df634b86528813103420480289ef73d247bcc7650e4e1a1c3c345d78b4a175a7bbc5a90d3a0f0439d85e49eeb1c1c5ab4f7383f607d42e34f718b5216b40f04f6f8f3e216431a48358c6a221444988588f3b1e7441a4f6d911220ca7b4c4111ed13dae04381511ed3103c0144407880e100c0144f67804a055a7b2c77106be3d627b1c5e90ba93d867a388969ebf16ac2d680289ebb1dc415d834e9eb71ca42bb87849eb319e43c04f57910e22244314f559d5e21823ecc65d1e861ab43ec8f53912621827a8c6811e9f1d943c34f4d8b4e1c5c33985c69e97086c13b4f499e6622427a3c87d10a13d1610782629e87082c13f82629e83225c3c24f3f86ca3c0279ec3b30bad3cb63c68f2d04c53cee434885c9e730a8c1254f378dc214d279ac4a909b51e163b287849e67224c4424f3190d21f6a797c765041e0db4133878d1e5b1f6c43488989e570c5c02887ef0f4f217c3d34f29857e1be407d83069e4f0e341e242f7807207d40ce81c085db0bb437182f6813300d412180989e4b12cc29b40f581ea03cc37c4f23856a0d1a790c73f02393c7e15983069e3b00dc38a81109d4f1cf47534f1b833a06fc0de871b05e13c660ce81be9e2f012c1c98401078500161f183e508690006002800109960e720fcc04903f201c2084c0f102113c560f783129e2703c409f81089e23084433e8f0f880a194a786c04b07d201c2715ce2b0d523892785c03501311f2644187c89e0f1db43968f069e1312340384f078d461e42782c36b015a0622781c0dd01353c063b586730e2e1df277fc32f1dfb0cc40384efb87e601c277cc86f10fa1fda77bc0ef021d3b163b78ec49deb01942924eb98d4a11a229ec4b30ede3ae429e840f0789128644987f283a30af418e81d10609126e24d806909413bce37b853c9de31dc410a835d06953bbe3b2836d0d1e083c3c58ecd067d3afe2d1870d0cc63afa776c2bb0ee20d7c3be8eeb8c7e0d1a774c2b505e93b9e2d385c49dcb1cfc37c4ee384fa08e2770c76f080a14ea76fc3ed0ea93b760a683429db70aec37c4ed98e223b5e3b5877e9d8f1dbc7634ed58ede3ae2769c7090cce0d643bb4ed18ee23b3e15d83469d931d9476747f58eca3b243cf88851d7a1fd43cd88951d9f1e243c586c90c4a1dda75ec33d0d9a3af2766c8951d9722243fa4ec98eca1fcc448833d0da61e22763c4b31d8b102c29a4ec3855e0cea760c2bb04360d1a75fc1ad0b713af619f86270eed3aee15d83489d73102c75bc4b30a793ad637e86650eed3ace1c683e30e260ea2758c767029a0cfa757c89311213ab63ce889a9d5714ec37b834c9d5314ec25c84bb00513a9e2d4869f03be179230dc7390f2d186630c806f0c35) (ReplayFast.packedGroup 6 0x1cbc4b147db8d1e00ec2ac820f055e0cec3fc87fd10d220043ed889d1ef227bc3008963182b30440e3827d04c5304e34b84890d8530463008bef8d261afa5f6c1ad1c6122463bb8f3311212f465e88e74902f21a440b4bd18b6239ca49fc56d0f091fce32f85a30e121d8c01a803b12d22f4449f820f055e0cec1fb87f3112621042d9841b087a25ea3cfc79f0fe52f5e3b18f7b0eed2f464b4893f041e0abc19d868b1e752f3644e8f7897870b64423c84710d21fa25dac03500720a44108824c976708dc3e9c84510fa1f4a288c7150a212eb632386c2974f3cc43fc455f9df21b62288c03700720acc288409380a2157c0494b9b8d2e122435e4b1d890a1af250bc321060926d61908382931700d401c86bf0c8e09324b1c6930bc1214639885170ea920ae34c82990d7d205619087330ead15662d385588ec3214443e88148b8b0aec18245598e26182c2e24019803200d401d864d087a1dbc3b0855913c215144da45598ede15442ac47a590d2211a3b0c97912de151c2acc96b0a92266a288c32105e5120634385d288ff21d43d28050823f11fc7ec80508033120436e86e512c6262c30b8643023e1b0c00c8a170ab2193c30085e70b5e1d8437886a70e82345c65f80cf0a221d4c675812f055201c428e813b0282327464c803f005e20ac68883d113f60a8c0e28cd103da3caa4fdc7050cbe168c17982f1034e0d442da87771263211443e888a90570f1c01382990de21b940f083088a23345c36e86e50c9e32fc06787410eb234741ee81310b2611fc40e88751056144c28884cf12620f1c012838d1a16132464c813f021524c668884d31a49120636e86e512c6262c30b8643023e1b0c2ac864f0c021a9c3a084411a2e32fc06789fb0eb23474098859309020f2449880d71df9120668b8d1d07ba110437786e5099e14444158875103a120458e893109ea035c09c8070963b10541e28f270042342c2108f0318f527ee68b89fb0a3a01c406b8c83089234924fdcd1708820f2468884451a49193e4ff864f0eb11efe44087be93f31484038464f828627ea2acc6430c9a0114025846313f21d4c2ac89310c9d21b6444886d0db124c668b8d11088e320a327c6ef008e012c37284f51306347426b8d108ab3011c64e411f8032285c4c589630ab21b9436e811f0eb21aec30b8efd1a3a338c37786e50c9e190c02380450092012c64e8c8319ba09d468884f504ba135c4984b1590521ed644187b48ab3258c00c898b142e047c06f80e3093212542ac4b1186aa2c423e2cb0d0ad70d5458a45598b5e347465f855918f5157e3d687a283271f140c94559875a342c26284250b1e2e6208fc5af0ede047c06f80e3093212541d68d251a1632fc63d84250b0a15645d345578a86156208fc7530d76185c08f89f91735047e2d787410aae0eb46758ce31a1627e40f7803300e2047c09d8141193a326407584cb020e1ed444187ed062d156e5f68551174d15662a485471731155e24289f900e21474692876d0abe15ac2ab85590ab62f522b5cb1d17c215ac6104b1d8ada15c45e7455f8ede1db42af8c2b17ae15dc609455f8ede1db458e8c1b0abe2f7a58ec5610aca2f3250bc98b0c2e258c3218a170d860c8458e4ba1975a2e845d9854517f52e8629f854117412eb66148bad0a962fca5d7c3c708d12e6e2908b63893201c258ec6e50dba1d6437886e516c62e6c58e80709737038c1c14b638de21b945a5c04700920c325a1c70d10df21f443786d88f6722043d94a17942e1b9436e8b1386421d6250bcb13142e1db43b78c3b182214fc6254a1792c6262c30b876d1626285c35d852100e2304406e876d0ede30ec326843b0a8a2f0a589c98b0ea61aec30b80190b5e258c32686a7162615fc2908b4313f301244fc4b4380e202fc06e80d708760eb468b8c7b1906342c016842300e60f5c240809110361eb644187ac96271dbc5a18c2913c62c4a5a1c98b0ea618044b18b4b188e2d8c28e813b183e15b439386870ee22e1c13e87610de21b94151829916362d0c106836d1f963cb25b1c9eb1f912d2e4c586e50de21d4c4f88b12963b04ec1834b1392c6262c35d861713fe345c2c88cbe93ff05144fdc0e100e127e637886e5060927c602389d980920c224e3c35706aa24224c5c6dd0dca253e19087568033258c37686e50c861b744ec894f0c161afc35e85c50eae171c10180e5007601c400c820306520a8c0de494f92c6190c4f8894f0406185c35f49638dca190c36e86150d7a0fc43aa494f93e227644c5896313fe1dc467d82a9129d258e4f889d91316193c32187710d8627e467d894f01be093c1948963138e2d2a4b1c35514c1253e194894f1dfe25841aa894a929f258c1aa894e93f31dbc61789f913f601c424c8495188215045da4b0b81c601c24f8c9d913161b9436e87570c2e18544f849ff93f227ec7e449f199d633ec58589ff06a60d541688b1d13e23262585c6430ee2258c4b08fdd161601c24ffc6f10c861b7453082f1006e27fc4fd80711f922c2e36180e3070927fe1ab8a2b13e300dc32182a30d860e1407188e500e127664c586f10dca1dc436e89d90c1633ec198875919d605140a082f119320b445b18b4b070a0d5c1518b0a93b31b9436e8755028e1d5a4e3c3591625262e37286dd06421d644e3898b028a32fa4c5c9c70dba)) (q (ReplayFast.packedGroup 6 0x209c24084db0bce13ec3ae4f9187923e427e3c6a30c353f1615783429f7f19e43bd4fad86be3c027d5c6790ef93e9e3508f589f27038c0cc4f819ae605a46b14f538e221d5a7a1c2050c393cde150829d00e13cbe38085070e893cb625985349e370e6c2d94edd8a021d12761c20f06853af63968ea98d421e5a73ac20b10ad11863228460993b39c43a18ea298f70e341e34c4389fe1d1261dc70d18f5024e016809293f71d8c4fd48378ed220da613c7651e592f5e0228ec28ebf00543af4a17857e30ea449cb4b1f7d1f6613f87d891131dbc754488380723c6a440c7631d7921f63958fa690f71dbc79b48758eda3d4a439c68f1e5d14f6025853c90e31da476e486b8b4a39d2434c6e917ad219e3b48c2689031694240485f8ce2327242ec6711885216e15d8a16909b1da47e341eb806207aa421c6851e85044601a8110867f1da419f45b38b4616ca082c02f0209174e2d285d2835f00c40d7439f80660e7a1cec0330739023e016808e812300b40484117807e045a057c03d015d073602081cc839f01040e741cb8082072a0d8c0310361041e0178106876f010c1db43b580860ed23c4c7650f1117562d285d4907f222442147a991261ea2403c8931099201642f88068f63217c3d847e190be1f82400c87510091ede43a87b68fd720043f547d790021f5a411c83f10451f0e41f87c290af21a442e484590d2219a41ec87d10f51f9e43e87e6904321f4410480b90fa21123ffc7ff101520c63ff8830903f1ffc40f48118ffe204241cc83d10ad1f8e41e87e28f9f20f43e7400b9106002a409c8831071200e441880287ff22041ff47cd91021f3236cc8730db11eae43886d88f5321ac36c463590b618d21ffc81307fd01463d580508f471ea402847a18f4601423ccc7a100a1002e3cc800a8ffb1ff44008f7b913a1e327b1c67f0b4a3d8a419c57506de053419e86d70eca0cfc31986d30c5a1e3444a8889106614ca7b9c7651f010cee3b4833a86871da41a1433d8ed20cf21a0c76906813ad63b18eb48f1b1d943c645338ece14ca2dac5a30b6916de2d185b68b73168c2dc4e6b808a39aa7b8c0451f59258e2d4896299a3121466849598cde2562615c66f185500663b580189ed308447e247958eda1e527adc76b1ed11e3e3b6878e9eb31db47c94f21808e3c8204cc0dd01313cee2d38f729e671dac7ac4f2b8d1a3d6a75bc76f1d6d3c963b78f249e471dc47914f1983ea3c62789c0371e25042601b810883c301240f043c780960f1a1e5c04b07950f1602583c48787012c1e143c980960f223c9c76d0f251e5e3b687968c371db430d41bf807206fa29cc76f0a7114de3b78536869f1dc41a745358ede14d229dc76f0a75027e01a809e813700d404d41a58b5a0692087c037021d042e01b810a8173011405c40bd808a02f22f2c5a90bc93bde01b8ef6823b011c08e40bb808a02ea05ac045016902de02280b6813b00d404e40a1806a0282086c03702193c9e01b81108b8f169c2e345cb8b4e172a2f1c5a90bc517862d485e08bbf16a42ef41bd807206f20e2c0390389070601c81c0838700e40e143a780760e9a1d2c03b07490eae01d83aa875300ec1d443ad80760eb21a3c771068d0d263b88348869b1dc41a64ed38ec63b4a2e4c5a70b9117362d385cc8f031dac3c0477d8ed61df23bdc76b0ef5115e02284569a2f1d8c68b45598cd615625dac67117693c0e3b78faa9dfb01247b84eb380763aca77cc231045a34e2761c0b50102020e0418652872b0f1c2d583950df13ab63258221043e1be425ac4b5096e00a273ac6870ba920663b2868d08a21e34756881888af036422b8e6a9ce71b7c37387549cd7020c05b4d1d808a012413a4c1f8b52077c60f4d178ece1da45c24bd38afa15ec5e94d118cc606b411b4d0b809613c2620c3f908da114212ecd9504ba39425d7c11918812d16347868716891d7e010840d175d1d763ae86db0ebd33ee2d089f98a3e27e2675cbcd152d337609d81390eb1334634b840108c9310628e84f098772d2c01180f703c20c325e6cabd0a8a2b6a4acc697090a1b0a029c51100a523a63fe880117991e7e3b1879e8fb73abc420405380a6003402e805f0fb60a6434c86c312b22ed419088e892b30a6434c821b04ee0c841c18199091202da3edc511003223e4620803b0ab232fc61d87db124e252c4a089590cbe1c1464cc20f0fe530be3998a168fe70db464c47db803223e46208cbf0fe61f6a474c36906f91fce190822506d230ba3edc8a518821f6c1b588b28fb730ec62087f30fb623a265fc03500720d4464e89c712820d644854c9d8546094a64cc68f11231d8c448498b82563caa474c7090ec600ec2ac89071216246c613865f0f3d1f6e620803500720a8c1268c110c96229439987630076156447487db12c123a64c588e897af1b8427387589317197c3848bd68fe700ec2ac89fd124a0a8c4c58c110bce1fcc5024c4180a6018400880630026017c6204c7b8b4621043f285b505b2179c187875698971c1432f87778ec61dda623c5a9183d310e15182150499310639983210576285c1838f7103c2180434986bd0eba177c274852509120f0a61dc72d0f1d1fa63f487d590d21f52618c6e30ead30be01b80391c72370c1698e6a985700d401d8491087d30a61d98d0c984f083c7614c1f8c02) (ReplayFast.packedGroup 6 0x291c2f7835f147208341b18a37055e06b48b085b5094e21042508341029614ec8378a42a2c31da42d182af22bf06b43d587a50b6945763918a490e421e445284edf90ae1eaa663c36306be28dc1578a38929f43047a7484986f21d62411c3ad07de3b7a16ecfbf0ef63b5c31b86550cf619cc1a88363147e28ec523839b0b4628648a88a37035a16e442088491096208c3f5873305ba13ec28f8517075a290425484cd0f2e2944394894f0ea6455c6638e3522b70b2c3d451578402071216ec75505ba390e1f783ac85bb1d543ac830f040e0b740e284c71c851d6e2fe875aa2a70ecc79585771132205c2265151a2a2291c3858a3ea2a3454c8a88a36a2a7454c527867322ad4566340865b08ee1aaa8abd15320f2293a8aac20d0675454e3838a3ea2a31c3c51f514f8cf241e28a6c20d1431452e2f3827d0d5944b634087210bde44b47a7514984960944150809a9d57120c7555147872e10f2800c899112e1e9441e85b50e8e069c8005139a27222628a2c2b51dd20bbc09f810aa28706ec33b824aa28320fc43150d7a1ae225a89fc5ef0b6a44ec3a3513d8bde16ca89dc83f10f144e642286aca26f1ccc18d8f1ea26b3abc3c251338e120d543bb51319eaa1e12897c54d147d416633b9058a0d31dc4834512d9eaa1aaa895c61700a601c2894c0f901f64492893c0e30b2a0662892c74f0e9a1be2891c261039542ae1e383c31e2e42aa890c0fb01f21be288fc07701a63c2c04d90eb016a447620086a52209446e10c81db22331a7c1395117827613a408e51158c6e191421c443f887e18f421b5113820a0c4c3f887baa22304f408541cd8ba20732887c7cd0396095405a45bb805a032c3cc442d8b7610b41d3510d8c7e194421d46b187e6129435b86b10ca5119e335861e88c31184233510b81ca1292884c3e90791441e31b86450875441633e90709d4b1aa4752510385664362840c7390f251bae39e869f03be1782218c63d0ca2092a214c67b21010c2e21484310ca50c0e18586eb0605440642987aaa1ff03f437c50fd85661be287dc5bf038143e6078810aa1ef0bfc37c45c18b820ea287ac0ed020d43ce03c809aa1e30e3463d85fd075143be33b8653047e171a876c2bf005102be03980aea1d701dc06980b68f0f3abc2508786a1d31da487388570ff222643c350e78d9e1b54872cf4f21c73b3419d50e180f6037c04d50df881614ea86ec1fd0381436e0ff81bea1b31ccc182411f87ba164c067811ea1af20f43a34b578e161c3437f8b568abf157c43350d58e92434e3d48876a1a31b4c19d50cf8e7a1792866c68f041e22420e7c19b039d432e2638106a193199c3838776a18f12d427950c58e4e3de47b08480a187083c1324c7b87c631ea860c83d112d42fe0cd81aea17b09040df4c9399260b5466650bb807600d421c50b9875e138a85bc77105763b9285ac1411e4d42ce0a2852500d20662858c0db014142be06a80baa15b1a740ee85e4a1571a7432950a98d1e1e32853c1731add4296330906aa1471c843c450a18e66417284fc1df0619427607b811ca137285c0f0801f02ad426610590508f7f0c6c3df5097841e3ac282dc73320b5425633d909386ca1df2613c68f184d424634e873b0782177a847c1ad0e1a16d2846c6330685422e1b88788a10b0dc484250898da61e32843c35510cd4216347878a8f7f0acc3df508386320d6c1bf50818e321df2821c5e70b6921d61af904310ea1df283fc3210e221d6283ec72310dd41ee0708198a0f31c6483bc3630ef941d615e81e090e30dac1078870a0e7084413b50718422194a837c14d068141b60d682d8a0d70e6c2dc5069856a3ab4791506787fa1a4422a4feb8e363faa832cf490f11418628b9060a05b1a7481650638e5a1e4a830c73120b9417e27f84dca0bb1c5482dc3290eb141660dd85c6a0af1cec2f04e758d2239d282ac5e70bc1414e10d902aa0a302b43488264a09f1ea4442504d80de01ac295504b815a1a446204ebb89523aea824c651049d411e1fe80ad0d221142822c06700d6066243ac6370c7e21d2821c6db0dc61e5c3238346a08318a43c2503f856a0bc2807c4a9201d40f60dd903b8cee173281cc675075140de1a98340a06b1a9432940bd810202f2819c215205540c603d8f0aa05f101429a502d8782117a815c35b1e4540a637c83910749409e34d8796a04b1c3c43750238bce0ebc2ef5021815a365280fc5e7203b13ec3a2501b9e921dda80cc69f0bbd06860d081bca02f0e341e150158bca177c0fd8622a027057c6f74f2181ee3c82808c3af08bd1ffe1ce87ff00a1403e27f84daa01b19cc38b877aa01721f4804c745200f201c43b50058eca0dbc157878d200721b444a5001861e0bba7f2c6731fc93ffe03f80b49ffb1c447a983f50eb13fee3cd88789ff31bfc2f587468fc71f8c3d14ff7827e04327fac21b068d1ff61b787fd10653fce157833c9fe306b461d4fef80fe02f2145c7a30fc60a2a78dc6611e353fb6241859c9fd706ec1774c9d993a3a927f4c80307393f9e0f981e710d51efe38a82f0822f045c3df87989fcb1c5c7734fe380fe3dc27f0c07f016d3f7e31e877a9fbb03dc0aa4fdb8d4a120c2008f330cf211941b2843b016602c47854fd98906100422f4fd58e5a1e5a7e8c72b11323f4444b4fd3852e0a4c0384fd190a6))) (q (q (ReplayFast.packedGroup 6 0x17ac54751b580ee02e28d9c8570ff20d02896c657225941662d385a920b1302609e8f26980b169c2d48c0917fe17a460251a781e2043a82cd059234e46c62f685ef15d546be0848057136146b62d385ad13d131168d68c3d0bde31128d6c5eb0bda30fa3f2c4a10fc946ae55b85eb156946a61fa861ea34f169c2d491a595ea17ac57651a3854a1b0a87bc5a70b560ea282dc8ab115e01c24f8c6e70dea27c24d8c037136141662d385a91f3b2bbc57e85e915ed36861f583a89b2f04fc7934c838b4e16a455c8ab70bd22ad25e7c36d11d2219a3f1c7e30511284e17b827293ef15f45e749e983fe07024e1c2910d7d26c607880791ebd267e2d385a912ab01b4035861c929b039425149478d021c847a7493b8e364162402c3e910090bae01f82eb1ac51e9e3d3850e8b871e8c3f88f14860318dc31f827685ff19dc77342eb808235fc0218d9d05fe0bec6c583010e2a1c6c2de8da10b860fa41f18da505d6365a2e1c71b0e2a01046bf80431b3a167c6cb88051b4a0bae3a185c3136235e426482eb1aad16f609d84e909d70f9c2944301808235fc17d8d8b05fe010c6ce8ef71aae13ac6d0813b09d20f9c2948eb30e261d3c6cb82f706023692275cef71aae01046bf82fb1b160bfc0218d9d0b7a13246cb83e309d516f60208d7f128e0b4c6bc82f70b7e1c4c6d28743136113ae77b8d5705fe010c6ce8eb3071a167c2de84eb1b4920160fd8f9c8b871d0c2d889f68b3f0e341d44589900a20b2275c2ff008235fc17d8d8b0e8626c44aa84c905a6365c6bc85c307510c066bc82d30b62253217fc0411afe010c6ce8c8309d604ec27483e70a52011c18082ff05f61d5c2ed839489d701046bf84eb05f6362a276c40b08c913ae18785891ae604dc0208d7f008636746418c8106020bfc794811d09d613b437c4589808235fc0218d9d190632042c484eb09da43da2c4cda10b12063c0208d7f008636744cf859f0bb617746d282fb03be36543c88d8b0e8624ec1b88a128b3f01046bf80431b3a320c023830105fe0e541f2859e933f36840208d7f008636744e1899f09fe27a42ee8c7b1b2e13246ab905b1ded17762ed85dd0ea916262c48da2a34306740de519f81ba3c2a89ec2bb0e7a0c1a779c5cd04023b9a6f9c67d04a1366637f913c8d73037407284388d6b03547ff43478d721ad432942c3868e292c6f98a4109ee29442bd8df314821ca46cc8a4f0ec6454445288a7147e12a42a38a4305860d441ae8a190cce4324776888b0c521a1c346886f149228f4156840b0e7a14d429c84b90976054c8c08892858736645278a3f0a8e290c45288a71de60b0c0a88ed11f1f194410f8f8f0a6946762028538a33712b4299518b8d8a0de43ae51879dfe01c430b875c9be737cc259918a9be737cc8c35135a26a21da834c73b20d1462634986010d7945e68bc8a3ea0871b140d39042a2bb197c2f590009f4319b43c04eeda0361e1273fc53f147d1b1e7e486c58d8e18dc3624e238cde124435e487d8b4a21f26f9ceed1b330d1c52586a18cda3e8227bc69509ed0d1e8c4915d148612cc52084bb09721ba437b834714a21e5c81386470d4229241e5834f147a0ecc7f785791cfe36640bf816d1be6388c8ccc1370239465e7fd8744a32b1cdc3c9518f8ba61d141d784fb09dd45ae3888fbea0170ebc235845e9f131a0c2d285ed2015186e350861a900f201c442477f911a211435543478d021dfc52282dd149e19641a3918f148628fc8ca8f890dee45aa8cac71f0e4e1c843948a49149a29041e08517232712cc2774f89947e0b7452791511f120d443bb88851d5e1e148b584b30af629027c4ca3f1f122294453916b097212ec0149191843e3b428c7c77f148a44be16e912f149d46361e0873b09dd24fe394893e868f1dfc52282dd149e196451e9189068e462e521915da2ba28fa1a3c6f705ba293c8a888a5114e12cc25c84bb14823cac44a879b0eee0d447c48029043e0d1a8c4c77f230f461c522419388fe064a8c3d16b147d46162f78744a3070b3c2da516d85ba45b4527516b85ba293c2a3855122d6290a8b6d16d148644be2a38a3e9ddb44bc527477fa25e293c3bf8a4d0e223bb23bfd12f149e0b74522835f10ea294439086810ad21e1444b883d0efe17bc7808a468eff1c8416e8a4522a21dfc3a2518183ba00a28bfc3511da145f630088149db71dc476d517b912e20f43a251798a9a291275bc4051d6d45de10a835d1da145d638d81bb22e70d84177517183c20c128b7c40b08bd44ee89d85b4a2db12cc51f855122d740bc51d515d8a8e14fc5228cc785ba293a3bfc507147d1de689d87448b6f1d1480385d285bb1de416e877f14710b763bc82dd0e3228dc3c085b70cf60d4c50c45b785ba1c6451b82af0e2e291c51f87791e6628ec1cd8711149a45742d186e122a21e0433d866d1432292c10681ad0bde45ac42085b68ef30b7438b8a470b461c445268719146e28fc370915106a21de48ae836506be331c50c8a390cc608340d6916b10821f442da82370bce17bc2f5827d14962fbc524516b8ed2454425087a9068212ac0a58537148545a67a7862d0675459e3a39165907a219219cc62f067221b216ec2dd1496458e336877aa2c314642cf506f8d2a3d6216eced71f7e28ec32d82dd149a45748a883510ef618f433d86731432) (ReplayFast.packedGroup 6 0x162630a912a879f0f642c442e1879e1ffa09fc13f05c13e3e1108f8ea22704ac88950ef8b4e43ba08fc131023d3ab63b88eac872b012c1ca51538e42484a318c68d22a50ce63188338a1cf18a487347fd8aea1ff23ecc6850fb1220e0fa8882873b0f841ce4b0b808e2c2a8b9c31922e50ede1ed83b6a43f103c90f50bf83c642fa893c13d224d07360f481cca1e30fbc8784ff98e463fe2825c5672095493e1f68528885b0fcc216445987d2116287dc20121f5366632b8d98977718e45dd51038636440a43ec68910f942b639e90ac815f030405750bd83fa42f27f3c7271fcd21ae393886a89031c9c240485b8e66216a088c13d022128e61618a3881a7034c9274ceb80ee33aa92fc13d21f10bae01e82ea8b3f0f8c2cf51b581a646d292ec3ed21ed40f638d903ca02f0f8c80b40198c76006278cc0391e3148e615c9238962b04b458a525b838e0c12823c573208d4966250833a8c4b189431390e4a2eb0acc18c9174a4af182c38988148c670d943c04455815a1a441b8857d0f1a2264798881704ce18cc22a525587ea14aa929c4051e59056e101815aa3fb0e948fe83a881bf037c050525187e214a2927c07721d61a9405a524d9fc2492e3528ffea4931c4c2e3426f843a09bc041518180924602923c63d08c9432e076812d2195491633886c08a27042c793801d23ce06dc785439d82661d0c28940038066200423f80030739490e06e9218a483035c7ff483b8c8e194423447b18f6220ea91fc6370c8e092a91ec38f0749481e9038ad11562153456d4cc1840a330291dc087010a194a2ecc0e5040a1aec15544598bb211641e2442f81be10ba91cc2b7005148de34b84010cde194a91ac15100512c2e09b8b0a8b1316241ce52338cde1004668923184d2035c5eb5173856645ca60dc6e10dd21d625efc4f10e6221a42774bd587ca0f1213cc27917aa15cc60d42798af215bc5ef427184f2191c138522f8b4a19fc7b747758bfa1baa21bc775086e2aca916c733242d489644e878aa41b0a3c1be4f9b8c021d7274dd20d086910de3ba92251f36481c5688ae724223a6c57288df0a6a1b8437484b9086e050c3ac44379f0e41140cc8ba101c610da915c137023a48a625d85349d371dd474d8ac3244a481c5688f9b09fe48a429a86e90f2548a65618ae90af63a8a74dc775244a3a6a81cc35714ed10de21b90390875489e21b843b0cea167a912d20715a2488e573840524213e6e8598e9ba40e3cb45684775a40e1dd42a6854b15b62a5c2028f2d1d353e1615d92169d371dd42a68acd09fa42cc74d8b070ad23a8a74dc7750a9a481c56d854b152e101479690b3159a13f42b18f9b15561ce43c78aff1f0a11cc74d502781aa3f823bad207157a153c5588a87080a1dd439c8535204e12cc55747758a9e2a1c20288cb118e063c55f85690a7214d40a586f70dd212ec2599225112a226c3cd87c30eea29c48bb815314463e3c769902b14b11dd61b787f50eea488a912c8930ad23ebc8428ab703be28fa911c36f2266061c52c811324430c6478f521f8042009425c81550a7548763718306a437036c90cc0791e153e160718f850945481e903853f0a862af27c4c72b09fe3e2290bc321060d485632c9132a4271bf477652119566483e2a88a8ca41b19f4785843ea4171a4c2ef52098dd214d2813cea920c6409c3c78a9b15762adc55c87250a021bf47c4520795ce151c559520588c231ec8f78f170d3a1192901c3a523de0e3c22f40758f5a01d2900c3c323ba0f1a87fc0ff21fd47fe03980c1012147f633a85c6847f08fc32951fb87ce01c2217c42f01351ade35b8622a39b0b4c8e64253828a14aa124c2490c7e094a2c4c5890a1d47e61f783a8a3ef0fa41e351f5828e1d4c1fa8528a3e7036c04d51f181b63c2a8f7c38d07c60e9203ac07501210ed61e883b4a3db081c03851eb8c1619ac35f51e980ee034c04d51cb81e2472a8f3c00f002e01c28f2c00d002a01c2173c0f502150b7e17382df0df1478e2128090a3c30194034852aa3bf043478e80f48fff010c1c387fe85d3081c30f42e1821a0b8417486f8a3bb1a742f051db80f601f432945c187de17028d0c1f523414726017812d07ba47228ecca7914c20d5457843b7870e17441db51a38ce2468a8ebc13b213933ae0698f0a974300d406d8070972f0f3c1c383b5073a200c40644298dfa1dda1b3c3670851156e1c883aa8aaf155c5d0855b0a9a153c5cb45578aae2e82136cceb04da47542a88a8aa3ab2ac4136c5470a922a1a134c26904da194a8e9c06b00da176c31047a38f461fc418951d180d2019c1d480270381473e076812d098e2c560838b150a1d47360f68312a39705040854ef580d23bd2849c20703fe171a77dc4a3093a3396337843c9983039477d4c8980660f647d24c87907e213a63fc07f1ebd2eee3258bba980b321c6608ce505aa3222601c0c318fd2efe33d86df21252eee12890dd049d2ee62d48bb9180a0e6c5df85e917752ee62f785eb17720e6c60150bf85aa42fa8e4cfa50f72041a8e3c0d3238b01dc05a51c3807200d412851c1803a042a18acfa50e860c5286ec5a70b5a43728dfc10b05e146f61f683a8a3770bc41838c8b826a03bc0854c87a376322c1678c86a3770b441698cc2862b1fbc18a4cc5806600c466251b9818e033c63a51b79522)) (q (ReplayFast.packedGroup 6 0x12a4413883d09b6408c6215385907a1c0439185ed20fa12f43a250c986ae4322827c2af209e44ca9c1c211051e44629c0c65710ad4dfe0769112a6fb0dac8aa537b81aa02da9bcc0e103ee0aaa9bbc20d06d609fc828509786d6425a876c2bd21d93d6679686451eb14dd6328840f0822470c01453718bce4dc29b9c0df25761b0a9b8c6eb15c14dbe546839b15bd4db617186f8a6d70fac22f52898ede12cc39f9288a6d300e401b82f4a5131c6487e4135826a4a229b3c9470fb64bca5aec39b16b9390e72183ad07d61af29b2c2110ce20a4495453638cde3e2a9b0c697090a1b029afc68f1e9d12e678184b90a754d7675789469c271cf44b14df79c4e37dc0af8e12a6b707d40f049f78af627da9acc6810cb2406a9abc5ef1b324d562628744a6a71dbc34c8f10a2d31fdc44b9168a1cf18bc87353518d02454a7c5c6991f1549b634c926ca69f16941fe92f6a46748cc4ac53319cfa363c0c08deaa60312149984fcb82263f2a86dc3450ca542ee24290da897312e425d93010ca53bee031803b006a017477d90baa69b12142008438a693044c9a4534b838e4c4a9a4c30f1e3d451e0459146a5d349541fa92e8a68f1a6c2ef50d38e4a434c62150718cf62efc838534587da0eb29a1c6730b994d0601d80390b994cfe06a8bd6a0bf12a482f5073842241cc95390eb26793dae95381d91ed54cf60ce824ca67712443379339880a10ea99bc55115314cd63a284c50b65040608d84b702014cce2fd86eaa0fb169483e533188021a5c337845f19a2167c99884389d5b1cfc7565331812a025c05a47b78f6e2072969c43b25a610f2997c6490df14cb634e85dea6571c1c3b192df89524b7a36ac62f0daa0cea994c14d15b9452e08981c70619076e0ed914a873f16c41cf5327823a0c1a94dc71325354c96370853aa647151c56e4ee78bce0e5c77353218e5e177a98fc4450ba512fe3a284bf1b314c762f386eaa637012402585e4a59319fc96453199526494c56453178a8e2b5a98ac19d03c14c4e33f85ed0e461752988d25314e54c3e2a88a6ca61b052c0c6530b8bda1c8c3a352cb829a4b2a3ecc1c70fb14c2634186aca5bf169496f530781ea043a982c14b2607102c29c5301843a086401450ffa1fe055297fc6630b654bf639185d2a5f7169434488569107220c17652f989661be297bc6891edd310e3808c42a5671c0495952f58d064b92979c39b1b314bc61d4843ea5df077c18252e78bde4b9a94bc6eb252e3a9a976c6a508bd310e3928c42a5d701b4974c06b0c454b9e32e85b51096202c3eb8865046e18b435646d38cba06b42f7913f0b6a1b4c5e152e588de1aaa971c6830bde195c1cd846f1b324b868a086aaa5bf1cac43750559e62211413186ad038e415296ec1c7061e0c1231ac80b0c694b6e31e865104a14b1e20092c6a5b300e401a8248a5af053456d441988321aba96ac021004a055282fc72520bd4b4e24683a8a5a340f449d83ef07493c3e3378f0ea59f1cec4b1409d81ba0272966c66910ad4b2e255857307fa14ca7c6c6831f194b262f686aca58f120c2324c618a6e14e437b86510699316e6308c5198a217ac62c44338bde316a215c42b0866194a962c8450d5d44fe32b913ea587476c04d52c1a4a6055a95fc6570bde36648a086aca57b1ea442052bb81ba02821d5c6370c8a10d21c7c38f07554ae634286aca56f1cbc2f0529fa5364a7c1d24f6780423d9a95ac025021d207e028881f08f94ace39284ff0e914ac602583bf00514abe13982710d4a3f82956c13b023944660ef9118a13f1cf484f4f099e1214d2627c5ed189d4aae12791e904e14aa612791e920e53bce8f78ee707d23bca443c8870ca214e2953c2731ee209ea952c2c124ce0d3a951c1d904e13bce77986211dcd4a7e94d806f07de4a7a79dcf3b03c14a860f08302a53f06f42e350078e4619fc2f685d5200e1d1a94ec767095621b27c4c7011f114a6e2e68ef303794a6615d8fa90966054c25c889303b200a28dfc66f0d2e10048a2ccd108be33ac2cf8438a1b710043378cd119d610ea774c2b5228a03c477490db05e1451615a9145037e01ac0ff91bea52f081c1f48622a52b0a8c949c6710d8508b63d288450b6a08b4356529182720472947c1df0e7a1bac18285e7061e1d1a8a5c69f04e6452c2f0528d8bce1ab2945c21b1e454a26077811ca50f197c38285b4a50b1044014528383ba0692940c4b9081e14d2784c6f30ca5124e2498f08a4ff195c2f787a5108a366420f86aaa4f744e44a382810506226493d8f31008200f4133527d86ae288a93dc94711321e946cc8897107a44e42f7872124ee1d140998c890fde3c5293cc69708c949de2f79275a1ae251a8d9c769236544e63408657128e17bc89c5273841634427dac69f0dd6077c2f38fb4a4e3406c92cc8850c5a4962937c2151da1305660a8c46a4db084433886528da315d40a6878b0f1218b431586d1106d49ae75386eb07d20f0a934ced31e924212933c01f0046055a932c7811dae498e31b91678db61e5a43dc7810c7a21ea8a4d1670d591ffe1a987fe8427007c1099148a4c343044a3521386b2082c13f8ed31a22223e3eb888ea037406c7a74b63892e2d8a8aad1331f6e421a895c2af06a645523ffc2af041a0cec3fc87f70faa1f9c38681ad1a220b6413e830f06f9) (ReplayFast.packedGroup 6 0x1da4347820f10ad4ff63b4820d0cba215a8c2c6ff23094f0e3b593c2a7f712242ce52a984224aa29fbc67105461944322841127ee093a9fcca2f06a62992870c4891f2d20ce1518249247e20ca44ec211049520ce12590e125291b464198ecd0da11e761088699052209ca315cfbb113a1fec3ce84ad0ada1e343158532a7cb12449f253f7a52a126404d53f58bda21f29f9c66d18254fc61e084f8963b1a5c3378b1ca7df19b441553ed8d1a15c43c64fdf8a6e14e43708fdea7d71a342bb878ca7d34a5435f860516c54f8e34793e2a7cf18f432286bea7cb19bc7cb53e38d1a2cca68ec21125b219c434c8f971056092c68e93e2a7bf4f7c3a353e384022d8a9f0c4910d894f7e2f38b630d894f762a88a92a7b71f7c14450998a8e29d2203c27f21310e8633a8407074200a29ecc0ad0afa36421d0c3a108694f5e333901aa0cf02b483353d58c4a406a8a2c40122894f261b187191dad4f0e3529070a59b4b343bd53bb8d2e48ca9abc70126ad4ec633886be9d9f1a4c76747798e020e6c3bc53858cf61e02116c5ef04593bee337803b006a4d3477d52b1a56217929b8c06505554d8e0a18198a6a300ec01a843c98930a3c62452f3a6c6251a966c6e10a6912fe25f8946a51317ac8afc66322bd46fe0118154a0470fe435590230899076e10c81da9dbf0d6480d4ecf8cd64d42680c20f2065312610891428ef317bc3bc8d9896b71da410688dd87f24b3246cc4a909fe340443748758b464af478d46d98bda174a297c7211f310e6636c839909562d6c3808a771d9e45dc15d835f1fea30741048a29148a297c1af852f1e022b7a297c1ad0cc6168c43a8ae90d1e1c841af8fa115c63b7c29748138532256236ccb5b073212ac6248ac309fe4204574881314be0abc3a085230ece1c0436c8ae30d024f0c49f836d112e291441e938526e2310a36cc8dd11b21a9c7d0900d06a20d9456f86d9145131264098a5f055e237446c873f073212ac5ad87010f262ba49dd8adf18920d441b28a290cc64ea436c4c499026297c157839909561c043b387210b461ea4420929d10f2312283bc2a312b131263908b5b0e023e849ab8ae290272d6c1b182b30e320c641788c8b05de0c0c83b85af06ce3c622aac485237d0e665ad877318924ec494493c915861a042f78657188621fc43b87a5108a3abc9798d990d5a1aac795839901a211f440d88130aa94f4e2028434a79f0abc86953c9a1022ba2869c7010952434a944cb5b18922b449d885af279e4a249e48a7714be3b3c164821b128e4f461b88a38a79f2d6c56893b10b5e4a2462493c914be0b249e6c36f128d4f2e2d486191a4d4f265688f5915d14a2639f82b30e320c641b1928905e20bbc5df8c8b1e320c229e3c65704fe423c3e9c7d31a214cb639e932ca3e701e48f953c5855e0b6a9e1c721128e340480153c18e2e3efa83bd07715bd4efe1b68946a77b06b4847884705b54eee8068b5aa0ef2d6c835c6730e2e41da624d3b1189241ac56853b986e23d3a835d06b15c62d6c7d0835f14ed451634b8485228941ae8358ae316b64eb61b28fa0a0d72b8c5ad866d20f21dec370906a8fcb0abc10681ad06821f9416d506b8eca168c38088d911ba28a452f93ad041a198c0d684a915863b1c550868d0a6a0fdc2028f6f151a210483553b786de44aa9dac6930e7a4e1a624d3b3210231229d9c79515d13e5e14c8f96a7632d6c8068ade9dcf13fc2548701104220f477384cca75f0abc39090e586da1a3c10790e49dcf3b9c62152e7896642da7a0d23b02a93b7e13f913f058e4b9a164c5ef0cae1c843808899112e12fc3d2883d0b6a0b243a3452f8eca3b7c437852f1e814eb61a986d8897f17bc2d187210eca1c0444c88970f4a20f425f886ea75719848358f1b034e179c91f86bea7531c843b285a30bde457a3f5c7650b4a1a1c76f46d9855e083439087650b46198c0d687ab0db21e943ea87eb1f76423c688823b05b20cec2f985f101920c441b6828aa74f0d049d2c4a110814e66159831906094e2e0e39006a6c72254765912aa6a317ec35f50338d220fe47b74b5b96b62b9a774c647049d3a0e347915296ff19c41264b5ba74a4e2c9038b5b16fe0dc415d876f2422237c56182c3080a45dc2bd8ff51f5228a41a8815302a2199c9a8936296ff3a0c5ad93a527161c048bb82bb158628a452f857b24d23b4c5bf82c29d072d6c60ed03305764e341ad831920a640ac36d873d23220d24774863f05e23cec645830296b74e2c9cc938b0e021c849d28c1d16b613fc3a085231d0530769c58c1d27330dbc53b5271a2ea28a260ed38b274a0c641598701273229dc1ab8667219243345228b7f8e42222c442883d1d5e4a3c3c48f790af630725adcb7f24e22d6a9d2d39d240d4e8e380850b06221d229d0c67d273f0a3c1265285a5024a1429a539da4a648429b1c8db15c60b0c7af9362a7370c140e39392a73310dc514836106fd4e5e0ec92a6a72b1a342be8784a72717ac435501fa122407c8c652f78b4a4bda9c5d38b15d14e462f5908e8baf1a1c2eb47f386ae083433387f2a4e30dbc1aa82af0c4a49c4899538f9d8246440f0538da2ee0aec1ad8883863248841828c8b11054c9e035831d264d4e2e39c8ea9232a1e3c5718aa115863e243c88ae0987b17bc61e538983de170a9c3c72509fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c0528b9c81531b7c51f927d26a62ae2052c31927350026a3d944928c606442a785e3112e20f444c8453001217ac55b4009a8c65124a3d8899112e20f42f18191112a1e6c2a78c4b0a861c841b8940708a617cc2f3865f0f4a168c538835727fe2ae4107837128c61c84a2482c50df61b6c34989630bbe071c1d78c2710e6115405480a5051a1f7c3ee87cb07fe00241c481ae88a7512432f87a528c61c842d182c50df61d1c3a292870b6604cc28681ed14e207269ff831307123fa43f641918bc651ec44d87c3112a3b2c44b883d104e2264422881728921c6c38a871916fa2e2c0c88c0703921a4c34e8c0b18022f2c32b94148393083c1b794630e421c6436d81c90bce17842ef81c7075e21cc22a8bcb21222fac28084e109b605cca2e41c9841e1a3c1b78719136626dca318721058a1bec3a38745061e04cc28681c9038e309c43981ef014a170a0e4c71928c614045f586e30db6179418483af0782044c5e580ad08a6164c0c54191a8f6226444b883d11361f0c2f1871916fa2e2c1b789b3136e214ca31872128920b1437d86e30db617ac9c98ff9218a1d140e381c9061e04cc1e9830902260c4c3f78fa5032202940c54b8b8e32214ca3194490dc61b6c5c58c07177b4e4c96e8ff897171c64a2a8b3a8bc751ec44b854d0bc6518ca24883d0e423cbc2f585e70e322cb43758a4e965b1c6457c45e38db61c64a31947b112e51242a68721107a141c8c28f2f0bce17ac596836f0df61d24187889b0f86226440b8f310dc61a3c1078b8b0a7e02b48258267038e178c2f08c35177a0c242028be28bc70c3c38c86e30db619142f18c3506122f8e089930d0a71178e18786e30db6178c1d7830908a6044c2c8818a97175124a31947b112e20f43908f2f0bd6141c8c2854d0e322e2c5f186930d3a2f925f1caf50d2e2f8a5c5d463289251ec44b883d0e423cbc2f5854d0e322be436d871928c651ec44b854d0e4220f479785e7270e2b348488aaa965b1c8453d8b8b0d264e1c2f085df0dd62e040e383af165a424422a8b72a8f7518c3908faf0f1242141b78a7b28f61534a2a8b28a8f71c64a2a8b2ca8f315a48424f498e522b2a3c5cf490f15155683b8554a8df0db43c545558e3615524ecc6e30db6125c58589d916c50b7e38d87150dc21b7c36e86db0ce20a8c96c838505be0c94193946f247e2d8c24b86bf2636187a9d5c67105460d849d55477841a0dbc19f5461a8c22aea821c3610546410ca37514b87824fc481690ad02361022868c78b0f1218b486844e3a296138aa3ac54715754c069808554a8e70fe42be940528e32264842546f8ce248fc36142b181da0ac47614bd197a238da844c7650d1a0fe442b87f91132422419d546d8cc6215a441c6e30db6220aa31c71528c62aeaa35c31906f951a634e871b0e2a1b8436d918d0782145480a54678d021e2aa31d4670a8e518c38a86e1205e2b62a31d46328cf1c6438a8b02a8c7518c38a8abaa8cb1b8476254638e2a51862a88a94a8bf17a478d54138bd2504a98fd31f0d55517636b8342a8b7222c41e888d10a61c8c37d86e30db6175496e8746a8931c6ca248ab4a8b31a64787501f8df61b8480f54578db64e32a2ac31928a71b8c36d92ee8b7b427c2de8ea68baf010c02085d6a0433fbc8105451a3f21b12a27c35b0691513636d8792a8971e74338829103a61afc36183f30c3d5126a24871b0dc215442a38ad3205e2a3a804c723201221aa9a4c6fb0db6209c41e84dd26921d22a24c7190e362bc2a23c68d0ae21e1295fc899112e1e9441e9356981f195c2f78c0ea1af1c8486b852e981f1ab495f8865098a20f48c24c019816303c2f78c00a4b7496c9894c538bda17a46295445859214ba9abc72126ad510e28b907e9fbb01fc7ee54418d0215ec3948784a87f0f9c1e3428b851607bc0f88746a87b18dc3cb4f738afa3dca8f6c3f323d950ee2b094398e523e62a1bc713286b0c843998758a8671c843c254318a2e166aa17c7110ef550b609e8108a85710042428434a06b086c81a4ee381163b8aa10c66f284150a61fd88568da30dbc36853918cc64e429e5c5a727954d3e3b3934e9f171dc47c5439f87b60e7a952c21f25493c3e3b78f0ea4f3122493c4c4986c231229f5c72927d53bee6158efaa14b1c2c85245d78e4e175a9a6c66f269941c63b590709e371c2c78d5283857a4a0a847c663211d41fe399907ea0f319b483c515d8e0a4572800c6ff20012276147889c9787198c84781ad1785509ea13877b259a1b6c3228796a84f18dc31e9209a4121e5a24ec3f10939509634a9167a2ce3efa8a6c20f22994d1e39a93468807124421d843f220e100c8fc8e22a847101433c92cca8431244361541f8a962952a0eca550aa229a2a0dca550a8a29728a1c1fd070910be3399340842f0a8c1b0903d0376450c91f885f042e10bc94a54198bf61722a0bc4c51b99459632b85ef230a4594a0ac68308e61aaaa09c67f0d5550462f78af2a81f083c19d4f8d8cb63e329f8c73b27e10e9e1c683a6a11b3b2c7b6908c938719c434c89c2a81b11cc357540b8d021aaaa04c45704ed237634688dc9e231dbc2d4869f1e21501e4a38897107a44b42c69184835f06bc2dc508da11a14ca9efc30f064a0c9c9ef53f7a7ee14d2a02c5a30cc24ffaa01c67118255006322843ca7ff) (ReplayFast.packedGroup 6 0xdc42f98899112e1e9441e901f183a2fc45bb85eb218a4ffc2d9841b172d17ce34793b88bcb1c6400185e50aea2fca2f2c719000615ec2be8beb1d8e2f2a285c50b2189178e2f19455156e02ee05d8f788bc7414c1b78a708b8715ec2be8b751d8e2dc22c9c5ef25c915562ba857d1789142e1d7889709de20f480e45098aea15ec5f344558d2e117a229c5eb06a2516c625443186da44e21ffc23b019208da19ac189182d0b7e74f85951c510a362a58a968513141c1cc41c9a7ba2ae2004c6631ce9000e60e800300121c6454041b7a57e14ba0c5c65f0e42062a0c4c6931c45000e00480030db606240db938d14f506dea3194490cbe1c8437d818b8bd6062c7d7418f8776117a05dc0bb112d029634992cf0bbe071c052418b9132225c3d2883d26690626a3194490012000c39086e10db651540c4938d1d8a062c3c28897257e29f436d938d28c61a4c9c39311261d062e346868f164d062600185470012515c53a41878dc21b6c27740bb907a3d1ca3194490dc61b6c5de40098012518c390944906de02ec8328c4a817702ec1b794630e42512438c86db149e51549cc8af9038e17ac34385d51ec21e3205dc00928c61c84a2487190dc21a3c107836d0f1a226444a8ecb0f360cfc0a58c4b25ae3b8454b940507ee14ea004d4630e42072484588990316000c0c484ff09f61c64a2480bb06de168c37081b7031e0024519866327fe2b341fb8187029614ec96b4187a116226c3e186e10db6061c08984f2822b102c93c4009a8c600240018399017604540c581b7031e1c840e4908b11361f0c44c87a5031213fca2487190df619c49d58c13159a2a5c555925325ae3c120e4c1150e3202ec1a881af149d06de1a88319070906260c4818b822a0a64151827d0e325124a31800300120e6405d836f0e42168c5278a33229a1a3c845866311324ffc79883f721864144051927915550626a31800900060e6408a8719289202ec1b783510e421bec37186db039215549f2942127c61a4c3c68b2d1132225c44d81b710a6209c3e1830f27260e140e3818f0612044c0c3905f031605340c48acc845b1a4c33892d927d1072608a87192892000c05d83510dc22a5c0d78545149e2b6ca398ec5155506de39085eb0d0e1d2c860878c83131c642aa925317ba02b45a04115a892518c00181890a1602a4a3180030312142c38c8009073202ec1b7822d051a225c0e488271846045482f41898e325124a31800300120e6405d836f0e421c6c38a82c50df61b8c36d8189051206dc18c822d1132225c3d28827051a51540e48b471846417c25484db02260ebc18481c710e6028c0568be50d3a40542ef84870bce118c78d840117810a361168897107a518c390871b0e321bec628874485131c64a24946301760dbc36d9139045a2264429828918b24e4c0e39398851302ec38c944928c6000c004839906de44e41168897104e0c6439086e30db651540e48b471846083c6138fcb20bd062638c944928c6000c004839901760dbc390871b0dc21b6c27d84ff031244e4611822d113207244298c5918a21a1c2e983af09dd08b6a3187210e321e348458687168e515462c41898176518c00184ff0e321bec162944900120e641b781b718461c843c48899112e214c41e81c918b23fe47f38188839322547b6889928921c64a2a9469168e2f949658c3724a62f041fc94048313226c3e188990f4a13fc6118a0b140e14243a18f151e361fbc5e08fa524a603340628c37029a06220dbc7210a5e195c34084bf24ee44b444c833503de3c54068822d24f61fbc3f08288835f1c6c38a94550d32512c44140bb86de518c390878911321e9400186fb2892197c2a8854706a200241cc86e1035e02ec821849127ee2a2a05dd46300061c84a248789257e4c5ca3180030e4251243c492bf112e154405d9318835f518c39087890006512495f855106ae151c0048399145e289c38d86e1143e4a043378491080a3b8420184352486514205dd46309fe12a49a44003a8c61c84a2482c50df60a3422a80bb08a606dc0d78b1906de1a0400141af8df65124a318721051a115405d8453036e0b141b7878911320b7c0d78ab900071c843c488990f4a197c2d180a9227249dc896927f1b3204cc0f780d107ba000c0e493da85bf214ca3194490dc61b6c18c9383060a071c9c98ab6836f0a3405d83512892518c004843107fe1e9422a865f0e420dbc3c48897107a2acca3194490df6288c46388cb0ce20b7c82193df032a12444ec81b710650ffe390889907fd10c6a3180bb051a512439082a306de1e2444a879b24fa312a05dc45528c60a34a248c1d161e164c1a8843101762dea218c65f0a5e1a042f788990f4a21146cc92870d561ab41cb841f034e11ac13e8b6d086219f421a40bb983a0a340048b790b260d4422a8b0f0ce20a8c16f8c13032e06545b88d1d165202ec7cf4593a8c6512432f87210df61b8c6258eed11161a1c347883d14f64a3c594450d86ae29c222acc1d14e2518c14694490e420d5c229cc4b110a3abc1ffc36f0f110a3638c8abc835f1a043478b388323414c16140a98e4214bc86091848013307400440a5875e1152004d44928f6226444a88530f36178c0c8854f1896002453894630afe1c84a24836f280e0294a2a8a3e814b1c6405280a9240d0296a3194490dc6)) (q (ReplayFast.packedGroup 6 0x81c1f7861e817702ec3a34c4f83f60782591c3f5161d162661b8b230b112e3e74b8b8e8b13313c4f88c370dce1bd41838305026e19042d386390b521b0c35f83f301c607ec2c4861e989f30dc591838298470a646114b8d85320e0a5b4c6e70dbe1d625b2c36107092c7e2d385ad007207f47eb81be85b30b6458f8c3716471b9c37a82a705323bf41824a11940a17ac5084b2185ee0c1216cc2d9163f179c31c8c370c821afa16cc30f189e30dc2d385a904fa315c18c837305462d945b482d9163e0d6467c42d9964617ac53d82d916412c8e5918b8d05b30d6416c4c578bce355a627c6df0bce169c62b85a918be17ac40a8c64986f1b7c5808c370bce20546274c379a4e340437386f5186e0c1274bce23164a0d4c6614e758c721b7c3bd4c379a0230da711cc57035a2c926abc6df102934065808321189e4f2a62ec6e70dea0c1a62ac1fb1df9313e2d48c4f0bde17a462e4c4f8b4e16a46278c5498ff1aa467047e983fa06fa16cc2af0e1a08340d68d110fd20b62631c75907ea3d0a628c0f718fd30de37385a70b521b7c30c81fb0eb20fd430e4c1998322b9261ac20b278d2da618e83210c72192c3208ed106e61afc3618b6787e62c3a5b2cb6916ca17ac5b34c338c7e191c35f4c2795f62c142f68b0098471a647a54c1987322ff2600cdc71b6e097c6ab4bf3a32a2afa5f8c3f116c614aa5f5c3f11f992f9e7258e65045e353a5f2c39915c92f8e31b924697bb151c4634bdb8c6e50025ecc35920b52f4e2c8858f1d392f268768ee4978b185430b8070977b367c225c44b1d2d111e74f8e99088e368a5d5c4b31efd2e9602d80570a492e8e34b804b008a1004775463187f218c25cec68d28652e5e34d873526351ec61f383f108bd154e30093208123131c04887b10aa52e568408a7d172a2e5c5d18b9d0af6308a5d1cc63173b0d7c43d4b97972e2c02109c35f1fe906d633b81b504252e5e2be84b31d8a2a9a5cad08116022e54929857d172d26464c8898f00512e5e9ee8ec717912e568408ac90af62c025c8c483087d2e2e33e8eaa970b1cfc15e86f889af134c26b8df89707026c050867123b52e0602591fa9317194431f935085b70ad4a27422184423d720f8c8970fce22643ea87a50cc6083415783530e1a06b4847823705b20ffc16d85b907b607c44c54b7781fa055a5bac357041a0db45b9c68f11212dc61b28f329697199c76f462b82c236421a1c56d095a18ac8468343112a18b43c64b479ef22d067b0886a967f0d84a354b3d8e5215ec3c64b378d9a1dda4dbc72b136d2cd63b7932f0a752cce393878c966307748674b2fa2563b349f54b2d89564092595c27f1f192ca62d19380964f083c8288ba71d6120d62d1865f106a312a3cfc79f06812c3e2d485a70c3d22464488b0f0d9a438a587cf4f0d922242505c6590eed281e366834092c708444b142c18582087c1a749d9a3b602624dbc6891e7926ce3938eec92c71a8c7dc489b80f200a2441c76f25f121c61b2938490670dbc2be878c8c4b18949ea92590eed1f860018039006e0bca3efc003056a4da483447c18bd621f2001d44d00051b5e43886d70a65170e0a683fd1e0a1f047b68ecb0a661b5c76145558e4a0ecc34485548007000c2e147dd910a312a3e5c7251db91c6e1878ff88b271a0c2c9450989f6165a004c5a300110cd63b48d008007000c19a93370a111c660cf82228e2b1c8c8c74335866a14222f2c66f09224f4a11ec23d233d170e0018abe8b6f1c94807450980061c64583433580061b84817932281773fec2144003866a14242a880bb0b86102c00186e1205e15f45424335800615f405d850928c6512438c85b7183a0cd42f2840b0b8517965b98be50bc70dbc9b3433581761b8419a85350d3218f4328829928123e5a19acc1d289216dc330800328c615f439085a30e320cd45b98b330b860fdc9ff88990be5170e370853501750cd619a8c1d0a1251242db800301761b84a318569073215ec38c8bd31702102c86f836f26ce308c93c807f02aa03dc36d92208b6f000c05d86e1205e15f42bd8719172a3b1c5d2450b8e4216da229c551205e29b219acec7017506be1b78357203502ee0018575183a02eca3185090b860cd4a2486db165651549cc8a7b038e114c9c981af109e214c5c1883f10fe4d5a05dc36f28c614240018569073215f42bd83350dc61b8436d8b4b0176178c59e893316622cfc28594688bc70dbc05d945515a9170e19a87191682414ca2a8b85186a0dbc05d450b8912452a19ac50b0006518c3908719066a15ec2be85f318322f7444b883d203d0cd628585090006518c39094490df6197c2b4857b0afa17cc1cc8899112e1e9441e8551257e4cd42f385c3203e0cd45d1450b8a12000ca3194490e361bec285865f04aa1c842be85f31132225c3d2883d0aa24afc99a85eb17b22eac9808c328a17000ca31872128921c6437d86e10db630d42bd83710be617ac2858c188b872e440c48bda8b6f49848c245b38a8e2b022aac5eb0b6d114e343944908a6518a284c00328c61c84a2485a30dc2178c2f2865f0a1215542d9868f06da3d3c44c93ff07ee14d22d9c57b0afa2cd47638b2e8aab142400186db271a170a284c5e3000614242ba8b368a1314242ba80028a13000c28484cf28c61794a24865f0e42168c37d857d0aaa) (ReplayFast.packedGroup 6 0xe9e108867b238509ae7e3804500960e9c13589971d72102c20089e712fa15144de426b9f8e0e9c13543b780920114328864504f50e9e1d383b70af615f44c143b780960124023873f09f21bdc18643a78096012402286a5107609ea135c04b008e15cc2bc89e7175627420e6c1fb07d2176c30e41af87c60e9a0a7d0b500060b9a061c667035d02960fb830281332f94559407780ee29dc04c8a73014a29bc5388ec70a7e29d204cc07714ee026427e8a7081330734541807714ee15840618a7d029e29fc054809914f1030e03b8a77014a29bc04c80c3150219b45388fa106ca451408fc54b14d9026603b809914ed029603b8a77014a29cc0a78a7f0a0209ac2298a7d023e29ea135c07714ee07345418565029e29fc0528a730a0202a41db411f8df6053c53f81cd15060294539872900ee29dc2808565173a225c41e87450bce1d2418788270dc61b6c34985df075e13840898306814b01dc53b811f04d6114c53d807714ee073454185650df61b6c3908b9d1132225c40b883d0e8a179c3758a39209602945368a7d08e6411c2aad25314e9114e03b8a77039a2a0c2b286fb0e4e053c53f8b9d112e20f43a285eb076f29e404cc717013109ae03b8a7704d6047e08f8a7e84d701dc1448a7084530b4c6e041cd80ee29dc0e68a750a7e29c20e6ca7128ca29bc03b814f14fe0a243ca8a7d14ee1534540871714f23d648b2872514e5053e03b8a77023f1c4404cca810a9a29c203bc00314a61b6c03b8a8301862a043888717284e29c453f8a7914ea026453e94250a8a29b2061ca710dc2030a03bc6e100ee29fc3888a81018629c203bc07714e1033e2f786810cbe1c847cc889922a6435c3d2918280ef01dc0678a78817f151c53a9253261d01de05f8a730e82000c52986db0b5e1c7404c887114fa287403b86630c8a1a5c34c86931e5a29bc16e8a7b14ea082c9c8934f108102fe37084ff019e29e405f85770ada29bc7628a74819f1b8438b8a810187151c2298a74817f1d0400186fb0b5e02a438e8a7d00ee1a5c3498a6f0aaa29ea04cc6570bde21c450e908f10161e94432887f0f262a0c3908681230a1aac27d846b0b2d01de38b8a7910e22874331800314a606b43b2866d0b4629c436f86dd00ee1b0c35f8c13284212642f3915714de29b47218b831e361a341fc839b108234d471682291edd01de38b8a7910e22874331800314a606b4336878106a229c436f86dd04fa276414c840305ba29b41058bb32149013e32486390879013609e81988017031c005804d18d205ac63b404d818e002c67091b919ea31e40618c6704d631bc0268c730ba201dc0228c51009d01de62285a70b5200e44f785b118d9013e063800b18d6058c638400b99c2033c0058c03013201141358cef19b2013c03b8ca902c633fa03bc5ad0b4e42f466489b1191e42fc1129242809f033c00585ad19c2169c85e8cc9180609ac66c819b00ee1f1c02780bf221d03a63e487ed0625002e061800b1901013622d804c8017002c373889b19c21bd4135830c801701dc670800b1ee101362d485ab17a9002e022803500ee3d7c0748ce119ea16b42d390bd0882116c005804d02ca32ba026c5ad19c2169c85e8cf500ee011401a8f5f01d2110422d800b02ca09ac62286e70c82192c37a85a91942327c65383b7033617444078797069e328c53d87cf023e0db40e6400b8dea1b7c37386f3166a3384135804d188a00cc32585a70b52336c6658cab1a1a347c0cd83870b6217441db8c2d101a002c1a7814f171133d61f98cf499c3033467043d587aa3e92684c0750f41340657c8ab70a8e2b52679caaf156e0ecc54d4c93808e324a676c70d277933a60978ce89807033c6014bf597ee17ac5fa4ccd83de444a2d9c5b3159931166848ced24ba165c66686390c821af47398d2719e631145724ced99da342267ac5a70b521aec7a14c7f9a4e31fc68a4cf39a2a348c2c38d1a99e304dc84e489b808e03dc44d4ced87d643da66bc145033133362d385ab23f13316023804b09e9330e0598276996b0fc42924b6986ea2da2622c5a70b523112649c0ef1ebd31962d385a9236d318e8e08f0a913716b42d58035113509ae0fb826b1df9317e43c874498af04ac8e6409980ee02625b3c1fb16cd31563568f57141530de37385a70b521b7c6318756971f29ac5b5cb0706aa2a0a3e2c7c514692d3655f8b070a9a2ba2592cf030aad2c361728d968f8b2a0c1ab8b06823f39d408f4589a11e4e94895456ba3ca3c2a16cc3f505b10d361038b6685b30814587411f8b120b641038c370d4e190432585a70c7216a419083190c3e2d9c62b91ad07d20fd4662856b164a3b441a687c5198633bc6788ced00863e5c3618c5506f2335c65a81e3023e1114679456b8c8218e41b986c2869b162418c8b6b235a30dc32585a7164a3b445c742d98b120b6461b834d161a0c642b58c5f19e92c362c482d9186e192c58683190ad633d476887c4961b162461b864b0c720c64151856b235a092a1a6c589186e0d342b5c6410c720dcc35f434d8b120b6461b864b0dea169c67a8c65235a33342b591af069a2c943e28e2316d51f1658687c4964b192c31c8f38961b0d641ab8b4c8ad70b642c491ad199a33d4325863918f2094411a8b25161a3b442b54c658632162262fd1ad19262daa62bc5a70b52))) (q (q (ReplayFast.packedGroup 6 0xd4108939f0c7a3cb2063c0c7113622ca063c99712da231c01580c7035a154411a4389806e00d4695822f1b6a0a644774235831608d44f989750e26247a11ac96d0ee6062c01d855900a619bc4b840c7818e08ae02f805d00c2018c82d40c7a0a622ca015c99709b225b43408667118e1c1c0c587410eca00dc01a802b007634bc6e68c95046a08bc1158dc3141636dc446837306ee214c42288571b7636ac4748389083a07b409780c70b620f6c1cf8809100620e43d085d70bf125e62508eaf0ad20dbc86849778cde014a4b6c8f912da1a9c0c58711085e003c030806320fe205430e8ea7222e1c6a4b6c8ef0c52062a4b2c00306521d5a48dc923085e246a48fc039007619d42e648e98d021ab2314c66d285d114e10d911882bb057477643a7807200ec474426b80c2017c02e806302ba13644468885108a3abc7d7826b074e1a04a1c891504223ed21d3c18b183e4e0c48f426b89b224744e48bb5287228020dbc1c7188d062e0c5862909b2017c02e806100c60574229888d110a1e947578faf132a269a0c5c62909b206dc13586fd00be017401a803b00c2018c0ae845303162214757852f173a0e9c2f386eb140226349a6855112e50e9e26c81b704d61c84229888b107a22343d286290dfa0e9c9aa92fe8c53136402f805d00c2018c0ae8453110a3abc7d7806100be0174031815d04d613640db8453110a3abc5ce852f111620f437e87210c5225b42f3874512ca19ac99989a7131a4384144496584d61364030805f00ba018c0ae8453110a3abc297896d0bce2e74445883d134627bc4c48c431f062712229c1b7074e199c13586fd0eee0d447608453130d18a6030805f00ba018c0ae84d904d61c843b2852f0f0a2e744b689ab140218a44c785e70e7a077c4498f83273225944e593cf12a125b601c803b0dd628044f7866b0b910e9e13581b709b2017c02e806100c60e9c4888bb50ba226ac1a886810cb205748a943a7874e226e4b688a0874f06dc1d383510ba2242c22989c6874f13640db826b0dfa1c8402f805d00c2018c0ae83a711361a0432c8eec913700d401c897704222ed4147889b12e925de0db8547006a00ec4868917123e254e2028ce4874f15440db426b836e00d401c89af04d62484108828f049a19f42a8897684d7017c02e806100c605740db8667135e1c1c26c8765006a00ec1358777111a22143d288451d5e3ebc50186eb03be1cf42f3939912a6423c4fa933315fa1a04a1c8f991f6a1aac4e686cf041218fc328846b1f063dbc21c899307f225da135c35106b2114c4a941b784d606dc1d388a084d706dc1358035007225e4491899b84224e820dbc8f9085e09ac0db88e293333ccc4a141b7836e266479984531285266646381b711e6136402f805d00c2018c0ae94451f4223ba0dbc8f309b2017c02e803900c2018c1b181b7118e22ec82d815d288a23bc9f2852b051239220dbc36311e6136402f805d00c2018c0d68945128605744cc93e5036e25424ccc1ad128a136402f803500c614ac14480a912a20a646a6822f1cc5265e01b80391b6509ae47c826b118d265637581df0e7a4e0c2f393991222423c4a2426b80c2017c02e8063085e238c1cd826b132a416a135c8f300c2017c02e806302ba10bc47184d9007200ec0db88ef176a09ac450499586c6114a4c3ced30eee0d5c4a04117807e045a210c0350076354474a84211d41224e7d482bb1f06077c39e8892930b15945ce49838bda27ba4bfc35922a502ee37e82d505a602ea4bec5a3168525ee28087250e9125b61ae85d092d305ec0b98de2924b35c40bb8d5a923337f48538de091d31c4c81d489b8cfa093241dc3b31e69203e11a8908901b258421789668fc31c8c2f68f2e8fa70c047cb47c78b463dbc3e88d1089c300e401d867509c11c6e37581df0ea60c0a35fc9250ac224622b1d08f06a61f4a270d3410b921c4c310426b835a39120aec26b00e2057426c857d118113667e38900872b1cfc00182b3110505760ae8ec70d7e05748f3826b00e213842b1811d0e363f1c4e7840b0ede00e401d85350dc21bdc37487c70912283484f8395140a1f842e589fd073617a474484d91be11f8690b86208f8f1a94009845f213e0f1a35fc26b00e205742b187971f8e25ec2bd86bf12d91e5e01a803b17211c6e2bd88ce8d7f3b1c0ae456787363afa2b1cfc70ace158c2bd85691d8e27022b1cfc70ace27b42b18ec7139d174614792d88acf159c2be8569130d159e4ca856713d9138613580711f8e13844dd857d12fd13867e3826b00e205744dd857b1d8e26620aec26b00e23f1c8f291e709c205742ba89bb0aea3f1c2a38a1482bb3f1c135807123ce479427085d10aea15742b989ed02ba26522e8c5750ade273a0aec26b00e2479c8f285d102ba13847e3857512d205347e3842f13fa26ec7c1803b1fb6510c4bd861f14220e6c707442f8e2e10ba270cfc713ca15ec2be89bf130a138435f836f074e1e4c38d89488f270acc18c87e08e37245c7c189db11d244aa1d3c365074d13867e389e51f06276c34387270076278438d89df0dfa17444af836f018616bc7bc89171292225c15987e1207a138238dc9e11f8e27947c189db0d0e1c9c288894913361c3c2d786bf92be17460ab8fa88b5f0dbc157835527a9138641e871b13ad114e00182b326d1) (ReplayFast.packedGroup 6 0xdc01c8215124238c46db82d30642395a10ac053068e06dc02e802b00c20aac01c8bec836f10bc471405f868e06dc1af805f0cf6202202fc05f068e06dc1af806100a6018c21787410c461c843c988030d1e00ac02e82ab042a238c01a80390dfe195c2f78e2f229234ec72c82cf101d017e10a834704fa08a40db835f00c2014c031842f0e82188c3c9880300be09fc48d890906e217bc37f8721007200ec93b8bd1059e38f20dbc06100a6018c1a3842f0e82188c39087931006017c01b8039042a06dc13e827f0452246c48589090dfe17bc1b6822324ea0b3c1688db0842b014c47741b7868e10bc3c981b706ca238c030805300c60d1c21787410c461c84401868f006e1bfc32b85ef22721ab48a4836d10ca250440582150b6906de029880300be00ac02e8061055606dc48d8431121506de030805300c60d1c21787410c46200c02f81b7101a252c1b692f2836f00e42f791391c5e0db40d6894080a7017c47c81b700a6200c02f803520f20e7c119822f1a7e0d7c45581ad101a0db46a0423380a606dc1cf90791006082c01a80391a7208cc45583db807238e41af842f10061a3c47188b307b60db4157878704461c4438f8c3a87b7200c45993af11e50e7e01a80391df106de0db83511f420d1e02f88f8836f017c0db88f884470abc87241b78f26014c01b8039007610bc0db83891eb633dc71c8dc31cf21bec11181ad128a0e6c4cc42238eca252c4fa89a305a60b3439084c9098643520dbc8030d1e014c1058793085e017c1af8223129620341b6912b055e1fe48728f310e421c9c13189f5036e27ba111c76510061a3c029820b0f260d7c01a80390076198c111839f115606b43e38d39083a3912111c02b0022003402982250eca200c347820b0f2619b41af82230ed622ac3318035007200ec0d687c71c62333c1fb834708710e7e401820b0d1e250c4ad8d1106da1e1c3e8405380be014c7d080350072217c49143898cda09ae388877c80a7017c13589230ce20e240298a0e8713017c01a8039071221744b343898e420d44401805f21ca0abc1b0895684d70d9483c866d06a2200c347890906be242c1b6820f055e219c87287f90e421c9c7988921182a2472114c36525b10856167822882bb1c4484a405f90060e240ae826b00be1a0410a827f0cb200d401d843f131611ac35788630f3645fc505421580be05741c4826b042a22543cd8a0b06a20f6a10ac05f02ba0e2410a8783073e2454a1c8f2b0d7e1e5c487439f82ba0e2410a839f24a6245a1cfc15d071208542a3891087130574135805f0cb20e2428887930f420e7c48547a18a22057402f86590f4217344ae87f3080a151c4af47f382ba19f49a847a18f2608aa2e6c355018d144601585110f26249a288c02b00be24a490a888d108a05741c489070cb21a0401a803b0a2209f4357846b087d144633e80350072262c126438980be1964340802b071224a41ab820d09b30dbc448438982ba09ac02f86590d0200e401d87f304fe1e4c4a08987242622344b088450cea4a342e4426b8df61c1c382891f1345085601a8039042a0d746f9415d8a2222ea063c36d0f41017e41c826b005600e401d83890f26017c2ac866b0b9205744a289af125e24442e685e7134e3b4c347945a80bf09ac015892f071209ac488879304d6268c02f805d00c2018c5ec820b0d1e031c3b2805f00ba01840318c4b106a22343d284d9083a3afc82d44d9989622343ea80c704161994135823b035a25121cfc9c719310e263c98671018e1994135839f100613641c48333197e43321c4c26b006a00e41c44803805622921cfc26b1005031e135839f0f2620e44b58911018e200e0158035007224bc1b6838990ba2572063c0c700560e2432f8945125e268c0ae89a71ef22254765818b22ee25721c4c945006a00e43848803071222543cd877706a24b6c77d48038ee61c8440145538d26154a41cc26b1355202610a91c29007031c02989ae8f43083c5b9439f8f260e7a2d8c35711210e7e1cf826b0b61174675785f28b6300ac4a28ed3110a3abc4d7892f0e4217ca26cc70912890e7e13589ab0ee6014c337896a84d71dcc477826b00a619bc2a888ba84d70e7c135872111e50e7e44a8ecb0f3615441cf8793005624ac4a1818b1da6256c8bb890c87b7262c768439f8a9a30ac5f2426b8aa217cc0158035007624e4495934d125a151c4c2826b12650e26015803500764d7c7a7892b0d1a4d34496426b8bca2f920c5c36d210d057601c803b2831031e3378671121900ae063802b12da231c0ae818b0a8e245a0c5c5b1006a00e44cd415d871200ac0c584d902ba1c7c39487270ba2274c4df826b13b505764b685b1073e00ac46383db12da199c3d08359118e1c1c26c805f00ba0184031868102b91e86015896d118e151c4a445b18b6217465ee896c84d70c8413545b1805625bc4b685118aa2231a1edc54713b90e7e4b6877312ee062a1c4c96d0a9a231a015c4d912da00ac463803b0aa2153426588db1176494c3cb88cf118215dc749426b8a2e514c3ac423586421d72063c511031500ae4b6818b132e031c199823506ae09ac015823484d71444112896d0ee60da41c4423592da231c01a8039114208445da939f0cfa08d49ee803912da00d42e88211273e19541a888c70e0e09ac50542358072)) (q (ReplayFast.packedGroup 6 0x345f54929801a2fc2493c00d1789248e0068b80924300345e4491f801a452a363c00d0d8d247600692b0874300341d0491b801a43b248bc00d250912e600684b8922b00347564911801a4a62249c00d0925243e0068b62921b0034585490b801a4602484c00d2471241e0068f8e9203003466048f9801a461a479c00d218d12d600684b491df00347e948e3801a3cda46ec00d19f5236e00689f88c9f003432748d5801a27fa467c00d1f91102600684089113003444441f9801a07e2463c00d1e1900a6006802880e3003403848c1801a3bfa45dc7710ede0562117cd3f045e38e2209c087082522ce4db8f6127d51e2e3c58a0a915700341f88fbc914b3e040bf816d1bc908b6151822c8fd7198c3f547d180061f42084c0f1021122863b38b2c8843199c21043438e520d0a44dc36b164d170e1b585c28b27195c2c94891a6462c1a431c66319d910be042842e90bf1bbc05c485d8ee240d22b1c20d0ac520e609b81988b5b16b45c248338d1a20ca146c54d05191d861a98760820b0484082444b82e2112a128c0d904a120d639c922082030afc080480f800640fa406c00322e50bbe00182ee85eb000c17a42f180060bc238ec0030e39202601f8df88dbb000c87d413f8dba1b7c37086db027d200e001915c8fe7000c80047eb8e064ea23f2c01f20e51f6e10892aa8fa30acc8dd44038cde100a3e3c2911a391e8639387ea8da71c0c3694799800627ea3cbc76511b91e4e3868bc28f0f0dc49ec47618e1a1f923afc63d26e91cb637f913e8e3f1dbc78442e18e4249d2019c03305c11afe5dc8c448c4700341fa820513fd04160758104821304f4084905302a9186e30d8e211c5206146b9461b8c363a140b68da28c3705c40b78d948b970d6453545119db643fa270c79b1d960abc899862706750c36186830501f64a42264c00d02a619142058f6a898714bc3ed8d988947128c2a1853f1371128e4ce854d13c5118e6a584251d19116e025804709661cc427a444f8e4245ec9ca444b808a011c0b681691ac110e62418fd908c2034c883442f801a087c91a4421841a0d5c5038776874f2c744ac84850cde100434b85ab0b5231148fb839708c64d3435c91c5052233aa1cfc00d163a256410284850d2e1004668845f2466035c1f48f0d0dbe1bcc3738b0f0a3a337427942f380060bca1a3c60517dd0c8e00691ec859b4844573425996062a542a48ad88373042c012806700de06e428992f084af00b4060879884a3116c05b422b86464362114c06900ce188210ac7250d060ecc2f6815b8ba61d84226414f801a06547e440e5860641d418340bb8dfa1c247ba40b98282053a055c683108a205c2379022814f01fc3af4091826603443d3406380f24b0487940618e5e29ea02ec69900a7086c139403b8cf60924127819f038100e6006807102b608143ab4037801a0394660815b0ead00d6335860b249100ae6d0843c8027180c35e400d8f260032008c6370c8e0942007c05d1b49003612b80530456085401580370072003c3c88063002200d4006893d125624d432c801312721c8c6eb80bb1c99004601c803b0b96498c2e4400d80c60044030802b00a61e440f0805d0019018e0298791073e004401d806100c6187431083a70871017674382611ca900d60298791001e095c1cf8347006a004c50185e913e9004e0098052806b25cc2f48970801b003402e802b085e02e46c9801100c200ac029879103c2003402e842f017208ac01b80391afa35dc6aa825b05aa0b4c6c18d8d06e63622007c39f001e10844f980530f2208a457e825712ea004e01a803b17b63f52007c39f042a282421089f30b460044006800f085e004c4c8802b126e014c030806304b215fc3c883c50c3a28042258afd012246544e540918e4608ac384876304ae003402e802b085e02e401b8035007221f41d988531a8e373c6cd8e4710fe0b3405580a705a61d2c3d584ad0121112e831805284b30e7c217805d00c6128c12c442184ae0e7c4ba805300c2018c3c884e084b300ec01a8257073e10fc4ba4257885e095c1cf898f00ba018c20a849f00a601843c8898d04b2112c4c986210bda1082225c39f00a61e441d38011007610e6396943d25350e9e01c803b00c2018c1d386770c42172212cc42f04ae26341cf898f00ba018c20a849f00c218744c485e90841095e015839f04ae24dc237805d00c610bc20a849f00a6004c3c883c504b2112c74f42598056003402e842f0172367a12bc257073e23ba12bc257042a23e212bc46f0cb60174031839f085e105424f822b006e00e401d87630e12095c3bb8259084a390416a8dc884b300dc01a80391a5a0b5469b425788de196c34883f900ba018c1cf842f082a127c029800d005602e40088061111a221440b88450d5e1aac2f38259089e31f41d79033268e095c0f08d7a84b311bc32d825f04b233f4819443184fe49ca217c61b00a5107632c937c87b744ac0d684a118750e7e3ca8052868f08a44c142338e1a41b2029c053120108564638053120208542a2942711a908a62f785eb1401085645d8679007600d421e864522cd06de33686c280bf1a5c244916e80a70d1c029815d00be23ca029c8a11006014c3c9821504520d1c0db820b0cc606b41cf83da8453254413f8908842b1e4c455805d00a600ac03082ab00be) (ReplayFast.packedGroup 6 0x19443239208886301144954001883e0f5c065847d103a206c40087ad0002478a1d6c19f03790b7600e80b4810b01fc042827684570514292415d8ec6413a08fc16112d101d6035937080c301847ea8637285d01864c9871b023e251403a8ed906be0d44314815d0e220b745418a1d14e610c453d85a500c20ab483f88150a3e179c806861d075a074c11540618e5212a43b287110e1e1ea442080610937403453c44319db20d7c16e8a8300ea29cc394811f09521d943888fbf14da057450e871b0e1e251419083630ed616a439789490eb24c1c24d8a79268a168c0d68889073636bc71a915b10810b763888fbf023e1c6c3878945064201d40ae8769055e0b7451a8a25143e12a43948431145a1cbc4a48f531456179c43a44318e5212a42d287a910824034a2f8a2a85bb083438d82af0ed21c447df811f0e1e251403a8ed906a21dec806863f132e2a645678af3073612a42d18ebf1082212c3d487d70e5610c46888afb131a0b724cbd00d041a251432e871b055e1da43888fbf023e01d476c83510d02265c5628a890b4606b4852884109423dbc1a083f907f6052c54e93031581265e4a28681201a197438d82af0e223efc08f870f1db20d44254872920fe1ccc40a8521132e2a3c47289990b4a2bac30488db032e266c5978aa3091616724cdc19706420db41c1829705b92666106876910de1eac3fb87970ece0d04551930515a5265e157876913311c6e76c836314d6251434089970e220c843998ffd20fe047c03a8ed906c60d7c314876b0ef6403431c8679102a1ccc52f852114aa266c38d8f290239266e2f38a5314b628dc530836d1e3621047578b3c932f1c4408f8ed906c61dec33c941e932741fc19087331ffa01d4292813b028a1c4440a862900d63bd40ae89b50556403438d411f9db20d8c52c811f02ba288a08fced906be047c5384889a11e174c2f3899314f5047e444894506421ccc32b87111ea6179c08f49458c522ae476c8629128a265c314900d15d9265e387899b055e1da403a8ed906a218a40ae87110b462c045178ac90e66198c7f884a9132d266e3148ed906be29f2385c70b0e1e29824ccc5a3133120961d9886d104a3cd24ccc7a91fe1265e39487a8931b09f488c43db8ece22621d6ca3914fa287461a8a78850b29dc0a68ad0823f0abc142407580ea047c3988ed906c60d7c1a8862902ba1c4452c8a2314e22ae433482af075a2afc1b783db1113403455a43ad9e0e3e9c51f8a9b06d6503c5d3840680eb0eb48b5811f1db20d7c03a8b6c9047011c0248302875b047c76c836322d62d3a08fced906c645ac08f8a550a960eb22d6c54515a5047e1d6854b023e45ac03a449b9db20d8c0ae81c522ae0cbc7a9411f875a45ac76c835f023d0eb676c835f075a510c53b43ada8863b641b18a5f075a45ac76c836306be0d44314815d0e221dac46f89970966126c33985ad253e008420792d51111126e54682af041a1cc43888adf104606b44c6839b094208cc1a0830f02963d4c76a91570936211c7204997951a151456849959d9a519a4c4c04903f601c21d6c15d201a28ac3148711102a510c2f38a2f145214fc5138fbf1eb2262451a8f1b228245620d7c1af26d60eb24c9c72f1ea50f6e157835307b5122e245848700e115b62ba857d153d11de2b68571153911b623b846d154d211e5718a8d08de2a8203ac2af00e908ce11988471d7d2646515835314c11e4e034806f05550c5e0c18dde80eb26243148711102a403403a4285841a0d4c3a081ad0ac630ec4318793050a12840958341062e1fb43da90f480eb1c443bd86551526179c399820d06a61d0454781ad0ac630ec84788630f260a1414384a1109604ac1a087d7062e08ec03a87ec80c319740d68c3b0ba601824c7d1a1038a0a4c139498d8cc63fc24c5d00d176d26260ae8a1e930f15a44fb43a7855e4a721cfc39f074e4eea4c1c56928cd1c6e181871b03f618724becc8b12e925de71b8e6905a636f24bad1031e3217a24b9c36f0fe90ade15b81be92e3065c0ca8971124e147c2ca86c692e3065c0ca88f9124e125c8c5419383de064a19fc20f06da0cfa2f4c2b306360bca2e9c5e9211d13463928f47107a41f42e984d10e8925be37f880b107a16d43a381a7061e0bba4b6d2c51131224e34f821b03be3ea444992a700fe09ea4b5c201040e0bca4b3c2af12f925862f381c710d5257e5ab8b610e1e2ffa4aec02d01923e9220cc65b108a106442b44e186aa13824adc4b3123d24fe340893f24fe2262264c21b1f520edc26449578b4e1c4c37c495185660bba4a5c36d2151252639785fd12831c4c3ab4389871219b44a0494586c629924a1ca3114ce44ac53f49418e5e180460883731ea524f63438b328ab706bc2ad934509dd167e2cf8438927304cc3d146b782060c3c17846b183ea4c52206c27f0ac5075e0eb86051c25020639e869d26363ddc1e0909103ba07ec48f86ef096a1034816846907e60364040807117ae1ac45d786750d6d247e8488f7703f607741e0873d0d3a4c6c48f84ef27e2046c09d8409125611a249bc27f25711d9e3b39428805f1c24017493580f2055224fc3eb093d24ce43e8f611e55053e33584891736304c306814f22c2233a497c731232500c63a98384805f00c40178355278924b60f282d1222500360068c929257))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3c51f48df94b229c455a8a3f0cbe1732419c66f1822256430589eb134226044d289a90d1a159432f8705136512563378c1112b201845fd8b5916fa2f2c4dc8c07055e15944f587271386281459d431b9d9a252a0c5c5590e62062c00183290eae182c18d87070cde30444ac84a3003214741a8849513a9062e18d85590cde30444ac84a300c20da446f89c306421cc43ab80770a9a297c5708aa1148a1c9c0c58ecd1065237e030836906361c1c2ac866f18222564251851d06a2182c4f584959186239447688df0d1a159432f89b2863715643378c1112b2128c39880610a3a146c1a8831b06c223f44f586c5138612544608757155601dc5738a6915f2293c2b282af0e4e28161b6894b1d9a503a18dc5590e6201841b4800306521d5c337801904a70c6c28e839504a52756493831b892a0c6a0d0c0190e2619ac0d0909313a9162e3a7858a94073e4c4da431b8d861cc405c831b0755280600f91be93d719c43058927092a025c94a91150c8e4744126458b8e623e1427390b68ab3058455c81610ab21534571455980c2058457f44a380c22d32134c68d0cd2083489590891f761b3c7bd41a1806a1c4c2ac81a12051094e251892682c3094c13486a706e60ddc61b89eb0b4e16a43538cbd279634540b0858b1a4527ae3538c3707e214ac09d8c5c935f195c8a44269935e09a4129837700c2160c04c40d7808a035a4ebc659018d26be129826913d627244eb9207135e3cb24ffc1631d09160e2c18e250b0a3a7a2c1c5830b2238a24f5d253240d09a6353825307e2442c13489eb06be508c0ac49eb84a61a9c1f889eb129927ee371830484d31a9c12983f1129a0ddc885840113fe27ec3b5916b0cf221c4295807504d202ba4ffc2530d4e0fc4885813b13f645ac29549fb84a60fc4353894d1daa481a4f9c17b1add097612e825b04be35fa2e0c183030a358a0bac5c113e605d40bc8d6293e735b40bf8dde8b8336546f781731c190b8e57283991731094e4f982e30b820fd412945c185c627cc4fd86a723c24954974813b201a481c76392531e4a3f842e049fd955a15a455049ef8bee3a1a171c9fb13e6478466b82e313de02624fdc9f307e214ac0a28147070527e6030843693ef246c183455d8aba2ba42ba8ad08abb15742b48adc8f171a043c5430d8dee0c3249bc57320cd078e32e8936814b0c7405241cf83c6073a2e1c5730b8524be28b892e90bf1ba442f48038d0a415201bc3f1006d1a26391880282b71a240ad45af8e1216ba067c703019d12e63b784b8923b1cec48e49f59cb638140be8e6493d73b1c903433d86de0cf24e8ca7114ee1534540499593a23a024b5c071121225aa19ec9950679275638986130ead128e25189a113d6151c4ea49ed9baa27b473849f380c210dc4da49ef8b0a17e24f6c2d31c9517e674f8ea51cc90f7e1ef85f888ef4b842da427984f211dc54f85771581279e87591c723d233ac20093c293cb3d447aa88e893c747a45c58cea93c327846a1841f1a91278621184251d15277e31b863f04e527767789031069d276e89886ae911303647ff444791122ef422349998dc60c223ebca9b1556151c54f45c18b3a26621c8cd851cca061472d40cb8192032c730431b863617a43eb83910b81250632c865b152d17068de85c11281267633b899c93af118c543828d1519266623689991c4916ce2d98aae93a704840958de88d5337ec6f386a91be927463548e86811f0c8404749cf952e11bc55549cd86420e1201cc0dd007105a60b48e011bca05d4710408f9f8e023a0b4c9cd1c1a05a46ef49cd82c6404a172c00305ca1d5a4e5c4cb083e2a1a4e4c243257512961f884a481af035c01c49c78c1201c2171ce2b1c35068617181a0925b04348ef801d1e16013a0abc0eb1259047e0ab8409023d27169408f669383497417649bf9cd614ea176c6390c9210d215bc2f1056e0bb24dec2b305e126ee8d081a1060926c648482f0808700fc02149af87da48f24d5c06900ca14a24d3ca5f15ce0d5453b49a3960629fc1aa8a66933b007c0e0499b9d36026a4cbc63d209125a631b8ee890db1c0c4368c5e908f1a9c4b4446d8d4e211c2368473150925a68d88f9c8f6719f421d42f385660bca0e1c20d2365067e0cf81c28f5f195c37f913b230908fe123823e88ff19643bf82568867314c2198c4c84af1c2450540739fca0fd40394043808625a20afc40908bd047e03f8464815f057c08f408f8e720392039c6210c3208049a1403d807a01cc016847f015e1ebc13f808e815f095c3d980ae914b22946ca8e2102ce37ba18ac1f3062905864cb8ae482bf057c0b0816d02d235624b2c73312c926666cf81671be9265e2f68c3c9327196437e8c54931b18ec326843a84eb04946d440e79fde039a041c21d010609d24b4c03d1abd0f5602183d4862b0f8418a49458cde50aa180c82b05320c02492c2d105aa38ca48ac2bb122924662f7858882c3376c6fe81671ad1057e0af817902c605d46ad415f923205840af8d5c823f251408f8924928b35946ec81811bfd24ae2658425150d118e2318423083e3512444c447089211146ce422f9df208ba43ad0911559212e45b835711f920761ab820d0cce2cdc19d481b8b36165c191c14301c60c8a400c2110b4e19dc32945b1841a16c23ebc00326d91c6e3338b748e23) (ReplayFast.packedGroup 6 0x396c72782611b0913d63988c1b09e92e6631f8bac97231a5c5f186c28347068c99e453d896613c4279873b0a7927fe3b890da938f19244ff48f389e2012c47949b1887e0eac4f192c68bb71b6c37084f2822f048c08b42299362176c11440818b520202303c607138d2e2e4928dad059e36e23d3c3dd0f4d2e260a38524970f1a649b24663835a198c11d483b8e5620ea271c6f7094e0ecc39588271e8e138a5c2c20d0ed24bda087d1a7021e12ec7704b8386a23e825c0c6fd232d11de32b8476813f1a5c6758cd1013d1a2e2d2868b0ecd057e245815e86e71cf499691dd077a0dca5bec6830bda4c7a5bdc4910cde10ea5bcc27d0bce4c225bac69f26412dce10d8fb48473197413f820b04711ebe2f787ae886316942184b6d841e0db487444338866316a304c1d50c124ada58ecb1d188506be1c781ae96c71bf43a24b61838e440a5a4cea71692427a2afc769055e1c3c2af4b5f8bce25925adc72126bd0d1e03888cf068d2d661d98fd096af12a40ae486d855e21b258bc27d259126de39990a101721efa3d9d28124d5025e04b87b292fb0c8489b8b1712f9138e27189b6969f1a7495b433f86da0cfa5a4c11321712d0e2f7908e876f104420783b7005102ae397869f0cb602aa0adc3b302b50d0e1578342963b179c58e46038d261cf4301924507ca482a59dc699053247aa59cc5ed13252cde254910082bb1c240ae4b2d86da09fc4f24b1786c21f423adc72f0e261d6a588cf1905e52c2634c82912525219e5ad8a2a86370db418d88669297252c509cecd161d0cfe9af8ecd067d15ae06e82410ad5193631e86450d791196321864d08c9280e37086e90ead26564ca8e5a93ff1dbc31e8645080a4b0a4fbc82313ed273615193b093630fa48e98988837b07fc0de49998ed6265c4b48bbf20e22f5a400c8010422284a306c60f0c1a01c24c3c9ff1c5125ce1f5923c83f307e4900409381a207bc049494d8c02313a22fc45f24961182484c733140d1df639989990eb11c7e1f789888c57049c0968da68c230b4466645fd8bfa058c31545fd9c1605b46b54581853249020b3ce011ae605e4710401180221b7c31c877d240e0044078c6390c821924325871e8023160459780110a4e481c0088151140500ae6c88ded02ce387a008c5810022481c91185388023481c0a58581002225cc59683290056261c20585350dd21f42015c581029600444e68b1713622c445a64011939a4a042c0809912e60ca4078802b12763fac0dd92d10bfa184448492db049200443d980a7129900ae94082cd080a19f401587b292e716044b98ae90af62b0a4b9c5810296269c8d389731cf6131c6df49cd829616044e68b0921422cb659c8b2c961316044e68b09166e261c73d91a71b7e131c5594b378b022cda59ccae518320e642bd8be8966f1dbc9dd82cc939b026415189cc930f261c610857917c12cd62f787f296670dbc9794b2f80c20262596cae507322c5a0d9c319036625424d8cae7207228a2078c079126a4b5407889b096371ccc7c24b1194ee2b9c5888ae2962f2fec5bc8b1706ae25ca588c70706de1e2a584cb0916360d645884b0996be2d241ab8b0896372c6c1a98b8692e72fec5bc897317f92c9e2658dd289fb13f45654b19957614045574b0f86da3b0a585ca95150e2954a228a8e95a32a04534835314652a3653e8aff06ae28ba50ad3f914f9284636d921c941f196432e8a328b972c1c2e58a34941b299457f835514f9039639980e49413077c1814a07800643f218ac133062928161b88ec10585280e4838ed093d70c643e849d586de4f4225cc699097126e62868a2293630c644d847198ca6476c38c49b38d760e1218fc31f063a01c24d6c35706b2294a4d4c721226a1d1a4d2c6ff0e8d268668d858f1979259e2d18769055e4af475f432d8ed2259a0d0c32d034126065e98e270b1a38922c2c76f1ef916062c08e290b1e3a8a2c0c5810b0a389a46fcdc51cda0b4c71d48339ae205fc6f1479f8c7a191436147998f3215342a78b9e8f332f042a58c0a813f33ac04f80df00fa1192185c30b0d8510966228425083e31d22c5c56906de44ac76690a28ab3199c2ac45838d1a454a2acc20d0f3d11a634b84688a3b0fd41f886c48a370c741c1418b80c2062a152cc3f07362ec214dc75318b9062e0c586491e5a481a0c5c51b0a3a062c14d82a502c22b8a251cfbb24490dce0ee8028854b146c28e818b06e61cc415288cf008e3e121b9c0610316481c28d83771d8e25342c142a5a32a128c0c5851d0a360a6a057c155015d0a6e1b98823119d0a5614a829b00e10a7e14f82a500e1128e030818b0a3a146c0b084a302c2153457f44a3981a302c5bd89ad11de238c59c871b1631125655a8a23035a2962218c7650e4e400c7d7432b8cde4d820d0c32b00e1062e8ca85590a3a062c50186c48317162c3988559003202e428d818b08620ca41b081a1092a20cc39880030eae179c55a82b30f3110c603084a30ab20d441b484950ce2304428e843113862602218c671182210c44c0483380c22af224ac18b092a1534908449580c2125457344318c2e19c47cb84311ed11256030828c84a729c451f871b1445062e2ac87310946062c24a800306521d5c337801900c2094a24ac0610a3a0d441b484951066270c40a871311bd260652c8a71156e)) (q (ReplayFast.packedGroup 6 0x2422485c00b28b11616005858491e7002c503423f801608fa45fc00b1e810c2e005830a915f002c96140838016020a215c00b08552176005885c8a23002c288485f8016217a1cac00b072902e600580b89107002c4ec480f801648c23edc00b12411e6600588828eab002c7c5475380164d4a38cc00b24751c56005911c8e1b002c78746f9801649b2137c00b04dd1bd6005923685cf002c17346f380164482376c00b223d1b9e00590aa8dbf002c88246d9801644a235fc00b224903d600580f48d7b002c79446538016194a35cc00b0df1192e32c940a8c93075c4874327864a0c9c48746418e462df2161c893058518e639f83048c13046c47945c5838e1cfc2e245fd96c221aa2f0c66f231116ce340868718b112be25791c88b631e147d78729158d16ae32c8665152516a62ba8ad48b1f002c2c745a7987215bc612459188164bb22c7c18725cd12961ad880e893b1a1c2f58714891f26b450e8355143510ce539835514b5047e933811e884f321c9c8442589522d6220fc85b06423ea43ae82c112990f3e1cc8acf0ade2b721ccc5750af62b021c3c67f0db10d362d285ed10d9068e0d181e0861b1914208890b0bc10bb653f836d14990b9638386fd157505be3908f4882c7058c172816f13e637f20b7c16502de35a2172c5fd1c3d0b8e18c89bc85b3002c97342a58afa15ec54e429b8d021a345534275890626c20dcc68f16d906ce386896680671ba4019419f861e09d20b5c6e9061904361b081b281e31a7c30440d7884e25ca039c06b0371013e0cf898e806f277c3ed403389762442018c71700e5003633385b0801700340058e75086d0036006800b188a0e5c17685950922013a006ce750b65002e65e800d0062002c36f80f1240e458c82c400b988a0e5c01982ed00160fc4018800d209a14ac086813b193605ac68f403380620a6c00685a70b522ecc019854b01ae00da14dc00b0062003436f852323c241340868cbb0536344c24e84a51d8e458c2ab429b801a311420f859105c504360068b2281af169c2d491aa806f003455d403398ca003454a400b806200342d485a7001626845d9400b801600c40068cbb0b1e0262005c031001a31141cb85a70b5216ac30c8037082a0bb4247894519ea0d345b383c513422c4c06b8ae507322fdc5e38d0f070e00cc1d9800b079e32e201bc0311cea268416640319cea00c42cd8037092216ca01bcc45072e192431c85a90b560a6c75580050dce003462286f3006e132c64b8141021a494214dc6490de614d4006829a806300c432086390d7a31141cb82ed001a0a9414dc29b27950a962cd8031188a0e5c176800d0c923c0c79689ab048643cc693842518c900c6006859b0c82169c31c85a905b200c214dc00d0b4e16a42198c830d7e15442a38ba8809f31140278037801a00da135c49104d9090ea308b02821b322c27c40d7976e334c0f78cd4807329ec516835715f100de64193ca80631b0c30c400d806227c40188057002e00341ba8329235a22bc0868038806300dc00680d70b2a00c431c826b086d035e01b800d0dce1b7c3aa83230eb102260f78938809f131468d4031801a00c40a2818b006e165465a40378c7250bc622839705da16ca018cb69001b0c844f880310dce1b7c190875719ea1c641fa8c37001a013c04490dd006e05044674037988a0e5c1768c05006e1d4c64289cb196d022637a82f105de050458f404f80621b9c36f83210eae1c641fa8c370a42233a01cccf9192e0b546674037988a169c5a98b5d16a100c66ab800d00621c62006c719188a0e5c37386490dda18e4152803702820034176804f0d7233d412182e5125900360068639285e00dc3cc8718801b00dc37386df161a1c6401b81410dce1b7c152851f01ae00e48e5864b0c920224006829a806f0a9438c86e70dbe00dc4e08cf51f9d16ce32486f3013b14d41364037854a1c640c586e70c721b7ca17809d174a22fc3ab8147006e16ca45fc09d0c7250bc1528cf50b672ed44e4828d084a2a1a04ec719054a147c29085b3119e02722d9cc450b4e22fa04ecc450b4e16a47a18d271772325a01cc51f0a421b9c36f82430072005404e42a58e320a941f885b303161b9c36f899f17121d5a4cfc719031616cc15283f10a4a04ec14d4799a3962c92152c6390c82267c3608c45072e0bb42d9942f18fe1e641528bf8933f16cc38c818b0c8218e41fa86c3133e14923a9c5911a2916ce38c85a90b56062ca1f86410c921bcc31c942f0ea614d47ea85a904da34042d9848304f230a43eb4bb98996320a3a9c6390e3231141cb86410d860bb45dc8c7f0ea60e0a5dccc450b4e2ae4576839b1525062e28b818a854b31142d382a4976f079c0f28cde8b1f163c68c4bb5988a169c9b78ab2917f2394465839b117d2c4e5898ce919712c365868756962704cc0988cb28e331b9c36f8b12847f08fc38c4bb395ca0e645fa49519e3e2544181873d26b505b618c895082cf01a430f416382ce05b40b18d6c976303841554bafa64a1dea5d6c13701f1119e36284670d852eae36186c5174f1a4c30f4005800a0f124cecbbb0492200405a899d17ad03e608e802301f245c25cfd1e119ad253e390894f0e912e6e0f483d493a73ccc858403b9e0200ea13ac9d304e914f677b91a7216a3c9c036853c84cb1a3c132426184ba) (ReplayFast.packedGroup 6 0x1a05bc0011bce33c409f4007827e001c73185950002379c05b84e909ce035c702810784a203dc02384611d8a0354926811e81af052c4fa40078002379c0038c8b1b6d018e1f98988800f13ec2cd8063098e13ec0008de7008e15fc73285971036399c1f080d7099e473c36b8e05105e20a43e787b505f6396c72781e9020e001c0e5912304aa22246c240d79cce0f8407180011bce15fc6788e05239e134c72f83e50272466401282fd03f1018e27d80d72196381408480011bce33c407b859701c604c40318d3c8263165c4e28131090609468138390826324ac72e83eb0749042627d859a81af395c263857f0f7a20c41ce87bb0fe2142473380011bce048c70d83f3121a080462b8e30819707cc1ea40b78002379c6788e051cca466400e80fb016e05ec6c240b781aa420405b90df079d0006000813e804300841c9899a800304a41d4813101ae39842bf8ce30dda1ad4813807f1a7a110408480cb1b6e048407580011cbe0f44211847d0f6e041a000cce30dda409c22e80011cba0f8c06b922723dd04c60008e5d01ae338c92f8db7098e398c1f683a90dda1ad481386a52406100491384388003497c6db80d71cc215fc671813107521bb40008d3c826311048138d850892399206bc57f0b2a399473180d71cba0f6417c83ab1b6d035e73285951cc615fc67180d7071a04c46db817705f238141f08e67085a116438c818104a2361206bce650b2a398c2bf8e5f07a60be46db925f1cca1654731811309e21354702853101ae14e456043ab830205dc6c28e050d6a409c059810885f3135426380eb162904fe0918e1a8263497c094ce0502ee3992091ce6502e2396a077cce3026204bc09181291cc6395c6f38db701de04d417e82f9027e139c35c43a99b0a0604732429f841609fc40142958d32243c14a86c28407065c0ca807081bb12648d140358a2e1cc401a88510dc233143ae80dd0a2e00d43ae82030e6221443708cc50662243c3e140dd8d8a125c24c88c0806b145c0a480350c2a185c300897120c2168424c890f1182046406e41498912165a06ec4f502924ad41e240358036145c22d862904d9006e00d80350c16100a00dc0dd053e03745d180490036011c39980350c16179c24885e122d6145c8fa91bd0612179415682bb1a2e23f446988ed11ca232c461870510b1037601a84910752185c46e80dd13690ea64b883a9284200d43058491003647e41d5429f86420a7a1d4c733006a185430b83a90c9e15ac28b91f5104515ae3998849075300d43a7875112e20a7e02380490ef900d6248866f27c219345bd8435006a016c00d83a9053e1c4c8fe403592e200d214fc05700b2016c2b54035a7c212443268b7b0cde10d42d085210a3e0a7c02c801b237a15ac01a429fa7c212442d085210a3e0a7c3268b7b0cde10d406e88db03fa49241d48021233d1f0e3ae83790b411b5e263850e8da705342b983fd0dad0d2e1a58ff5051e02145bb42378cce27c444782368d23000c48a902a8c3f011c6854481a0221202228c451102e51c22e1c3530445158e2d1946c895f19fc59c4373855e0d4c38186810e5217bc0d685630da61fac43187af08ee07bc14384ae80974cb4025837289631bf4390935888af1c8459a894684cf308c7cb84570ea906362b4836f06aa25e42708885112a3b2208bc57307fa1a440569097041e0dac0a6889b0b861fe43fd8837019a3cc440b87c30962099c49b9047031a07941e8811687df3efc24894210e2e100c1d586c50d2647e41f780210c3e019c7854a1986d60dc4541484d94e2213455a4a0785323e5c753911903be08741288270910719b43b58fbf1e66508438b88830805254648788cf0d8522068068aea90b316943958b3710f9213652c858914450d36391834c8f83168c2f78858884b030c52284251cfe290a3c5c7171f55043608682e319162542212c22d149e1094a118a3a884b030c522854b147d08b68bc80c3a10245b45208a510af628e41b78cc722a2030c52594410f1622641ab83550f4a286451b8003101a45d40d38a47250e179c2f788151499030e51c8a5106de45b45208729198e229c3e0814b109a28f434693eb1132214c06182a30ce2109452685af146e0c641b08217128a291c0ca822c818745b45208a390d1a1ca4663915101862862426d12f2606290a3e0d12f14861dbc66387c1147a28fc1cf8a068f8328e41b7916d14821ca466388a70d1a4fac44c889510a63b2c3cd884d14320a8c3388425149a22042d78351146e0b8c18c8217128a291c09e822d8f8208b45244425a2da290451c836f27d615ec1908c11147e10945244a078aa228ea4ffc2b31fd5254618c895093e70ca44a249f18cce1dda4ecc16f159e1c9458249cb96922bd2498ced312622d0a4bfc68112fd123e2478ad09393145428c88ce93834ca45414987930e385a4a6c2991f2e077c4ef45a7929a05a2204c4090b4d26de4778382881315d42bd8c16831f10240c7802893630e6c0d949ad9612268637c84571ed109a61a9826885630ac4889499f8d3a40b48c683c1166212dc204498f8cb619a4517497396162a4a4b3d35d10c125367ff88a482b71cac0ad494585462d92496c57d172519262598489092e1cfc8c984f3078a046432440d981b23f82005c00b267d248600589fe9223002c4db49098016))) (q (q (ReplayFast.packedGroup 6 0x174680925301af1544548405d80aa13ec391867f0bda2d8c2a8854710fe21e4429879b0baa48540e3873f00ba4e6452e405da4a60e5452a405597e6145c55d872109f6017406b8abd0dfa073451181f70e8a1d242f3830f03c22ae434084b10bda061c1a8850d156e296415987710e7601520fbc87910ee3b2c3cd8eaf1da620745ad8a59032229c20f0c5190a2a02bc06b81e11579073628b8abb01ae2af437e805d0e42146428a84fb04a2073455c867118262a6c3468f4f112e20f43a285e703c31b14091849123a9073637e850b02ca12c455a85e7127629641aa80efa2ee29c206bc0d710e2288a06bc4fb0a2e2aec02e80ef0a32145411280d7084a073455c86990cda4fbc23485e70c1e1a8442641cd81de296428592f3156a3eb453840efa0f241ac55c850b1569035e02e85171576146428a8a5901de035c53840ef8e421254979857d157203bc54d40d7a2ee30745118a5901ae030c34781871f622af20c3c7030e422d2a06bcc1d14b21c0c8bb8a230e423b04449835106be2adc55e868727ad017628c85150a2e13ec06b837106de2ae42128a71015e099c34c805d1f521dc439f866d0cd602140ec871d0512144206bcabb0e420dc41b7842514e2414c760889306a20d7c55b8abd0bda2e0406b40ef815e4fca040c3c10101035e05d8a0a80cb2c6c42d83210e660aec8bb877100ca03bc06b838303ee13543ae8c1b0bb20bf435d895703be255206bc0e3026e018c11a83f10b2a035a077c06510b60c848bb8ec106fa17640fb821e80cb0194077819713f103be1558b1b00ca216c190873305761dc40778fa903a6061a077d17710b60c8458d82ab00ca018415d937906fa03bc0fd8235031633c41a789dd0ca248ac16640ef85562c6c032813710b60c8439982bb0ee207341a782c10c8e078422e80ef046907363998187907233c411688690eba1d644ab81cd030d0aae032813b889227e2032cb1b10b60c84399837f070607dc032813b046a062c1558b8d0552248c2a980f88557167415542cda21a09b2155c32106fe04ec11a818b10b60e0c0fb8b1b22ee3bd415591d71f5104ee032832106fe2c6c3b8813b03161b6408e413b86420e0c42d917700ca04ec0fb80610b420d1438f82ab1f5248644c0843f05990d163b8873305760c8460d89570706019409d91770bce420c1bf8351052e16844c0842515be297c5148c3515c504ee154842280cb216c190838303ee0dfc58d873300c245dc0368065027633743ae85a10e26135c20f8b8d1f361acc1a2909b0e1a260416644d783ee0aac0ef861c89ab04ec217421f846a0c841f8821f06fd134e084842489734ab48eb84bb21bd12de14c8f970d8a25844ef44b58d1e51ba24ac35306350ef6753928f077a0f520c7c59f04e9003e007818e8247003c0914109801e0422101c00f0405124e0078690852b003c14a448b801e26da193c00f064d11f6007864888d3003c4a84323801e0c8a22ec00f0c0d0d1e007834688b7003c3064459801e12e20d0c00f034100460078010863f003c18f4451801e25aa225c00f091511260078970829f003c0a7442f801e22aa216c00f0c4510a600789288847003c4934403801e1f6a1f5c00f0fbd0f8600786c68743003c1d043d5801e246a1d5c00f0ebd0ea600789168067003c019439d801e124a1c9c00f121d0e460078ba0870f003c48342fd801e240217cc00f11f10a2600784b484f7003c4774251801e238a124c00f11b908b600788da843f003c46a40af801e233a014c00f005101c60078070811f19fc2f6838720161aaa02dc65d053d01664b7886480af1dfc214405581720bc2024c68113b5011e32b9412808b3a8c26b8e98805725b44a340178e42189200ac36f1ee5003e007802b002e00540228047015d003e02a805b00ae0164015800f11fa4204411831920b6241445b8049008a0de41ba82711e021094472836d0ffe21c4451402b801e3ec447e400f801e005c00a8045008e00ac0aa8174801f003c48285750af615f446b88d31d8e230a015c045008e023c015844b1065023e02b8055008a011c02c805b104645dc18c837511462f64998400f801e1e54478400f811e23d45cb88ed0cfe1dcc0248045001e229c4b186a304e209ec451827d0436212c59c400f80b22e5c353805b011e188447a88ed0bda0124022800e811f2e5c0238059011d085633380c7045907e6341940c831f3b540a9815108161dbc34b866b0ca62174217821f0776063c444846882cb1c848bd894682bf388470681651d0902068488f7703f61cec34e931b215a247c04084b70a32057a0f4d0911eee07ec30f81190916267a0edc54d0131072e14484fc83271c3c96f413f8d2a1c3209cc68f167904c62bc8214825f15f434680ad08a104b620581150d2e203c60941298ff2226486840cd825e03340c9412393924f9c796411f83de07cc356411b8bd2417400c80b881033e0c04041098e7e3ed40ef8ea70d3e076c10e83bf123a246c08d909e820f04943d140b78ada2b742b98aac8003048c70d80b71bce04a40918e1b24be36dc0009045086e403403093c910e22e7c0e28e631c62131c24a40ef9246177a06bc18b045502de000883901aa0e42003c24912d2265c400400193ea001c0008de7016e035c70d925f1b6e04b473184e909ce165408340d781de) (ReplayFast.packedGroup 6 0xc3c2f68ad50e7602e42528a5d22ee037451380b724d2030a0aecad70f0621dc75780b70a5d040656d86590e42015438084fb01022b542f681650e8a4024136887f09061004429884509024b24352825b0185039e043805d0e42015438084fb01ce2bfc080808115f217b43a288771d5e15d4297410180aa12ac02e87210e02021c01884fb15560ff42b89447112e225441e8f6d0e8a14cc2f6814b15f203747ae80c3017a1e1a073c54700a9017628b808716060154073925300b9039e28b80871606057454a40879f6200c628c85150a2e00c4043879101ce0694061887102022c145418b01146a4f248068a6b15e617bc20641018a2a146407388710a2e00c40d280c30e761dac05c80810f22021c02a93c9201a1c2c080925309663f7c29a887b029618f41fb83510ef601dc19f81b91dde1c844c7892c82031d9402a851709f6286405b8159210a225c44a883d1d96250c39087490e8a07cc6ea8d211c2e1304076886f0596444a073c0e7010e145c018808100aa13ec9c180c303860a6c0e68aff16062a0455587010e42083c1b68f51129e142c44b889515e23b2c8ba90b514d2088c1688fc506a2052c08081e124a612cc29d81b5075507861578adb0ae2324445041cd8386039c01893830186021c28b805503c22bf453f82ed0cb245540e68a6683c3015404380310102070c14d80e7270613ec0f087210e0e27542a3894f14ea2b5c18785af0a1612c452e8ad306a227fa0f0c1c301ce00c49c180c3010e015428a84fb099e494c1ca85ab243e27541d2855126321c1c28584b102ca47642f382ff00ee1734a0e41c380621e4402a8b071122494c99b40e780621e4402a80e703862a640eacb0724a64c8a0e1c0310102021c28c85150a2e069406181c315fe2c0c5408a3315560db44a388991e62101a0e1c5170a2a146401881a50186021c0e18a7d0e3628ba0e1c5170062020407380550a2a14640d280c30f221cec50781c306a2123c1ca82e3016e275405c8547210a190c513829f1131070e06385470aaa29b20d2c27b1d4e16f488c84e5077e1b8c378821d0805039e02a855101cd05762a8805481cf021c28b80310f22020402a84fb15fe2c0c5408b0714662aac38080dd01862cac1b6896681bb1bac2f3844e810f00c40eb80870186146428a80af00621a4ca10906f00e20e4c06e81b701ce045e54c8a6d143e1c6c54b40e780aa146428a80af00623b3c349807101ba0e4c0db86c50bce11a432a8203010e030c837855115022c1c5788a330ed2083c347836d0b463c6c2c4884114d23dbc19a839507f64fec54f40878a3200c404383931299021e349860503aa415a018c5190a2a145c01880af010e1a64073839308cd039e34c81d3063a277c1c185950d85021e01885190a2a02bc04383e10b2a146c1c940878186057401885190a2a02bc8378055099e06941a880e70706065c4c481170062146428a80af070616543cf906f010e057453a8ad515ba1c8c39f939906060c1452e84e90dc60c6c22a91630afa1f5a08bc1c3150623fc08b8545155a256454c41c38e421a3c2a287fd00ee29b47df85471501039e0d283510bce030c043815d006241bc02a85150a2e13ec267830f05d2053c38080b701ce2a0c56e88ff022e2ab20d2c0310a321454057837d0702081c10140e78e42422c860874a810f00c428c8515015e048c25980870cd6053c307845b04060a541c9879f0a761cfc50b893501cd021e01881a50246145428b91a905d2019c10084b324a6048c28c8515015e3c949408535239643cc31e8651010e1e7c12684510b2a0da44d941a58966048c28c8515015e145c9f990791fbe458c8068871250214d436d86e32352455c1e28651010e07ec27c81a501ee00a20aec0310a321454057906f0a2e2bdc53f8b050b4a1a1c0ae8a9503c2087c9f9907910f63f7c5548a67201a21c41a8814b07f20abc5778a310cc2070a10fc51702ba090a0f0c51702ba2a5402a854515b1057628b85190a2a02bc02a925315b2151c581887107dd00c602a851700622bf457b8a7f043e494c56c84ab0556465428b8b0315fa19642d28a7f160a1c9c0ae81e114cd0aae3b48af70b4a42048a78fbf160a40344388a670df61c9c577884714620abc8af421f8a2e00c453f876915fa2bdc33f85a500aa2a5432d821f0a8a40344388ad915de211c51884b30a6a3c6c10683f70c69087e28b824283c3145c5818055039b0e5402ec54715b100c602a803100ba2bfc05fd3dd24a64c5a02ec03114fa1da457a87230b4a0154380805d24a6453c56b900d10e229942558aed145e0abc944405d8062015453e8af50e462a4c9e4900d10e229945768a2f142a0abc2f58863073613040d9403180aa13ec02e80bf00622be48408afb0e4207345488779110107368408afb0e421da402a851709f6494c8a78ad5201a298c2558aeb108e168c436403180aa017405f870109f6169439185ed00621d1443c81cd24a6087c840914f15ba0e9c53540318bda19fc391805500ba02fc38084fb0e8a21fc42281e103ee196c3bc92f50d5611ac10f908100622ab40618ec7041e1a2c56e421fa32a2c1a018c5150a2e42045798aad00621a9490141f7a1022a620f0c5ed00aa1c0427d81cd86de059205fc4fb00ee2a0453d87231f7e29b43bc849a80bb015405f877300aa)) (q (ReplayFast.packedGroup 6 0x25bc2dc93ff158e179c1cb83f70d26062421e82df0ede08fa10bc75327ca0b7a02aca2514e62b341ab821500b22b240e093e51586015456581d98dfa27c44bc888480ab0d5c10a8b3b00aa2b120e0cacd00b22b245398a89042e2b142d18705052a10940e08a2506ae27c44468853053207641908c1f06fa2b1c1b48b5f0bf9076614c820d06ae27c44468797153a222c41e8acb02de0aa43438ac7223208741de41c180b22b245448295084a0a443388699042e1e747b492a903a607648f483610382090a14ac66500b22b24539871b0b9a289452d8295159627cc224854f15850a563328a730b9a296c38d8a2506da085c562870516b6203444c81a70f4a501420d85b8842f016456482170d1e1a1c2129333158d085e3328059159229cc14a85e70c1617ec0b78ac7052e109438d85cd144a085c52d42978cca0aa45128c490f3a296c0e39133100e175214ac66b052a20ac21242958e361734512893b14b501661608a5b14e60164212836d052a2b3414b835100c23ccc5658f0115122abc9b38ac4852f088c030816e852b0b0402c842514e6196421980c680b31a04539805903be2b0c52d8295159629cc0308acd0cb248544468885108a3abc190829f04fa0a5c14988e9045a179c11a429f94e60df41b4836f27063de456342958d021c8414a8a73053e0b3452d870306de16bc97982e1159a2894187836524190b3614a82c194e61a0402cd3c900b22b341548a24852b0a54160917714490b068298a5b1f622b34390868106b23b4c446888b10a620f414f86fd132611fc5b1874704fa11ac27d830f0b323ea42298cf1158e4d2c181426b8e0617bc0d6847684d341e452d8a9d0582109434c866d0ed609ac4418a891f2e268451282a506de09a2135c68d15860b7c16688951d9609ac1608425055e19b420282e9121611645128209029640da174c753084a0b047b28a7285bf2b04561853f155d0b362b289850b620e2456542cba1022b3a160c4412102018483c8acf13b2296c1528b8306350a7e2f385ed0dd62b1a02cc2ab15961e0c4ec8361056645d45628657053e17bc02c42ab86c21ccc4f5429fa7922b3432c82c50d021e0c46688d1159627642f7880d0c961ab40d380d10f5e1cb41ee8088852b2b0c0efc1df04d72a242a58aae83bf0a7c13588990f060a540ef842506e23cc45b8873d144a016c203869d15390a7e14f8acc85530dbc006429f8a9a2aba14ac6810ad216c444b883d158e018456587e1155d077e567869f04d62264422876b0ad21a0444986eb1d4e1cf40ef8a730bce0fa48ac8a891e2e1b7c51281d52732296a135c5690a5e01845654243852208445bf420f84862a0c5358abf04d6083c51a426b86a614b4994820684873ec4121424da16a30242d0424384862afa08ec6eb0e7a4a5c5048f8325d6514c35e811c841f083c5b882438a5a2242113c5ef1325087e1ae834a841f2afc2a28a98840f0834157876106821fe43d284cb1d7d07ce790830483d3100442e40a98aea24fc2f786570b461a0429780a90986435c44c83d902661e9442287670a1e16d435588e9023e20b423c8227122632220f0c7010e061bfc5aa41d5a76e0dbc25141cd942612d20e5ca590a7e29720e1c4a90b4a1cac41241b9957e14fc56e41b58132072c58c41ab8cf6279c4cc41a58d4a0a3c954415d86de260a048c6ff0bde195c3908899112e1e94422883d065a36642da940b11d246144d284ad07b206ac0484123939a0fcc94a41018e7e23ca073c8271075037618c939906061cfc09a40d7863e2e32009c0130d260d1c033846880271a4c24b8012819b112436285a105520a9c11640c386ae083411b40af8cae17bc37f86810e420acc0b687f3034e14bc3d7858708ed021e5cc8323186502162b087cb21823eba040c3c1010207a4278405592f21f72018c055010e00c48ca81d50062021c042408fa66e2c1a042cb07266e015202ecafb1d9e2bca018c087010a00c4135803100ba021428c85150e420154380808709f60f842f3874510ee3abc136872127ca17cc061403180ba00c4042872100aa1c0427d812324a6179c3a2844f10fe21dc4298eaf0aa217cc54284250102122425b8a908063021428c8515015e017439080550e0213ec018808f024612cc2f3874b061e0e0c2ca879f0a69023e01880850a321454057805d0e4201543808765010e13ec56d84ab0aea151454b93e50922508406183e10d26422c2f38af91132225c3a5885320fa0c3c43582ad038e18e2018c08500ba1c84043805510ee3abc0188adb0aea15148458a9727ca1092018c8771d5e21fc3d280850a321454057805d0e42021c01880550246494c2f38a971e362bc4335814f1d9e099c5558b45018615f41b8878c810b0174390808701ba494c0428aff1282033443f887710a6211475793950be62aac212808108161a940478af8819b250447b88fb0e42015438084fb0afe1d243a285ed0bea2be40408aab139e15f402480cd05bd021601880dd24a6017402a85190a2a13ec763872101ae02149ee40d790ee3abc2a893951509021639087010e8a17b406b87010e421d142f3873b01ce109413d90190d3e446c44383bf010a054401440e786e212c41a88c6102a20e1c76840dd81ce1e0c043805d0e42015438080310ee213ec56d8ad702022a7c0ae87490e8a) (ReplayFast.packedGroup 6 0x9b42c889230b2d0b361ab930f13710b2e51982b79446154450f407d891a19d41d18435087e01f48f8427984d60a3c149819506ee0de4780810a84d70b2c0ca8377056e3ccc030829904f60de49328ed70dc21b6c2cb887b090e0f941f984ef04f2327457e826b15290b2e0ca8377056e0a3c79990b100c23c0414c829304f6145421783ed24ca1e0443d86370c7a1ec413c89e112e607da15bc28f06ee0adc760848e856f0ddc150410b856e042c01187e9052103c6078845d045a1d72010c38d00410b060a0924e83d71cc40c5875883630fd44c4419b8f9206c2074c1e703360b3c07481ea85430a846f58e7d030639da15cd01718f63acc87885dd169d0a861508e1d1cfa05c473b42a19cfa0a84704817d1ced0a8615086b51d823f72150ce7d1b1e061473b429185720bba142c32522860bba121c7ad10a908ae353849e83230fc42ca822a825f4204055cb2f240e0644159828501562ba40978a7704862b8c32c839505422b0c56f94410e5215ec1b787f506a20b8c59a8135226e2b92142cae903220a141ca82910e522b0a142c12f05090a460558ae315d21a040c8812f14ee090c3b7839515865104154889514521e6c1508adf18960d4419b829085432ba4055824315c61a040978a7703220aa49384291912e064412180ab15c619643b1917505662b7c2d18705166a21bc57284a7121106460978a77048602ac5718659165e269c14884250322031c574429194be090c0558ae3025e2cbc4d382c104ae22344228853052218b41508a2904221964783896315ca071c9898fb515c10b06148862d054228a41218a5f025e29dc574938315c21c9c2d74291848604bc59789a714ee02ac571865905222ba434084d8852304bc53b8a5f055e2cbc4d3824301562b8c12b888509420a4419d42a185422ba40c8c2c103221092160c12f14ee297c12180ab083a2b8a150c12f14ee090c0558ae3052b1a041544291825e29dc0c8836b084906467838098825f019404c40ef8bce1f62055d3b3013202ac0328a768157026419980ab158604bc077413182963c92097d39d048503be597920681571ca42bd8a7706de00641218ab309520c8492b8adf0b4602ac570893d1fa20ecc550839f241d02ae53b8b2f0c02307c4b2842514be269c2af405980b209ac5e685490aa22ac202cc26b01562af413580ab21022c1c02c8b030cb60a5414883f901de28cc3908683025e0a8421284c911263cb4098412f84d602ac8408b0700b22c0c32d829505220fe40778a33150204bc1ca8b3314d104be32d829500b209ac0558b0305221a0c8408b0707f203bc5198a81005610945668f890f662be2077cb0716061c849ca8b0716061a0c44c88450d5617b457c9383025e1092055c291052a196c05582c103220b2c44c8895108a1e6c2c9864b0aa2179c55a893b14b244cc07741918e424e5444c8895108a1e6c2a88eb514460d644dc8b2b03222962165c72127290b0602c841528c102ae84080aa851b00c42cd405984d60a441fc829500b20b042be828d157a15240978ab1084a0b2c7d78015156e224c53842cb87f21a0c44c88170a9e113455983af125d0a361658551082a09ac14642cb80b2145ca1b8291058215f402c873104d6105428b90610aa22bc42a2839b15b614f42ad8e8f098e372a160c26b21020b0202cd08104d60164160cb070157154455f40598522420414f826b07f20a54055812f084a0b04a1c806500b10b0614883f90d060a5416040ab81562b32160c899102e2114226864b0aa20ebc2f38b7519e50a7e2be8579159d02ae1fc8f2b0c6204bc44c8af901561092098caf902622b32146c28d048509ae840812984d601840948abb0a8a21ec56c429d9f6229fa094c26b05220a5478093c91dae21c47d88077053a2644094429d8ed20fe4341865b25c61f041068a2284d70d44030829107f21a0c14a908106be0d941b1900d053a04a450e8a5304d629e2094c3f90d06196c14f86830afa0dbc89690e710ce04a214fc769146a29ac579820d0b4618d45a1429d94fe28c45338b0515de1da41068b290ff24eda14bd081157d0a461488aab053a0a44555829521022ab41608a6f052e288414f842506da44b479f8aa2852f42041608a6f155a0a5c14a865b00560a7c212402b86da09fc015429fa1020b045378aad052a196c14f940b10c23abc9e642c185223ec455542a184fe1abc2e88860852f1a0414b429f8bce17b43758aa4852b11bc148846f15560a5414ec06115510a5e8408aac852b11bc5558295153e151454d429588de105454d846d284e2ab4390846b201a2a8c28487788523154454d42698bae1bac47541e98cea07a2121cb2f15cd08fe33f9148846b0a8414e822d0b360a8414e822d046a0c843998759051e065422e88c714222f7c5d6421795e6083c56e41c18eae1d641008521040609441c24189859601565398059159201541348189144a0704565816f20f2296c157835321ca109414c93f30b162b0a0e0c06100a9062602c8ac9275a015602c8ac9159a070433780550546062400d907718222b0c54e8ac70d1a15943938785112a1e6c10b84331896495c5624217803610dc4f9418980aa016456481c10cde2b345398acb02de1bf410b842506da2d6c44c8897112a1e942708a5b22ea0d84159880d158a069c2d1865f0d12)))) (q (q (q (ReplayFast.packedGroup 6 0x3ccc0d5803b21e6072a10cc2a102363c0479381c5036d07ae150831d063245dc76880f9075a06de6e382d51c7d034e18c837500fa050c15080d322ee3b047d889d50b95034e1508319000a0c74190830f143210940db81eb091e28345c789a302764e0c108836f0e06034c9c58a7a83d70a8418c8005063a0c847998f011e4e4a5c30c81051bae0b5472681c505ee00da0dbc3930f8e1a640db811a839705d417d81a384e2098421241998952158421840ffa4a601e6205876f0cea46748178eab0872120c21d928100f203fc1d186e70742481410c91c681070874041826f04ed034e13880d304e5062e1ba896927620c8c94a415786ea0a8209dc211049e18ec0034137993a17e457e412b972a1022090cdd51bf239c40ab8e52820b211c8d28afc81f33c4c7fb80f3069103ae168800481bb04f406e40cb889200d4198832f01960e4c8fa85a0819b131ca0b40cb86620e4c06640a1803a008c39f8608813b179c0f1842480933ebc56a400594b2001452e84ab013a294c8408a6b0092295c2b883fd0d1a1d942a3941b14d245ac5338721173a1c0444c88951eda14cc19c8b71143640342b18a6080930124529809d81d63ec45344049809200140e54049809229548408a6b000a297436883511e6603e45344049825e0274534804914ca196c0028a5d07f6420453586810eca0184438900d14ce286c530820d127e1f0452d846b0062165a024c69701962954024812f09120282065c0cb0ed629a40028a5d020a047e2a1812e820b121434b80a1a52a1a5c24480a101d629a207cc54714b103ae52c80050a8e2972050d1630cda18a444187170142390c2318a548197001452e839f14aa151452c4005819604bc07c80048197032c002d08114d603ac390800514d23b1476386e114b629648b184ff14ca508c8068a550ef22982075ca6701d6018453440eb8ee6047c065c0051d8e102c3b78a590aa22954241827508720f8c90286ed244d01262a58a58800b0014534804914aa01645328a57210229ac8b1871714b229841cd80cb071e15f474940cb809229540028a6900b2299433692cc80930014a118a68800b001452d9253013a2952002c12b14ae001452c8773283a420453585770036299c5ce84ff112e209c41d93b514c500168408a6b14ae1a344548a6500b2196452a925314b61ca42bb8f2b112e2084413883d000a299c37e915314b2043c2548c4309fe417c2db92b31f820484266810501d61ee406584750c220122090c4cb1ba900168408a6b14ca295c02c8a5524a6296c7958897104e22644228f310aee1ca420286590ee61a3445488ad14b2043c38384a91dda01945299281091e19f40028f11084a0db409b83b1027613746ea8121020a1ee40c588e91e8a1abc23a8b9a83170a041418fa4827715dc2638dd4826f12a426d84fb098e13146e882b91b9900168408a6b14ae3cac44b88270aee298c00283b31076131c6e8412b81f204ba08fca59025e153453440f98a9a2962072ca9700b22bfa06fc195032e01f422d86c481bb4f24793406780d2019c07180e11755028606f92bb01424dcc362806900ce2e9a035c1390af6225c439882702e6137200cc0e501ba0194190806100320da41c28449086d006600c806b0849039600c800322fa03e200cc01924ae0194190873300c203941028369214202e44ba411b86d204aa07cc2b302361ac461740e5803226b2035c13b0642037412a8671182201ac0c5844901ca04dc39980f9033207ac06d81a3023d062e06e89b4813b154452c406b86420374030806f00ce01ac30b82f927ce280c0c585250036027209dc32101ba04ec1c2411b8e66046a120c55114e104b63b7812c80770d9c01d4235917622fa0f0c1e112bd08161be807d06fd07f64cb899c818b1da4436403d818a00f20f9c6e909c507b6399897c833722ec28840dd8e66495c4be832100fa0dfc03282a300c20da203ec37906ee01f406e8a111dae10da076d4111609037609b807d20f5030683c8c08814b10b417e859680fb420407680a501ba01f40ca837706f209f479380c1084a28640cd8f0103e63e840f641f3971625da0f6ca6514ce29ac89c8a608337029403e842521022864060819501ba3c9c076837706f209f40f982a11cde371c71f848f13462e3c506892518ae07b4112913903361fb20f9c0dd014a0ddc151812b891e0a8208fc6db13f503b603e8379089208d43998bb126f2081461890d8814b01f40ca837706f249bc15d834901da2ec49bc81f3014903b61bb8ed10c7e0aec1a4919100fa06541bc82a7002603b49c7830481db3c8439e92a08183065406e8f2700fa0ddc1bc81fd04060f3413c89bb0546090411a9177052642040769241084a28641508e6f1a82371c6ca82eb134628345c7802d05a204ac06089470d0a29a43d188990cb2211408f40ed86f2065403e81fd01ba3c9c13c908106ee26ec1499177046a0a8c101842504d628641508e6f1c1a371c35882f71346283416880ed0bfe27bc8894293a12a3c043718b2084f301f40ca837706f21cf439c86b106063c84293826b884a28641508e6f1ca238346e381e705a24dfa085c17b1b29037603e837706f205b43e882e301ba1cf4358407d86ee0a84147819504f609ac149837906ee042c03e827925160a640708a8d05960b3454b80590896) (ReplayFast.packedGroup 6 0x4bc0318a93015e3c04547401f811603040488363003d0246031809101323e8c53640999f6201dc7df409190e2403406080050122018c045836f013219e45498a8f1232287a04cc08b01824034002809106de0abc39080610ef61e04371835122d220f404c86eb020a3a1a04cc0050e064a3c30c409180c6022c9f293ef0bce3e8c536900d10e22a3c50f836f0b11018e045809901221a8403b836f0136024433680990d4201dc0608003000a022c3908fa106a2018c18d84251f2e1264438871727de455c1f980d7063e037446f406381160264048809b00c61a8405c866d1fbe4b342088155054a03dc041c0310bb5018e0488fa10182022c04c8fb100ee02e404d80910cda000c00287210f061dac1a880b7063610949f782991f2e1a641f9849901ae020c0ca937b00c502e604d80910cda304c244807d0b39026e048866d0c6602647d880770182022c0978003000a162c097854b1445007e00f82048123026c04c871701222bb455c839b0cc2168c00180050dc61b8404587651d8a0a6c553887107f228bc75f88411ede083410580770426109204dc09101362ae2048c0990182022c3908fb100ee02441b78f508123030404c8003000a022c3c181290dc21c5c0698ec501220b242d640919f6201dc0608003000a1c5c0458ab515622324462809081530e540c44099a01a0264054916301161e0c09484150172151455c40a99f62022c3c180990252030484a877b22c628bc31e8aa715da29f41068f2d0b461e5c02a88990aee2e7204cd3c90116018405480990182034c2a591631571034e2a58ab50bde45644308eaf0ad214ba054d0950ef60304002808b0e4219b40548aed157228bc1cd809b1d8a3ec425381b314f902a6336863700c207840608005082a022c0698ec71f6206bc054812314f228742f7839b035a3a548ab8e448247195415785e314562b4c10683fb095602043d08aea81533b1c060808b0afe01840f08ab501522ac2069c06101820014045876b1f62015406988c9156a288c1b98a7081a700143908765095213fc3bc8a7913220d341118aeb023a1092045c0611f62022c84093c9024604a45418005157e034c56789d9095204ec84a877b146a19cc4d88af282771b8438b8ec5042d034e84080d301562afc7d88a8301824f2400282af0e061da4091808b02523b1c040821715ba2bec38b83fb09561694391867f212a1eac9fe8a3481a742040694123a1022c049e49081157e403410b8af301160e6c33085a31f62420454193c9000a0abc3b4866d10e21e048b18a3506a21b84106856704663b14420830f155a0fe45c2903315f6514c21240d38116152c55f408ba102034c045898a81a7022c9e08af28117022c8408fb11505022e84080d303ee41e4107866d000a2b741578fa1080a0d441b28baf146a052c10683410ff21e943ea8ebf0cc60e5c045895281a707dc58080d315ba453c10740d381a62dc451a40d3880a453c3b480c10dfe168c0308005055e2d0c0698841029614ec75b84a713b21ea2069c2af168608341a993a68183030433c878101a603047d88061229e299c1a8836514fe2b640a68a7f14622aec7df8717040e2bba069c0c11f6201848a78a670cf23ccc7df840506a20d9437087171dc2052c03b8a3115de083415783410ff21e943ea8ebf228e198a060c061053a03040308871146103069e4806121022c1455d80c114ce40345778567108212849db40c180c22a5205cca8b00b22b5a031c27100c60c02043cd871aa60b4c6ba406380c61f4a033c19d03ea1ac476781be807b01f4000403b89ee124c01d8205064e004403e80871e4500ee01d87bf056a00ec178814705ea07fc214403b828200ec21482b5224e0a1201dc7330ee202e200fc3191f42007c13e80050e063c043a0830f00761a3c3438681007a109201dc0671e661c8401d8ab9152621ec04dc54515ad019e7998f01156a2a3c2a2887b15a500ee2f789ae803f0e043a0813b01a604bc03e837505423c0418c8005003e3d6c33680870182019c7d9807706a600ec0ff8123038900ee150824b14460c7c283851d1c920b546e9401f8276034c03e812f0632001438183751e020004187831d01361a0400f803b13a608bc51585ef0ad226a201dc76b0cf600ec5b8923f01b622ba00fc3751e02007a04dc31d027601f418c83751e02050c00fc1c513d200ec00f80db1e66026a0a1c0d3027604bc18c80050e060dd4150830f1f6229f450a867b113a2ae421285070d1e0db44a7413b82ae45dc1ba82a1063201f418e812302762832091c3750002050c04386710316092c1c881230c061a5c34c86b1084a46d412e413b81a6055c18c837500fa04bc18793630d02001438180db01c604ec4ea8e810b1a253a0abc15700fa000418e83510632001424781eb1da2149c07c8ec1075a1ad42128c0104be0b546bc40d38f06007201ed29715e900760698319000a0c740cb837500fa050c1508d0703d608640d58b8f007a322c7fb942d02ea00743768007016900f618c8375000a07ac150832100fa065c0a1831d043206ac4d18d0700020c7c1e6830f1b8e0b5c16a8e3f0396001c0c58d4112d2109450681fd04c21a3c1408d9505f6253c056862b0079072e0cb831f063a0c6403e81430dda091c0e58159140247cc4e389e9073a0e8c21a41ab863a)) (q (ReplayFast.packedGroup 6 0xacc082896f15d5045e32c86fd111648543bb80e9800a030e1a88090801b003444b93cc801b17b432c86810e421bf44058f47107a4c4c97e85d716c64c2c0f383d302660c3c061836f09620034060835106aa03a40688005250e24e4159889f1fd62382061c5ed0cb21c841b789e481571094538871b03c1020e55f8a83044a09a40d686fd13e21974342827f111a211435787d50472222c41e88271e62264c2fb85f50bce12bc57d80c31206082c09d8083031204d495981250b761f340e78a1904c5020e541822504d206b437e89f1111a211413f80c3034e1a144c985e7095e2bec1138af30cba424402c8aad022e07e433a80ab0106171a09dc22504d21a1413f81ad1326179c2578afb1506044c09a937710e904d60c489d9095213fc82f84df075e11149968aac822306cc580871b14f903d60fe8a2f146a275c50e40f389c222541aa90d11f6e3b2206dca2703fa151c511408f811e2afa01fc1e7007d02f62129081160a02f4565857b040e1c6c9348a67183a29fa05ec20706e21c6c06d8a6706b202f206dc49314fd02f63b2820b0d0a09fc32e8ed30e12484c446901b046e1f5479888450d9e1c9c0d4823904ca078c35780f723fe090c1ef40b98e2604ea052ce6f1b1605fc6f440939da601ce2a68a22809b02f47f7834e804b06949878a868043008406d80e300d204f477a852910be1ccc92f853701ea26341094021827a0134010851f004a044463191110a2606841b08290804b01340109111004a165428f822d027a3c7460480f304da217c21f898d00e61afc8fe4021809a1654160807d026a008421f8463000206fc5448a95117a1bf439280a50b562a4c840801d153202e473886811d263a7c6a78df91dda0f5c118812501250296160804d0b2a0084231843f10be01f409e80a50a3a1b145cc87950a6a01c410083cf17ce2dfc50f4021809a04d442f82c10b2a497c010853704de43ac2238a9d153e15bc70b8df902e6368a010c3e700420f1c1e1827513c611945f1869d115d09be4f1846084db217c09e90f90a6e084a135c447028d02f610d80bc823709bc9bd4007800e046a047c007011d09a600387c481cb001c0724117800e045a130c007091d00e6003803884bf001c2d9425d800e172a12cc007171d09560038940849b001c507424b800e2742123c0070aad08fe00389a2847b001c12c423b800e2daa11ac007169908ce0039206845f001c4484219800e4b5a109c00704d9083e00388f6840f001c58141ff800e2b6a0fec007146507de0038acc83d7001c54041e1800e2af20e5c00715f107160038aaa837f001c54b41b3800e2bfa0d7c00711f506b60038b068357001c1b441a5800e2dba0cec00715e105c6003871c82bf057c4c3817102fa38020ccc2a5053e2ab203dcb9900f608f209fc711027d062e0038f2d2502015c05293e70e3a11f424c851908b5055e003825916f62bf207ac24d2222000c07a4147950a016455341438b324a0423e4141800e10da091c40b0245041e37992ac807f00fc083413b8eb63cea094c6510c8a1044207939707aa0edc25d86b8824714e429a84bb046903be7bb80ef212103de10587d5083208e206ec7651d5e41043d440638e46018a06bcab901a7016454340cd819a2c9c74840c18d02259c35540a58b3a165c3cf864d028a0292031c5ed047d015e792806300ad00ce01984c90a69026e39484a9013502e654c857b151102be88483c9092e1b1204dc70f200902660a6834281230c64102408b86320acc39e92ee80c71bdc15e80fd0751018606a9027137d015e39f8798806f196402b401f826a0b8a003c01f000e453c0024007800e1094060808b0e4200dc1a882230132007a01bcf33003f001c21280630182022c390801f20f200144388a1f1f62170c536401f80c60304549801f0bde2a3c01b8f3f143d00de0318a930182007c2f78a8f000e1094045803714da0db4979906b14a900de0318a93003e03042f78fad151d007e060808b00c62a4c00384250e42007c50f827f0cba27941b68fb114d9007e060808b00c62a4c00384250e420d948bb8a6d06da4efc44b83671e0220f41508005151e2a1c4d282c7097d001e031808b0182007c097800700c2287c1b2867b27060a3c0d28037170e2a4454281c7152617b45a0898480c3022c03180071f4629b40608091000a007c2c5812e800f3ec433c80910ed602bc030809b14460d941478211000e2ae434c830a8137026c030c0af0182024400287030116007c097806127de1bac53e8af5055e14fc56b925303320152030c061015e030404880050116007c09787210bce3cbc43b8eaf0172162c53e40b98182007c097808b130a19e43c18813140e2a944fe8fae80c302bc060808b003e04bc390876b00c23cbc43b8eaf130a02e440989ad144102e65178715154d018605780610bce4fbc3758a2f020a0d943c540af8182022c00f812f0e422dc405780d3112e02e441e8f2f0fc2179c3758a2c81a7007c097808b0f060304297943b0312494c2ae40b98cba1a9c0608091000a022c00f812f00c61c840308899112e22543ea8853107a3b2c79793a30fc2179c2fb85f50dd609a408288e714f63d34157820d06a6069c1a083ff1a1208ea057cb711446026e060801f025e022c04880050b1629c2048c01f229e41e41b180c10116) (ReplayFast.packedGroup 6 0x3b2c44b88270ac21ca48958005244203ae08980ea820f03a401280732102040c11a41058e56174c7b18b610009040e1ab89f1110a25e409740eb9d760782074c01101d206cc84081ad025e50ec44b88270ac21b240f08ebb0e1e044c89b800481d31b2c0128073041a004409790810ed2199c3848707000a03a421282970ac208cc55c86812876226444b889510ae3b2c3cd83f70842052c981853b153607cc0458ab681d31c1c01283570d9a1b248728abe80e704bc03981fc810b1bfc2f580848023133c8408019025e148c0748351012e0042074c0d1003204bc01280e903c22aec0ec8a2281d3034400c84cf21022764012812f0ac2133c0da852306de1e2444b8895012e076c4138ecb03fa3aeca3b8113029637da068d0810469033e1908205035642844b281ed0a3e14843098203091503069f2842506da0714103857727d6225c44a88271eda3b2c36981ff0ede4cec2f281e100f610ac27f883b0d26072a04bc57f028101de7e3842480af0e54119402581d2034439980cf004a29b402c80c114f90096075812f01a2033c5378057031215dc394868d03d6009403b801b14fa1964a1c8899108a29c438385471dda29d41a88405012e1d5c5bc8384812f0cbc1988329073a098404b824880af07ac03b8057022d009607480cf01a203ac097844914fa01640128197032a29bc03b87830afa007408280d101d604bc081851f091a165a082c72f08ba1d5a081c0cf14de034453d8faf112e209c08187311f220622081c0cf14de0344075812f00ee1d6453884fb0a2e20ec0c440cf819e03ac097859d01d604bc0688ebd1506040c0c480cf03d604142bd8a710e0e147c39480770042112403e801d040629f42fc81fb0cb21a043a680011dda34940838120820b034403b9434819f03ac09781eb0906033a074d081150503460748a6f03d6030453e8a7f0dfa022450588851d5e04140c48f2b1506223442993f514f61a6c39a888b0af20342082c1eb018229f40748059024a0092074c0e90312040e7638a75020a07aa074c0c114fa4204541868114fe1c840f586590dfa03ac09794410af63bb41a8805b008200141598b3514f229c407f9098818307ac075812f018229d42a480e900490306075812f0182033c0f540eb8afe092a074c1eb022e0306060813f1505030606b8a6f24a6062499d84050ede07ac00d8a7f0dfa01dc2bd8f2b112e2254413883d0f3603044f88c4b143a29e453884ff188620ec2f38a7b0d2643ba060d253031229c40f5801b14fe1bf439483510a8e13fc2548a750bca0e5c06b8a6f1e56225c410883d099a0304075874881af19bc34b812281830acc0f586fd0bca0e5c53884ff256612a435b84cc81531c84020800506a20b8c08182b30cb2016c00183570182288c44b8b350a8e28ac51386751dce02a2044c04101d1016e12a8041000a0d44353808903d60394159816d05c6322c41a81ad0e4200e434e808b0e7a10949df836d11322cd402d819d037607f2044c041000a0d4435386fd026601640a380d7004a22e445e868306ae287c0b682e322ea069c6458a8f106a17bc54c84770e4211d4238872d181e02243d741338266062439280cf06ae01040028351026a154427f8a1f02da45d40d387af151d04d610980cf02660624392835704aa0104002835114464a0476292d10dee1ba455a8ea9166a510455f41339d8e084a060c00d277e022c212404181820d5402080cf848229b2020c2c504c203041aa804114f6033c5378a710d3a19f42a3812314e9033e16282610cfa03041aa804114f61e4411d8077024a06247958577112e033c41e8a7914e24acc1688ee6824b494c08bca75020b151c53840d1a70e29c2060c1eb055e01040e582c504c21a9c84081ad270610949df88951d962c3c0a580c101a2039475b821881a3256c10c40c183d60b14130804103960abc8409383084a06b49df889706da1c843b481f700c720f438182c503c212a495988d910de0b4485a8c8c80ab04bc028c53f03c101062e78041007208ec0f582af0bda07ac2d28769232a078486981f6808342041aa88b51162196416282610e060d4411d805100820c3c1024041a00e018c12d827d084a084402040518cb21d8c39185ed0cfe1c0c4a38b4713ca0304170816500a2225c0f2858d01a20c4416384d10f4d01463b185ed0e06251c1708165112e12f4163907c808317b4803930b21ae071c43f827310a62114352864114dd00be32c87230bda19fc3bb8037111a222c06888530fce20f498992fd16c64c2c02081e507a204cc3f1802f116100e60e585ed0e42014401c81eb020a109402a81c5272a24cc2be889903ee435c429830f0b8a4c4a082c5f3113221140824055807207ac019805480a7214c42293132592071c13e805280ab17b4390868103fe15d43c2889910a6211498981c700aa1094082c1e322ee07f202ac6a5043e014c1268b1680a31c040f040398bda16940d7820f0e421a043b2803906de27947a890c505c203040b281ef1132225c44a83d301a204cc765893900a24edc15788110fc641f426893ff0716110c1da40398bda0ccc39086810eca189c32b824d04aa06748ba8005055e0dbc7a88897112a134476580551f8a494c10c400d8e421a9c32c86fd001a045c01c836f26b100e6199874106a20d5401c800522ea))) (q (q (ReplayFast.packedGroup 6 0x6c8408013160200dc582800706c20224150401f8a922a62009d081000e0a8c02d9403099e0664022800506c2007c0094045808a1094012836b0036420400382a3099e00dc4ec81ad055e421c3fb8abf09524cac196805c808b006c84080070546016ca018aad099e4f944e18b091532179c23583f90332056c022405b80360342017c01b21022c04002802f2102006c0d6841d004900be00d908104b200140d68037160a1bf40038225084a4e0c57d802f095d01169c18afa806f006c8408235008a420400d81ad006e065c0ca801d099e2afc2a38add08161ccc9158ec50dee280c60d81b106110116840801b006e1124580801d000e133c02c8a990e662afc1179281080a48ac0228191183614d2022c67d267202544fb40378032006c8408045155a133c2cd829f00364204580804500b22a640038037035a2afc117810f080a4a040128005055e1c1c190867d155a1da427d851f0a42070c245825115f610941c2894925a602b412290eb010d0116840801b157e06b47f693368073168c2d2819d1292072a01bc7330642000c1b0880d2142147c0e0401b8af600941b784cf0036009401b80f3000a001c1b0801f226d00de00d832100321ca400380250ed206cc3408037000a0abc1b7857b167a225c44a8ecb0072071c0f084a90326026c19681cb0c5e06749c181dd1f8a19dc05c842509f601aa01cc025006e0014003801b06de02640ff8321099e00e4212828f042209cc138830302d619147ee853a807300640d9868106de2cf444b8005013207fc2bd82af0e660c84394822312960d440a5803906121bdc15f82bd075614ea01cc827055e1da408981e10952064c19684dd0396067427d875a806f006c15580068037006c0038039006d004e1b082e30632133c3389403128a06540108013015e011201bc0370e52009400d842506da1a3c7a788951d96001c84080050446421c1a8823f008206cc151803f840a00741c040378036001c01b803986c2043201bc12f0ac21ca4012801b084a0db43478f4f112a3b2c44b8769000a0abc18d908700c608fa015c3610121006e003828f042200ac01b93830036072c3ce81c711662d1c0e285e70b0a500c19581ff025e15040df4037804a001c015828f0af603cc59f800480570dbc012401b8366004601c8206800f00dc04e803f0022006c015872900b6001c0d9405b807e00440158079004900fe01b801b00561ca484080250ed200fc212868f06da4d7c44c88951d96023c04e871b017a09fc0df805b0daa03da04ec2b703f9023e0888a2e807f00dc00d803f039206ca01fc02b004a1a0401f808b011e003401c408f94620aa4103403f849a00ac3948025000a09840d58cf7007e081c5ab8aba807f0abc34087290ed216bc0f08039263a434a01bc01b00561ca4012803703660784254803f040e00e427f808f084a022c375800504c206ac2f38cf70189023e27f870100561a040fe802506da4efc979894f0a16059444b8895000a06742fb8ecb000619d41588ee6807f006c01b81b3005607f43948011000f001c001824d004a033c40a84250bce2cb201bc01b0056009401b8a23052a2ae201bc02b0022009401f803700f31c6c0678424806f00fc0088025099e4204015872900361c1c2a38037019e001c3b79081084a03d41a88910807f004401284cf210200ac394801b0e0e151c01b9281007e28bc518800d00f2109405480f480f31dbc9358079023900fe012802b0e521c1c254871b219210944458885104e3abc2bd943901ba3ebc15689ca806f2b5c51386810cb20d5c1e78eec803700ac00880250032006c01b93e5084a00fc129871b00f7151c513403fa7ca1094394836d26be225c41e8491040e078458e80c0806f084c00dc019005600943b4801b006e07f410381e1037e0834334803f038a15dc79583f91132225c97d93b5039500fe00d8019006e00440df848900be027c8f78462806f0044003802b004a0adc38d8425006e022c55b8687055100de38d84252192223444288531d5e3cac01b8aa90116122425b8af6806f0dbc2bd90a280371dbc008802b0e5200949f2801b09224cec06b85e5084a01ec060842b06da1c6c129869326be28c451084ff145a225c2bb80e6805700448408025035a28d41348667041a00ac5808019160a1bf44f8888d11161f5441e8abf011e310c99184912676179c77186c48057420451a81ad004a00ac8648abe8057004401580070006420451a888d108a2054067809c805700948408a35041a09a4008857f0ed22c14041842500564c740d68b050dfa27c4445883d18862afa015c1ad160a1bf44f8888b107a22344298885099e27643538667120623fc6138afb16c61d1c43e867f095e4c4c91785050a06079c01b8287082e207a008d081046a03a4039802500220b940814011825e158400880e9000e0b140398025041e081c0d9852f00721a041268899112e022c7988845104e20f421280ab06da078c421802b20be4acc2fa847b007d03a60979081020e06b400881b3287622644298f310f4a06bc107874100e60094074819d03e2041400281cb2206022c0e3842506da210a074c025025e01cc0839081035a00440d9856101d2045c1b684250eea072c07582ad086212a40f040eba10206b4a1d8897104e158439480eb2459045e399943b112a) (ReplayFast.packedGroup 6 0xdbc994400b81e2057c0588021032a065c03e807902ea1bb40058015058a0c64181809f1c06377470888091a66381c093802d01920c549c480591c29027e18b8e0c80f3027c70680791c2d027e645815f01360054171815f01360054645809f01620654010837505e6001c2cb873f273207d41ce821281373ea404d409f82be221c00a83951c1a385c04f8185233235b407d8061a1be0182078c76f0eda1bbc372877102be02c40038025003a008401784ef075e03c405b891f01e632941b58029084903ce3b880250ede1db40be89c1029a340c67385a915b21d0c86240f18ee200943b7876d1a0a32b41b789c081cb307400340b1816208ca005c7711eba3ea431f864702d2002c0ba40d1872a0052058c887015f02c400a40a180ca428400a409d811200fa049c59b0972024a04ac6810cb20252049c9ab0b4d01de1b08076805f00bc00a407786ba005202dc2a106ba024a02cc3cd1311011e354809d03062654067401b9b0205f46b340179d0a05e46d14015804a001415780150032006c02380590e120d5402d8ad9002e2b7202dc025000a01641aa80470a8e1b4455f4059808e006c0ac8025043207fc0d6836f0aea382a023c0150205006e00a8007003600940028015008e0164003805b025e063411a4059800e016402dc03102850166003801b025e00641038025055e001c0d685690b161cfc0fe8059084a04c40e6405981120342020c0190082001a023c0150032001c0a08041a43e010200bc36f002d010639f807d0062065c0ca91930272011406788c707d204341e2401b8e6e045a00ac041003600140039253210200941aa8257110a3abc7638059028e005454c4041800e006c01cd2531d8e039200dc005004a00e400d81ff040e0104368807680370014012835504ae2214757888d108a10742128659000e420400d836f0d0203cc7bc81090b5100e60038025000a011c01c805b0a2e42041aa873104ae10744428425032e065400e8eaf01e21d64389821706de03cc7bc85a880b70d54097841d084a3c1c2ae80f4807307fc0038025000a011c0a08731210200840cb8195003a06b43ac875d00721a042ba81e10df6117425581cb0e4e4012023c0af0466016c0238077a10206b2023c005000e3b1c3408025025e15a40ea81fd02ba22547658899108a0dbc00384b30ede0abc0e280e508e619f403b814b1fe607347e28351008210941048207051e3c441278731039624d402380fd12ae067203bceb701c9016e0028025025e06341198077083a1094384800709660abc792814b1402016c51a828f0702058405083a880ef0014012841d00ed03d60dc82af031a086419e40b1872a001a038c42504fe07f2014c6a501421cfc27784f307720eec08c827b00e200a410e8cc280e309ec95181d1016201c2073c5e7019d0346108876f01ea03ac090811d01ce04dc06890eb0fca04a436e814e80a71a940294165907a209c959905f061e044c89e41078dd23b1205ac08901d2041a056c6a70159011602280b480bb017405a406380c602d20a1c1430169058e353826a82b7062c05a41478d4e051a065c0cb016900ee01d80b480cf019c05a4019803202d206fc0df0169039635380e4829f2dfc05a4149896e02d2096c12d0169003e00780b4827f099c05a413d829202d201ac035016904ee7ca80b48113022405a413988fa02d209bc9a1016904d65c880b482672e6405a412b8d4e08a2092cc230169048e48580b482433f0c05a411d8b0a02d208bc78f016901d63538074822b1a9c3c94111889202d2087c14f0169017e02f80b4821b075c05a4107a84202d2082d3e50169040e3ca80b481ff1a9c77940f9822a02d207bd0bb016903d637c80b481db1bd405a40eb8d3202d2074c6970169039e33880b481c719bc05a40e18cd602d206ec4910169035e353861881ab122405a40d18d8202d2067c6c5016900ee1ad803a818b0dc409c40c18dfe127205fc357042902d655c80bf084a03148bb90811602030439480b5066604ac0d987071d82224c1a88af50d0e3bb43338a2e817f02fc19980c5816a001a060c0b5159102fe8408b0106e202d40958e84817303fc0c740b5817e06ca057c28d000d02b6048808b06a2097c3fe40ab845e2afa00fc01f15b902a684e8162813f383418b8e16813b1b143ae81368137035411080b4813322947f18168812b1c248a98eed0e4e224c57b405180a207fa047c065000d022603e815f0b02186a043c0212165020e7428da302fe37e2010c0210062001a03cc1851ad90086018807d22ee42040cb859500f2051401084a500ca020c043830319e246647d482dd0345021e00291a113d9020e0cc83cf08164c0c275845e80f301e4840801c80ff060c2fc4079828a0c847c3852a80c7038c031406b81f20982031c0e101aa2e4202ec4c90ea9016e1ab855880af03ec8cc4045896604540968ed50e7e01fc33581710335009e0db82a0804719440118027250616fc1864007800e062201bd39905660c64183802b19162c42017c007005e0622001c0070312000c582802fa0c2015a001c1ad000e06243a086fd000628d4134808313e21094446885301160acc18c873f24b62bea001c7410d4e000c003818906c245d40768395063226f439f89c102b232c470c92eb05cd006e56e80138a8e2afa003c013005e)) (q (ReplayFast.packedGroup 6 0xc00e812f0ad2005c333852d001a001c000805b02de006460e80050176008c934801f1dda223444580e101c618b434387d5107a2b1c57b88eb15d6239c54887cb12f6198c68885f10622023414540198006005c00e812f0ad20004044800d000e000c60e845300310096006800700060a841ad800524d20b0a00cc42524d2001200bc01d001a001c8bb807280230034003917701b5003600680110a5a006a009d1770aea14b400080170b36165c4e2921b01ba104c0ab400da2ee004400185750a5a000408f85490032036c018813d00261094934800d0009004e33380030002414c0828005047a2a141ac858280230044097801d00360044097801d000200d48bb8a2700062b643908493000a3b4c446888510a63abc2f99395084a2a7c44980d502922b52008c003000215fc2b48011092645dc002801301c201cc00fc00300023b4c9348885084a3abc02e88930091004e0088001003215fc119817105b1004600a83950035003601d8089026640aa001c001020602ac00e82348003000c0038001025e00340ef943b112a1e6c8bb801100e63b4c60e80048023000c0038025001a000409781df2876225c2b480110086081a006d081046a00060018007004a45dc00f800d022a01d4000802e801b007c001800722ee004c015800c8003009400f80130056000c840807d079e000401f83510059007e001800700ca009c0018007003e3b02013c0130056000c84083ce803f0d440098003000e45dc1269053000a00ac8408027035a2c1451a8931003e07a457940278006001c84089d920a61a043c288950f36008c44980108027000c0039081004a27648bb824d033200cc013835100720004016821b00261a043c288950f36008c88c80108027000c0039081033245dc0d6801d002500b6001800722ee0934840842500b200b403840398006001c8bb807d0576026401c804d00ea02a201cc07d0006001c7d48fe30c35009e01980050006001c840917705420974102919100d606f450280268067000c072402f8a52166a012c003011d0036212800104fe036a001c003005e0194001c03d0cb200e40019177001a00942ba8033084a01641b88b5b1d06151c44c8351008e2114934827f000a4b241f58ab6806700340128575000600f47608351012a124c0024025a10200e4055400d8072000c8408add0d0245dc5138ad9007a196400680050066061c769855d016e0dc44468081084a014c56a400d8926000e01e86590072005401290810006014456c800d0566022c21289d5017e031c51383510089014600a90810006009406186d0807b420401e812f0072014201ec1ad007207fc02b82070e4200442ba852f112a3db4765803d002a00940568081084a1b4c0e2403d840e00e40ff85750a5e226442280110e421a048bb824d03fa00f426940578a2e028201cc0570071016e032802e80b302f4518405781a2007409786591eb2015c4468845110a3abc2a6801d025e2afc340856928f23ebc2128b73156d015e00e812f01a20e54002805b008245dc068404780f6288a022d17508ae2b4a009d081000a004c019404382ca0782020c35900e500f62f98371113203bc7988407038900ce1268add03fe2b644bf8a26805b09fc7418a34804702ec3bb401d803a0224011811102b6008c0058cf10056409c04185c11b2a06046f7401d803a00541628023005a002c96a8cf10056409c01991f324420c6439e83030796010c92f82f3007a07d4052820303de067c1e683130fde25746a08d2902fe34c2019c015205e1ba4910401d804600b40058cf121020aec019902f0dd200741834033983a00b40058023005650b40cb8087006608ac06680d28067008c016800b19e200ac813807d010e420400e913d02c6008c016800b19e200ac8848046805b008c1ca908109661cfc929801505b20aec016917702e2008400e858f060a47bc8d0812b0b9218f429a402d872a00b2011c033286200cc1ca80150016054416c873f096600ac0b880410b32163c9408f2d0752008c5ea4041806200ce003800b005601040198fee8083229400591d70b3500ae840802b020e015a015c0371d8e01040158093032e4c0c678807d0d6a02e420584ed17c6117c34e805901fe035c0224059803a284202bcec7008200ac0498195081648a42258ec50dee4c9a020c6a51d8e00dc981840b008201a4036806f090e1ec422f88c7213a166403e80458d5201fc4ca40418d4a4c0c7628033097600540aa808b014d00de07c805f01aa4c0c015812d0c7e038401b85990d6a018c03e80cf100a4aba01bc02b008a017c06a84eb028a1672016c065002900ae03280ae80370564005c00b002e05dc0bd802b1ac602c400d815f005a221c020402d82be005c01690af1f8e02da016c01b02be02c4010813c805702c40af801b002e002c078908100b20b6c016805713820e640808c8b00fa1bdc3748319006e0bcc0158305021e038408d806680af057c030839500ad01660af800b002e05f40bd80150136365200dc01b02be002c00b817d02ee02c46f79081002a0b1403e8c8b0002371c00e8e6f03de4dfa016c00b002e05f4085401b82be01f4005801702f6221c8408ef1005a006c7ae821b084a09fc51a8575144d00b604d815e802f3a14840815f001600b404d8016805b00540128007072a) (ReplayFast.packedGroup 5 0x4001800703fa42040d6800d0012002c1b8805b084a081c044821b20a604ec449805d000a071c0e580e1033a109c9c9400b80120074005812f0022000c84081ad00b6081c390800f038a15f4346878d1132205c004800d0002086c0928123014631040df40118006003c0e290210849003e001805b040e00240069081035a000401b812f0ad2428c44c889710a620f400881f70966003c4ad819d03961cfc0604011800642040d68009000200dc097856900b6081c8518897104e1c84267850103c2148c04b8ebb0022044c6fb4011800642040d68009000200dc097856900b6081c8518897107a0034004815102a600040448037025e102c0748003210206b460e80050e0625ec3e5830f0bce0dec025892103960384042819c8013000c004805b040d002600181ff00aa000c0ff8013038a0ff484081ad0e421d043b2800703fa000400a93ed1132225440b8f6d0022005c2129047001211ac0ce803101be1682008c00303fe07141fe9081035a15d40fb80112335005e00181ff002607143a080152102000c0d685750e420ff49f688990f4a00340019081035a001c0fe80010112414c092813f000a028c0708819033a11ac073908e802b00340019081035a00041b884250112049409f80eb043609cc7d484531fc2036406780e103a6059a009c00d000642040d6800703fa00040098371084a02248298453000a072c00a80d5029204fc42780cf01c220fc2f3908f03390056001800d0ee2000484081ad00260dc4212821b01da091a009c0110002000c0ff800d0ee2004c10480ed037e15140f04013800607fc009801500aa0004044803101aa168400586b5026900560008013001a1dc4092821b016603b49528289048e00c40144013800642040d681ff0aea00343b8800703fa00040448013084a086c22980ed039606fc2d28687127a19a41ed4013800607dc84081ad03fe15d40038001018a22547b6919b07f603dc0df400d815e006a003d17700ee024400a40038006005c1194003801a001c8bb80028023052c0054003801a000c00b8399000e000400c8351003e044401080110cce008c2128e8315b2518405a80128047005c000801f022200443338019001a0d440018399020a51848a98687004a2b542a48a90803f0034003801906b600040448003002e0e643b8801f084a03ac09f812501c21bb40278be70021007e0008003001a001c00c835b000a022400b868f06e20e0c0658011030e51d456c40198002000c3c1809c802f000c3c18001002e0d4400c809d025d0066006800722ee003400b8007183a15fc0208004802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30166 : (runProg 6 (evenMask 217) (s30166,get4 s30166 0) p30166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h91 h95 h96 h106 h111 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1012 68),Z4694,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),(R Z5777 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2697,(R (R Z7306 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1189,(R (R Z4824 u14 14) u78 78),Z1189,Z1189⟩,⟨Z2056,(R (R Z6098 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u53 Z2808 53),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z436,(R (R Z4046 u14 14) u78 78),Z436,Z436⟩,⟨(R u91 Z1387 91),(R (R Z4900 u14 14) u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,(R Z6581 u95 95),Z2248,Z2248⟩,(R u57 Z2949 57)⟩,⟨⟨(R u15 Z723 15),(R Z4516 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5557,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u46 Z2455 46),(R Z6973 u95 95),(R u46 Z2455 46),(R u46 Z2455 46)⟩,(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R (R Z4757 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z5801,Z1937,Z1937⟩,⟨Z2717,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3978 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1222 96),(R (R Z4852 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2080,Z6242,Z2080,Z2080⟩,⟨(R u117 Z2846 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4178,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5186,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2287,(R (R (R Z6705 u64 64) u111 111) u128 128),Z2287,Z2287⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z845 65),(R Z4564 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5670 u106 106),Z1744,Z1744⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R (R Z4775 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,⟨(R u117 Z2742 117),Z7540,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4006 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R Z4868 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2143 46),Z6358,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z2908⟩,⟨⟨(R u68 Z587 68),Z4258,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,Z5290,Z1472,Z1472⟩,⟨(R u46 Z2350 46),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3052⟩,⟨⟨Z914,Z4594,Z914,Z914⟩,⟨Z1808,Z5703,Z1808,Z1808⟩,⟨Z2602,Z7135,Z2602,Z2602⟩,Z3462⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3826,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,(R (R Z4793 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z2025 u111 111),Z5869,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2759 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4025 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R (R Z4884 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2214,(R (R Z6490 u64 64) u128 128),Z2214,Z2214⟩,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z707 15),Z4398,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1537 96),Z5405,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2407,(R Z6914 u111 111),Z2407,Z2407⟩,Z3105⟩,⟨⟨Z966,Z4642,Z966,Z966⟩,⟨(R u4 Z1838 4),Z5737,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,(R Z7193 u95 95),Z2661,Z2661⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3639,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R Z5783 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2701,(R (R Z7361 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z225,Z3875,Z225,Z225⟩,⟨(R Z1203 u32 32),(R (R Z4840 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2064,Z6126,Z2064,Z2064⟩,⟨(R u53 Z2818 53),Z7801,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4126,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1391 91),Z5081,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2256,(R (R Z6626 u64 64) u128 128),Z2256,Z2256⟩,(R u57 Z2953 57)⟩,⟨⟨(R u15 Z729 15),Z4530,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u1 Z1666 1),Z5572,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6990,Z2461,Z2461⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z4761 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1954,Z5821,Z1954,Z1954⟩,⟨(R u53 Z2726 53),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z3985 u14 14) u78 78),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u96 Z1228 96),(R (R Z4856 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2086 57),Z6270,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2878⟩,⟨⟨(R u4 Z557 4),Z4198,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1433 96),(R Z5225 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2292 u106 106),(R (R Z6730 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u57 Z3011 57)⟩,⟨⟨Z875,(R Z4572 u106 106),Z875,Z875⟩,⟨(R Z1762 u106 106),Z5681,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,(R (R Z4779 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1986,Z5849,Z1986,Z1986⟩,⟨(R u117 Z2747 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1290,(R (R Z4872 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2151,Z6378,Z2151,Z2151⟩,(R u57 Z2914 57)⟩,⟨⟨Z595,Z4282,Z595,Z595⟩,⟨(R Z1496 u95 95),Z5333,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u46 Z2356 46),(R Z6871 u111 111),(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R Z3075 u64 64)⟩,⟨⟨Z924,Z4602,Z924,Z924⟩,⟨Z1816,(R Z5713 u106 106),Z1816,Z1816⟩,⟨Z2609,Z7146,Z2609,Z2609⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R (R Z4797 u14 14) u78 78),Z1158,Z1158⟩,⟨(R Z2029 u111 111),Z5962,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2763 53),(R Z7688 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,(R (R Z4030 u14 14) u78 78),Z387,Z387⟩,⟨Z1330,(R (R Z4888 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2224,Z6514,Z2224,Z2224⟩,(R u121 Z2937 121)⟩,⟨⟨(R u15 Z711 15),Z4418,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1551 u78 78),Z5416,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2411 15),(R Z6923 u95 95),(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z980 4),Z4663,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R Z5754 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,(R (R Z7247 u64 64) u128 128),Z2667,Z2667⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),Z4726,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),(R Z5788 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2706,(R Z7389 u111 111),Z2706,Z2706⟩⟩,⟨⟨(R Z250 u14 14),Z3880,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1212,(R (R Z4844 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2070,(R Z6157 u111 111),Z2070,Z2070⟩,⟨(R u53 Z2822 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4150 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1410,Z5108,Z1410,Z1410⟩,⟨Z2267,(R (R Z6652 u64 64) u128 128),Z2267,Z2267⟩,(R u121 Z2973 121)⟩,⟨⟨(R u15 Z767 15),Z4540,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1694 65),Z5655,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2469 46),(R (R Z7006 u95 95) u111 111),(R u46 Z2469 46),(R u46 Z2469 46)⟩,(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R (R Z4765 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1966,Z5827,Z1966,Z1966⟩,⟨(R u53 Z2734 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z317,(R (R Z3993 u14 14) u78 78),Z317,Z317⟩,⟨(R u57 Z1254 57),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),(R (R Z6292 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2891⟩,⟨⟨(R u4 Z564 4),Z4220,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1439 96),Z5260,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 Z2299 46),(R (R Z6763 u64 64) u128 128),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u121 Z3028 121)⟩,⟨⟨Z890,(R Z4579 u106 106),Z890,Z890⟩,⟨Z1770,Z5689,Z1770,Z1770⟩,⟨Z2576,Z7093,Z2576,Z2576⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,(R (R Z4783 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2001,Z5858,Z2001,Z2001⟩,⟨(R u117 Z2751 117),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4015 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R (R Z4876 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2191,(R (R Z6400 u64 64) u128 128),Z2191,Z2191⟩,(R u57 Z2921 57)⟩,⟨⟨Z644,Z4298,Z644,Z644⟩,⟨Z1500,Z5356,Z1500,Z1500⟩,⟨(R u46 Z2365 46),(R (R Z6883 u64 64) u128 128),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3093⟩,⟨⟨(R u91 Z945 91),Z4620,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1825 4),Z5719,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,(R (R Z7157 u64 64) u128 128),Z2623,Z2623⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3839,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1176 u95 95),(R (R (R Z4816 u14 14) u78 78) u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2036,(R Z5994 u95 95),Z2036,Z2036⟩,⟨(R u117 Z2783 117),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4036 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,(R (R Z4892 u14 14) u78 78),Z1337,Z1337⟩,⟨(R Z2237 u111 111),Z6550,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u15 Z715 15),Z4490,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1573 15),(R Z5532 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2415,(R Z6943 u111 111),Z2415,Z2415⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z989 4),Z4676,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z5763 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,Z7270,Z2680,Z2680⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R (R Z4751 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z5794,Z1928,Z1928⟩,⟨Z2713,(R (R Z7397 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R Z275 u78 78),Z3884,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1217 96),(R (R Z4848 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2076,(R (R Z6168 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u117 Z2836 117),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4162,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5153 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2275,Z6682,Z2275,Z2275⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4554 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1726,(R Z5665 u106 106),Z1726,Z1726⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7019 u111 111),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3743,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R (R Z4770 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1973,Z5834,Z1973,Z1973⟩,⟨(R u117 Z2738 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z330,(R (R Z4001 u14 14) u78 78),Z330,Z330⟩,⟨(R u121 Z1271 121),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6330,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2901⟩,⟨⟨(R u68 Z580 68),Z4242,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1464,(R Z5273 u106 106),Z1464,Z1464⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6805 u64 64) u128 128),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z905,(R Z4584 u106 106),Z905,Z905⟩,⟨Z1796,Z5698,Z1796,Z1796⟩,⟨Z2585,(R Z7119 u95 95),Z2585,Z2585⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1132,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1132,Z1132⟩,⟨Z2009,Z5864,Z2009,Z2009⟩,⟨(R u53 Z2755 53),Z7650,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4021 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,(R (R Z4880 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2207,Z6426,Z2207,Z2207⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4310,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1518,(R Z5380 u106 106),Z1518,Z1518⟩,⟨Z2403,Z6901,Z2403,Z2403⟩,(R Z3101 u128 128)⟩,⟨⟨(R u91 Z954 91),Z4628,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1833 4),Z5727,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,Z7173,Z2645,Z2645⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3859,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1180 u95 95),(R (R Z4820 u14 14) u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2046,Z6022,Z2046,Z2046⟩,⟨(R u117 Z2787 117),(R (R Z7747 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4042 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R (R Z4896 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2241 u111 111),(R (R Z6566 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u15 Z719 15),Z4506,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1649 96),(R Z5544 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2419 15),(R (R Z6958 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3202⟩,⟨⟨(R u68 Z1004 68),Z4686,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R Z5770 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2690,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2690,Z2690⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),Z4698,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R Z5779 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2698,(R Z7340 u111 111),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1192,(R (R Z4825 u14 14) u78 78),Z1192,Z1192⟩,⟨Z2058,(R (R Z6100 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u53 Z2809 53),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R (R Z4047 u14 14) u78 78),Z440,Z440⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z4901 u14 14) u78 78),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2250,(R Z6584 u95 95),Z2250,Z2250⟩,(R u57 Z2950 57)⟩,⟨⟨(R u15 Z724 15),Z4520,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5562,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u46 Z2456 46),Z6980,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1070,Z1070⟩,⟨(R u46 Z1939 46),Z5812,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2718,(R Z7471 u111 111),Z2718,Z2718⟩⟩,⟨⟨Z281,(R (R Z3980 u14 14) u78 78),Z281,Z281⟩,⟨(R u96 Z1223 96),(R (R Z4853 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2081,(R Z6258 u95 95),Z2081,Z2081⟩,⟨(R u117 Z2847 117),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4182,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1429 91),Z5191,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2289 u106 106),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z849 65),(R Z4566 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5672,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1116,(R (R Z4776 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1978,Z5842,Z1978,Z1978⟩,⟨(R u117 Z2743 117),Z7541,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4008 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R (R Z4869 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,Z6362,Z2145,Z2145⟩,(R Z2909 u128 128)⟩,⟨⟨(R u68 Z589 68),Z4266,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,Z5296,Z1473,Z1473⟩,⟨(R u46 Z2351 46),(R Z6860 u111 111),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3072⟩,⟨⟨Z915,Z4595,Z915,Z915⟩,⟨Z1813,Z5707,Z1813,Z1813⟩,⟨Z2606,(R (R Z7136 u64 64) u128 128),Z2606,Z2606⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3827,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,(R (R Z4794 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2026,Z5871,Z2026,Z2026⟩,⟨(R u53 Z2760 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4026 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1319,(R (R Z4885 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2215,(R (R Z6492 u64 64) u128 128),Z2215,Z2215⟩,(R u121 Z2934 121)⟩,⟨⟨(R u15 Z708 15),Z4400,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1539 96),Z5406,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u15 Z2408 15),(R (R Z6916 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z973 4),Z4644,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5745,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,(R Z7199 u111 111),Z2663,Z2663⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),Z4715,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),(R Z5784 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2703,(R (R Z7367 u95 95) u111 111),Z2703,Z2703⟩⟩,⟨⟨Z228,Z3876,Z228,Z228⟩,⟨(R Z1207 u32 32),(R (R Z4841 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2065,Z6130,Z2065,Z2065⟩,⟨(R u53 Z2819 53),(R Z7805 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4134,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5082,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2258,(R (R Z6628 u64 64) u128 128),Z2258,Z2258⟩,(R u57 Z2954 57)⟩,⟨⟨(R u15 Z730 15),Z4532,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u1 Z1674 1),Z5582,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,(R (R Z6991 u64 64) u128 128),Z2463,Z2463⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z35,Z3727,Z35,Z35⟩,⟨Z1082,(R (R Z4762 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1957,Z5822,Z1957,Z1957⟩,⟨(R u53 Z2728 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z297,(R (R Z3986 u14 14) u78 78),Z297,Z297⟩,⟨Z1231,(R (R Z4857 u14 14) u78 78),Z1231,Z1231⟩,⟨(R u57 Z2089 57),(R Z6282 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u4 Z560 4),Z4206,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1435,Z5227,Z1435,Z1435⟩,⟨(R Z2294 u106 106),Z6738,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u57 Z3013 57)⟩,⟨⟨Z879,(R Z4574 u106 106),Z879,Z879⟩,⟨(R Z1763 u106 106),Z5682,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3783,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,(R (R Z4780 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1995,Z5852,Z1995,Z1995⟩,⟨(R u117 Z2748 117),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1291,(R (R Z4873 u14 14) u78 78),Z1291,Z1291⟩,⟨(R u46 Z2154 46),(R Z6390 u111 111),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z2916 57)⟩,⟨⟨Z599,Z4290,Z599,Z599⟩,⟨(R Z1497 u95 95),Z5334,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u46 Z2359 46),(R (R Z6873 u64 64) u128 128),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3076⟩,⟨⟨(R Z938 u27 27),Z4606,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1817,(R Z5715 u106 106),Z1817,Z1817⟩,⟨Z2610,(R Z7149 u111 111),Z2610,Z2610⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,(R (R Z4798 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R u117 Z2780 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4031 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1334,(R (R Z4889 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2230,(R (R Z6532 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z2938 121)⟩,⟨⟨(R u15 Z712 15),(R Z4474 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1567 15),Z5417,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2412,(R Z6929 u111 111),Z2412,Z2412⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z982 4),Z4668,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5759 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,(R (R Z7256 u64 64) u128 128),Z2668,Z2668⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),Z4727,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1919,Z5789,Z1919,Z1919⟩,⟨Z2707,(R (R Z7391 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R Z254 u14 14),Z3881,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1213 96),(R (R Z4845 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2071,Z6162,Z2071,Z2071⟩,⟨(R u117 Z2833 117),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z493,(R Z4151 u106 106),Z493,Z493⟩,⟨(R (R Z1415 u27 27) u32 32),Z5109,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2268,Z6666,Z2268,Z2268⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4542,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1698 65),Z5660,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R Z7007 u95 95),Z2472,Z2472⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1092,(R (R Z4766 u14 14) u78 78),Z1092,Z1092⟩,⟨Z1969,Z5828,Z1969,Z1969⟩,⟨(R u53 Z2735 53),(R Z7513 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z323,(R (R Z3994 u14 14) u78 78),Z323,Z323⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2121 121),Z6306,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2892⟩,⟨⟨(R u4 Z566 4),Z4222,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨Z2321,(R Z6776 u111 111),Z2321,Z2321⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z895,(R Z4581 u106 106),Z895,Z895⟩,⟨Z1782,Z5691,Z1782,Z1782⟩,⟨Z2581,(R (R Z7094 u64 64) u128 128),Z2581,Z2581⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3789,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1128,(R (R Z4785 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2002,Z5860,Z2002,Z2002⟩,⟨(R u117 Z2752 117),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4016 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R (R Z4877 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2194,Z6402,Z2194,Z2194⟩,(R u57 Z2922 57)⟩,⟨⟨Z645,Z4302,Z645,Z645⟩,⟨Z1505,(R Z5375 u106 106),Z1505,Z1505⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z6898 u111 111),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3098⟩,⟨⟨(R u91 Z948 91),Z4622,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1827 4),Z5723,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,(R (R Z7166 u64 64) u128 128),Z2634,Z2634⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3841,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1177 u95 95),(R (R Z4817 u14 14) u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2038,Z6002,Z2038,Z2038⟩,⟨(R u117 Z2784 117),(R Z7733 u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4038 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,(R (R Z4893 u14 14) u78 78),Z1338,Z1338⟩,⟨(R Z2238 u111 111),(R Z6558 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u15 Z716 15),Z4494,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1643 96),Z5540,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2416 15),(R (R Z6945 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3158⟩,⟨⟨(R u4 Z990 4),Z4678,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z5766 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2681,(R Z7275 u111 111),Z2681,Z2681⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R (R Z4752 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u46 Z1929 46),Z5795,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2714,(R (R Z7433 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R Z276 u78 78),Z3885,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1218,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1218,Z1218⟩,⟨Z2077,Z6226,Z2077,Z2077⟩,⟨(R u117 Z2843 117),(R Z7834 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4166,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1424 91),Z5176,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,(R (R Z6686 u64 64) u128 128),Z2276,Z2276⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z814 1),(R Z4558 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R Z5666 u106 106),Z1729,Z1729⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7020,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3746,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,(R (R Z4772 u14 14) u78 78),Z1101,Z1101⟩,⟨(R Z1974 u110 110),Z5837,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2739 117),(R (R Z7536 u95 95) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4002 u14 14) u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),Z6342,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2904⟩,⟨⟨(R u68 Z581 68),Z4243,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,(R Z5275 u106 106),Z1469,Z1469⟩,⟨(R Z2346 u110 110),Z6827,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u121 Z3039 121)⟩,⟨⟨Z908,(R Z4586 u106 106),Z908,Z908⟩,⟨Z1802,Z5699,Z1802,Z1802⟩,⟨Z2598,(R (R Z7127 u64 64) u128 128),Z2598,Z2598⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3805,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R (R Z4790 u14 14) u78 78),Z1134,Z1134⟩,⟨Z2010,Z5866,Z2010,Z2010⟩,⟨(R u53 Z2756 53),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4022 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,(R (R Z4881 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2210,(R Z6438 u111 111),Z2210,Z2210⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4374,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1527 96),Z5383,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2404,Z6902,Z2404,Z2404⟩,Z3102⟩,⟨⟨Z956,Z4630,Z956,Z956⟩,⟨(R u4 Z1834 4),Z5728,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2649,(R Z7179 u95 95),Z2649,Z2649⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3860,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1181 u95 95),(R (R Z4821 u14 14) u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2050,(R (R Z6028 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u117 Z2788 117),(R Z7760 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4043 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),(R (R Z4897 u14 14) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,(R (R Z6568 u64 64) u128 128),Z2242,Z2242⟩,Z2946⟩,⟨⟨(R u15 Z720 15),Z4510,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5547 u106 106),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u15 Z2420 15),Z6965,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u68 Z1006 68),Z4688,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),(R Z5772 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2693,(R (R Z7292 u64 64) u128 128),Z2693,Z2693⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),Z4706,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R Z5780 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2699,(R (R Z7342 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1195,(R (R Z4838 u14 14) u78 78),Z1195,Z1195⟩,⟨Z2059,Z6110,Z2059,Z2059⟩,⟨(R u53 Z2810 53),(R (R (R (R Z7795 u64 64) u95 95) u111 111) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4048 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z4902 u14 14) u78 78),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2252,(R (R Z6592 u95 95) u111 111),Z2252,Z2252⟩,(R u57 Z2951 57)⟩,⟨⟨(R u15 Z725 15),Z4522,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5564,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u46 Z2458 46),(R (R Z6981 u64 64) u128 128),(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z4759 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u46 Z1942 46),Z5813,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2721 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z3982 u14 14) u78 78),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1224,(R (R Z4854 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2082,(R Z6260 u95 95),Z2082,Z2082⟩,⟨(R u117 Z2848 117),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4186,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1431 96),Z5192,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2290 u106 106),(R (R (R Z6708 u64 64) u111 111) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 Z3002 57)⟩,⟨⟨Z859,(R Z4568 u106 106),Z859,Z859⟩,⟨(R Z1760 u106 106),Z5678,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,(R (R Z4777 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1982,Z5843,Z1982,Z1982⟩,⟨(R u117 Z2744 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R (R Z4870 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u46 Z2147 46),Z6370,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u68 Z590 68),(R Z4274 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,Z5305,Z1481,Z1481⟩,⟨(R u46 Z2353 46),(R (R Z6862 u64 64) u128 128),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R Z3073 u64 64)⟩,⟨⟨Z916,Z4598,Z916,Z916⟩,⟨Z1814,(R Z5709 u106 106),Z1814,Z1814⟩,⟨Z2607,(R (R Z7142 u95 95) u111 111),Z2607,Z2607⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,(R (R Z4795 u14 14) u78 78),Z1153,Z1153⟩,⟨(R Z2027 u111 111),Z5872,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2761 53),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4028 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,(R (R Z4886 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2217,Z6494,Z2217,Z2217⟩,(R u121 Z2935 121)⟩,⟨⟨(R u15 Z709 15),Z4406,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1541 96),Z5407,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2409,Z6917,Z2409,Z2409⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z976 4),Z4646,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z5748,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,(R (R Z7201 u64 64) u128 128),Z2665,Z2665⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z4718,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),(R Z5785 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2704,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2704,Z2704⟩⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨(R Z1208 u32 32),(R (R Z4842 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2067,(R Z6133 u95 95),Z2067,Z2067⟩,⟨(R u53 Z2820 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4142,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5087,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2259,(R Z6642 u111 111),Z2259,Z2259⟩,(R u57 Z2955 57)⟩,⟨⟨(R u15 Z731 15),Z4534,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1689 65),Z5585,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2465 46),Z6999,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3237⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R (R Z4763 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1962,Z5823,Z1962,Z1962⟩,⟨(R u53 Z2729 53),Z7504,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z3987 u14 14) u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1235,(R (R Z4858 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z6284 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u4 Z561 4),Z4210,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1436,Z5233,Z1436,Z1436⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,(R u121 Z3026 121)⟩,⟨⟨Z882,(R Z4576 u106 106),Z882,Z882⟩,⟨(R Z1764 u106 106),Z5685,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7086 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3784,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1125,(R (R Z4781 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1998,Z5855,Z1998,Z1998⟩,⟨(R u117 Z2749 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4013 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1296,(R (R Z4874 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2160,Z6394,Z2160,Z2160⟩,(R u57 Z2918 57)⟩,⟨⟨(R u15 Z615 15),Z4291,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1498,Z5339,Z1498,Z1498⟩,⟨(R u46 Z2360 46),(R (R Z6877 u64 64) u128 128),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3086⟩,⟨⟨Z940,Z4610,Z940,Z940⟩,⟨Z1818,Z5717,Z1818,Z1818⟩,⟨Z2611,(R (R Z7151 u64 64) u128 128),Z2611,Z2611⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1165,(R (R Z4814 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨(R u117 Z2781 117),(R (R Z7702 u95 95) u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4032 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1335,(R (R Z4890 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2235,Z6542,Z2235,Z2235⟩,(R u121 Z2939 121)⟩,⟨⟨(R u15 Z713 15),Z4478,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1568,(R Z5522 u106 106),Z1568,Z1568⟩,⟨Z2413,(R (R Z6931 u64 64) u128 128),Z2413,Z2413⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z984 4),Z4670,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),(R Z5761 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,(R (R Z7262 u95 95) u111 111),Z2671,Z2671⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),Z4730,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z5790,Z1924,Z1924⟩,⟨Z2709,(R Z7395 u111 111),Z2709,Z2709⟩⟩,⟨⟨Z264,Z3882,Z264,Z264⟩,⟨Z1215,(R (R Z4846 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2072,(R (R Z6165 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u117 Z2834 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4154,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1418 u27 27),Z5114,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2273,(R (R Z6670 u64 64) u128 128),Z2273,Z2273⟩,(R u121 Z2976 121)⟩,⟨⟨(R u96 Z803 96),Z4550,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1700 65),Z5661,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2498,Z2498⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,(R (R Z4767 u14 14) u78 78),Z1093,Z1093⟩,⟨(R Z1971 u110 110),Z5830,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2736 53),Z7514,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z3995 u14 14) u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1268 121),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6310,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2895⟩,⟨⟨(R u68 Z574 68),Z4234,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1452,(R Z5268 u106 106),Z1452,Z1452⟩,⟨(R (R Z2342 u110 110) u111 111),Z6798,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R u121 Z3036 121)⟩,⟨⟨Z897,(R Z4582 u106 106),Z897,Z897⟩,⟨Z1787,Z5696,Z1787,Z1787⟩,⟨Z2582,Z7108,Z2582,Z2582⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3794,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,(R (R Z4787 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2003,Z5861,Z2003,Z2003⟩,⟨Z2753,(R (R Z7632 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4018 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,(R (R Z4878 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2196,Z6406,Z2196,Z2196⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4303,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1507,(R Z5376 u106 106),Z1507,Z1507⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6899,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,(R Z3099 u128 128)⟩,⟨⟨Z950,Z4624,Z950,Z950⟩,⟨(R u4 Z1828 4),Z5724,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2635,Z2635⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3854,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,(R (R Z4818 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2040,Z6006,Z2040,Z2040⟩,⟨(R u117 Z2785 117),(R Z7739 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4040 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,(R (R Z4894 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2239,Z6562,Z2239,Z2239⟩,(R u121 Z2943 121)⟩,⟨⟨(R u15 Z717 15),Z4498,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1644 96),(R Z5542 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2417 15),(R Z6956 u111 111),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u68 Z999 68),Z4682,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z5768 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2683,(R (R Z7282 u64 64) u128 128),Z2683,Z2683⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R (R Z4754 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,Z5797,Z1931,Z1931⟩,⟨Z2715,(R (R Z7452 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z277,Z3886,Z277,Z277⟩,⟨(R u96 Z1219 96),(R (R Z4850 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2078,(R (R Z6232 u64 64) u128 128),Z2078,Z2078⟩,⟨(R u117 Z2844 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4170,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5181,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2278,(R (R Z6688 u64 64) u128 128),Z2278,Z2278⟩,(R Z2998 u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z4560 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z5667 u106 106),Z1734,Z1734⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R Z7021 u64 64) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R (R Z4773 u14 14) u78 78),Z1105,Z1105⟩,⟨(R Z1975 u110 110),Z5838,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2740 117),(R Z7537 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4003 u14 14) u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u46 Z2137 46),(R (R Z6346 u64 64) u128 128),(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u68 Z583 68),Z4246,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,Z5277,Z1470,Z1470⟩,⟨(R Z2347 u111 111),(R (R Z6828 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z911,(R Z4588 u106 106),Z911,Z911⟩,⟨Z1803,Z5700,Z1803,Z1803⟩,⟨Z2600,(R Z7128 u95 95),Z2600,Z2600⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R (R Z4791 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2016,Z5867,Z2016,Z2016⟩,⟨(R u53 Z2757 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4023 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1314,(R (R Z4882 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2212,(R (R Z6448 u64 64) u128 128),Z2212,Z2212⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z651 u79 79),(R Z4382 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1528 96),Z5397,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u15 Z2405 15),(R Z6908 u95 95),(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u91 Z958 91),Z4634,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1836 4),Z5730,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,(R Z7185 u111 111),Z2659,Z2659⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3861,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,(R (R Z4822 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2052,Z6077,Z2052,Z2052⟩,⟨(R u117 Z2789 117),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4044 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1377 91),(R (R Z4898 u14 14) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2243,(R Z6577 u95 95),Z2243,Z2243⟩,(R u57 Z2947 57)⟩,⟨⟨(R u15 Z721 15),Z4512,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5549 u106 106),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u15 Z2421 15),Z6969,(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z1008 68),Z4690,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5773 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2694,(R Z7298 u95 95),Z2694,Z2694⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z4713,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R Z5781 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2700,(R Z7350 u111 111),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1198,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1198,Z1198⟩,⟨Z2061,Z6114,Z2061,Z2061⟩,⟨(R u53 Z2817 53),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4122,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z4903 u14 14) u78 78),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2254,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2254,Z2254⟩,(R u57 Z2952 57)⟩,⟨⟨(R u15 Z728 15),Z4526,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u1 Z1663 1),Z5570,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z6989 u111 111),Z2459,Z2459⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z4760 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1951,Z5817,Z1951,Z1951⟩,⟨(R u53 Z2725 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z291,(R (R Z3984 u14 14) u78 78),Z291,Z291⟩,⟨(R u96 Z1226 96),(R (R Z4855 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,Z2859⟩,⟨⟨(R u4 Z555 4),Z4190,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1432 96),Z5224,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2291 u106 106),(R (R Z6710 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u57 Z3010 57)⟩,⟨⟨Z864,(R Z4570 u106 106),Z864,Z864⟩,⟨Z1761,Z5680,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7044 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,(R (R Z4778 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1984,Z5845,Z1984,Z1984⟩,⟨(R u117 Z2745 117),Z7550,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1289,(R (R Z4871 u14 14) u78 78),Z1289,Z1289⟩,⟨(R u46 Z2149 46),Z6371,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z4275 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1495 u95 95),Z5308,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u46 Z2354 46),Z6867,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R Z3074 u64 64)⟩,⟨⟨Z917,Z4600,Z917,Z917⟩,⟨Z1815,(R Z5710 u106 106),Z1815,Z1815⟩,⟨Z2608,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2608,Z2608⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1155,(R (R Z4796 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z2028 u111 111),Z5954,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2762 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z384,(R (R Z4029 u14 14) u78 78),Z384,Z384⟩,⟨Z1329,(R (R Z4887 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2219,(R Z6500 u95 95),Z2219,Z2219⟩,(R u121 Z2936 121)⟩,⟨⟨(R u15 Z710 15),Z4414,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1544,Z5411,Z1544,Z1544⟩,⟨(R u15 Z2410 15),Z6920,(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z978 4),Z4648,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z5753 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,(R (R Z7237 u64 64) u128 128),Z2666,Z2666⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z4722,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R Z5786 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2705,Z7375,Z2705,Z2705⟩⟩,⟨⟨(R Z249 u14 14),Z3879,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1210 96),(R (R Z4843 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2068,Z6146,Z2068,Z2068⟩,⟨(R u53 Z2821 53),(R Z7809 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4146,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1394,(R Z5105 u106 106),Z1394,Z1394⟩,⟨Z2264,(R (R Z6650 u64 64) u128 128),Z2264,Z2264⟩,(R u57 Z2956 57)⟩,⟨⟨Z758,Z4538,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2467 46),(R (R Z7000 u64 64) u128 128),(R u46 Z2467 46),(R u46 Z2467 46)⟩,(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3730,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R (R Z4764 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1963,Z5826,Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z7510,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z304,(R (R Z3988 u14 14) u78 78),Z304,Z304⟩,⟨(R u57 Z1242 57),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z6286,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u4 Z563 4),(R Z4214 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1438 96),(R Z5258 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u46 Z2297 46),(R (R Z6747 u64 64) u128 128),(R u46 Z2297 46),(R u46 Z2297 46)⟩,(R u121 Z3027 121)⟩,⟨⟨Z885,(R Z4578 u106 106),Z885,Z885⟩,⟨Z1765,Z5687,Z1765,Z1765⟩,⟨Z2560,Z7087,Z2560,Z2560⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3786,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,(R (R Z4782 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2000,Z5856,Z2000,Z2000⟩,⟨(R u117 Z2750 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4014 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,(R (R Z4875 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2189,(R (R Z6398 u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z2920 57)⟩,⟨⟨Z619,Z4292,Z619,Z619⟩,⟨(R Z1499 u95 95),(R Z5353 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u46 Z2362 46),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3092⟩,⟨⟨(R Z941 u27 27),Z4618,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1822 4),Z5718,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z7156,Z2613,Z2613⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3837,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1174,(R (R Z4815 u14 14) u78 78),Z1174,Z1174⟩,⟨Z2033,Z5978,Z2033,Z2033⟩,⟨(R u117 Z2782 117),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4034 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,(R (R Z4891 u14 14) u78 78),Z1336,Z1336⟩,⟨(R Z2236 u111 111),Z6546,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u15 Z714 15),Z4482,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1569 15),Z5530,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2414 15),(R Z6937 u95 95),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z987 4),Z4674,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z5762 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,(R (R (R Z7264 u64 64) u95 95) u128 128),Z2677,Z2677⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),Z4732,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u46 Z1926 46),Z5792,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2710,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R u96 Z1216 96),(R (R Z4847 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2073,(R (R Z6166 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u117 Z2835 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4158,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5150 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2274,(R (R Z6672 u64 64) u128 128),Z2274,Z2274⟩,(R u121 Z2977 121)⟩,⟨⟨(R u96 Z804 96),Z4552,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1712,(R Z5664 u106 106),Z1712,Z1712⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R Z7015 u64 64) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R (R Z4768 u14 14) u78 78),Z1098,Z1098⟩,⟨(R Z1972 u110 110),Z5833,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2737 117),(R Z7522 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z3996 u14 14) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1270 121),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6326,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2897⟩,⟨⟨(R u68 Z577 68),Z4238,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1453,(R Z5269 u106 106),Z1453,Z1453⟩,⟨(R (R Z2344 u110 110) u111 111),Z6800,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,(R u121 Z3037 121)⟩,⟨⟨Z901,(R Z4583 u106 106),Z901,Z901⟩,⟨Z1788,Z5697,Z1788,Z1788⟩,⟨Z2584,(R (R Z7117 u64 64) u128 128),Z2584,Z2584⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1130,(R (R Z4788 u14 14) u78 78),Z1130,Z1130⟩,⟨Z2007,Z5862,Z2007,Z2007⟩,⟨(R u53 Z2754 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4020 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1307,(R (R Z4879 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4306,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1509,(R Z5379 u106 106),Z1509,Z1509⟩,⟨Z2402,(R (R Z6900 u64 64) u128 128),Z2402,Z2402⟩,(R Z3100 u128 128)⟩,⟨⟨(R u91 Z952 91),Z4626,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1831 4),Z5725,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,(R (R Z7172 u64 64) u128 128),Z2639,Z2639⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3858,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1179 u95 95),(R (R Z4819 u14 14) u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2044,(R Z6018 u111 111),Z2044,Z2044⟩,⟨(R u117 Z2786 117),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4041 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,(R (R Z4895 u14 14) u78 78),Z1340,Z1340⟩,⟨(R Z2240 u111 111),(R (R Z6565 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u15 Z718 15),Z4502,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1646 96),(R Z5543 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2418,Z6957,Z2418,Z2418⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z1002 68),Z4683,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z5769 u106 106),Z1871,Z1871⟩,⟨Z2684,(R (R Z7286 u64 64) u128 128),Z2684,Z2684⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R (R Z4756 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u46 Z1935 46),Z5800,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2716,(R (R Z7458 u95 95) u111 111),Z2716,Z2716⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z3977 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1221,(R (R Z4851 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2079,Z6238,Z2079,Z2079⟩,⟨(R u117 Z2845 117),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z546,Z4174,Z546,Z546⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5182,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2285,(R Z6702 u111 111),Z2285,Z2285⟩,Z2999⟩,⟨⟨(R u65 Z843 65),(R Z4563 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,(R Z5668 u106 106),Z1735,Z1735⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7026 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1108,Z1108⟩,⟨(R Z1976 u110 110),Z5839,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2741 117),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,(R (R Z4004 u14 14) u78 78),Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2138,(R (R Z6348 u64 64) u128 128),Z2138,Z2138⟩,(R Z2907 u128 128)⟩,⟨⟨(R u68 Z586 68),Z4250,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,Z5287,Z1471,Z1471⟩,⟨(R u46 Z2349 46),(R (R Z6847 u64 64) u128 128),(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z913,Z4590,Z913,Z913⟩,⟨Z1805,Z5702,Z1805,Z1805⟩,⟨Z2601,(R Z7134 u111 111),Z2601,Z2601⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,(R (R Z4792 u14 14) u78 78),Z1137,Z1137⟩,⟨(R Z2024 u111 111),Z5868,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2758 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4024 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R (R Z4883 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2213,Z6450,Z2213,Z2213⟩,(R u121 Z2932 121)⟩,⟨⟨(R u15 Z706 15),Z4390,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1530 96),Z5401,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2406,Z6910,Z2406,Z2406⟩,(R Z3104 u128 128)⟩,⟨⟨(R u91 Z961 91),Z4638,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1837 4),Z5731,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,(R (R Z7187 u64 64) u128 128),Z2660,Z2660⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3862,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,(R (R Z4823 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2055,Z6078,Z2055,Z2055⟩,⟨(R u53 Z2807 53),(R (R Z7779 u95 95) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4045 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1381 91),(R (R Z4899 u14 14) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2245,(R Z6578 u95 95),Z2245,Z2245⟩,(R u57 Z2948 57)⟩,⟨⟨(R u15 Z722 15),(R Z4514 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5552,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2454,(R (R Z6970 u64 64) u128 128),Z2454,Z2454⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u68 Z1010 68),Z4692,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1893,(R Z5776 u106 106),Z1893,Z1893⟩,⟨Z2695,(R Z7304 u111 111),Z2695,Z2695⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30166 ok30166)
