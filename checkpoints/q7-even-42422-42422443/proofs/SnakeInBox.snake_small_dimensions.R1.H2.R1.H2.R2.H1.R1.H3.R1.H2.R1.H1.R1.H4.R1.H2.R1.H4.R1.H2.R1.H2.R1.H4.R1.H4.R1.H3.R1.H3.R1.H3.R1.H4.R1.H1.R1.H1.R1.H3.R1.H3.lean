import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s32566 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309881) (lf 87971265495072) (lf 155653)) (node (lf 100617059377319) (lf 1008905279020367900) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 927843785336537146) (lf 14027399367) (lf 14027399367)) (node (lf 123709890961617) (lf 1022431477239513148) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1646761) (lf 3309929) (lf 8560181050895361425440) (lf 1646761)) (node (lf 34637904994343) (lf 8053981212) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 8412697195586731589710) (lf 114912858267791) (lf 114912858267791)) (node (lf 909387) (lf 999883789067599884) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 981879285692973100) (lf 8191291225207982391364) (lf 14027071633)) (node (lf 828761849185206420) (lf 1144008871808729132) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215151174) (lf 1022431474018287628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 8191147080333092323342) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 1144027564110495822) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 927840486801653812) (lf 4228341815) (lf 4228341815)) (node (lf 1810637) (lf 124809469182046) (lf 1810637) (lf 1810637)) (node (lf 3195149) (lf 972858889278570516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3211591) (lf 846777895350665272) (lf 1204359)) (node (lf 7046766629) (lf 1144014369366392860) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1008908579166224442) (lf 13758980235) (lf 13758980235)) (node (lf 1859779) (lf 1022439174357893188) (lf 1859779) (lf 1859779))) (node (node (lf 42333143932939) (lf 3449251) (lf 7674692301558441803812) (lf 42333143932939)) (node (lf 1071952929991475342) (lf 8043600165833586163756) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412361) (lf 1026938370301657174) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 8191093036038052151308) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 95666572296238) (lf 8560289170271767347292) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 8043618181331607306286) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1022435872199081998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 8560289127390813863950) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612431) (lf 123154362990688) (lf 6375612431) (lf 6375612431)) (node (lf 12617908384) (lf 1035926877858742324) (lf 12617908384) (lf 12617908384)) (node (lf 8523604059) (lf 1022408385884373028) (lf 8523604059) (lf 8523604059)) (node (lf 3227927) (lf 972862191974416406) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3342673) (lf 122056126218302) (lf 1220741)) (node (lf 3959791659) (lf 1144026463994478620) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 8043744298613848326220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 1044959922884509788) (lf 1892455) (lf 1892455))) (node (node (lf 3154255887) (lf 95666437472284) (lf 1044931877553029168) (lf 3154255887)) (node (lf 3691421747) (lf 8043699245025388494892) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 8486529217773582450784) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584211023) (lf 8191345237617185357836) (lf 7584211023) (lf 7584211023))) (node (node (lf 7896026202252887867526) (lf 963870384875814966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9371927869829187059758) (lf 12416639129) (lf 12416639129)) (node (lf 15101272217) (lf 1022431474555158548) (lf 15101272217) (lf 15101272217)) (node (lf 1933532) (lf 84672327958548) (lf 1933532) (lf 1933532))) (node (node (lf 1335331) (lf 139646433361927) (lf 1335331) (lf 1335331)) (node (lf 13758963909) (lf 918834387058524214) (lf 13758963909) (lf 13758963909)) (node (lf 1008928926708973774) (lf 1022424878693253158) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309861) (lf 8117315072439892623382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3539291) (lf 8117360113933724549152) (lf 598057)) (node (lf 97318390292645) (lf 1026940568519524380) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 1026932872743518284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 57731273498665) (lf 5903633720499123699724) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957263) (lf 125353386082332) (lf 8560181064089500958776) (lf 5435957263)) (node (lf 33538930286613) (lf 8486484153190006341676) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832787605) (lf 1144040757646000230) (lf 14832787605) (lf 14832787605)) (node (lf 7584161841) (lf 84671925305358) (lf 7584161841) (lf 7584161841))) (node (node (lf 12416393367) (lf 981896877879017548) (lf 12416393367) (lf 12416393367)) (node (lf 102816283967642) (lf 8043618184630142189620) (lf 102816283967642) (lf 102816283967642)) (node (lf 990912328639266970) (lf 1022438071759241238) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8523817057) (lf 6789149498030877360148) (lf 8523817057) (lf 8523817057))) (node (node (lf 99517413499043) (lf 94565516541980) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 1035927977907241014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332555800657) (lf 846777891659677752) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211569) (lf 8191201127926667378710) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 999887088542007328) (lf 155655)) (node (lf 6715398561535624495238) (lf 98964099989532) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270277) (lf 8412679170193105797178) (lf 14564270277) (lf 14564270277)) (node (lf 1013431976714764496) (lf 999902478013808700) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9597722763) (lf 3441003) (lf 8560226086891635212320) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 8043564137036567134252) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439694991) (lf 1008919574282502222) (lf 122609439694991) (lf 122609439694991)) (node (lf 109412288176133264657432618) (lf 6936696424625011425292) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1543675923) (lf 1144008872278605868) (lf 8560226107782356140102) (lf 1543675923)) (node (lf 34638441930791) (lf 810743597954924590) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 1044959917515800588) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 891790796243058702) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521677) (lf 117656670568534) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341883) (lf 8265123228703135580212) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 1022413883174158368) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 8117504222524730900500) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3375437) (lf 999900282681540664) (lf 1335435)) (node (lf 11342766245) (lf 1035930175722176540) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 1035930176393625658) (lf 14698504387) (lf 14698504387)) (node (lf 57731139018789) (lf 1022438074980466758) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 8560226089090658467876) (lf 81000833945388945089052676)) (node (lf 11215841098488869093392) (lf 819749698234925100) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901283135817486237712) (lf 1144031961552912470) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315693645) (lf 8560081960708442816524) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268876947) (lf 927840488210939956) (lf 10268876947) (lf 10268876947)) (node (lf 9076626847213796245654) (lf 837765196256067630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1022399588717477908) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 6789077440436839301140) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858199) (lf 125353251962980) (lf 6375858199) (lf 6375858199)) (node (lf 13356277955) (lf 1144013269855240244) (lf 13356277955) (lf 13356277955)) (node (lf 8523604047) (lf 1022420480512458788) (lf 8523604047) (lf 8523604047)) (node (lf 3522845) (lf 6493974572352735019030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 122887) (lf 3490135) (lf 990906277566316624) (lf 122887)) (node (lf 11611234443) (lf 1026933971449659420) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 963882478497087564) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563297027211302) (lf 7674485122781442850828) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 96216999387275) (lf 98965106622492) (lf 8560289146082511536176) (lf 96216999387275)) (node (lf 12550840499) (lf 918828889500385324) (lf 12550840499) (lf 12550840499)) (node (lf 1761491) (lf 1035951067114553440) (lf 1761491) (lf 1761491)) (node (lf 7449927727) (lf 5903624714399380570126) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 100064484524086) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399027) (lf 9371954891426951331886) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765696389844770185298) (lf 1044959918052671508) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 15839494332) (lf 999883789604470804) (lf 15839494332) (lf 15839494332))) (node (node (lf 12013838499) (lf 139647037456504) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 963870383332311094) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915530088654) (lf 1022438072832983078) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227943) (lf 8191147084731138834454) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3424613) (lf 8117396142730743578656) (lf 1253511)) (node (lf 97318390243469) (lf 1144034160575987740) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784583) (lf 1035940072535146572) (lf 52232238784583) (lf 52232238784583)) (node (lf 66527500738601) (lf 8117243009348296425484) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604689) (lf 7516422151) (lf 8560289150480558047288) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 8412724198492798189612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564237461) (lf 1022399588180606988) (lf 14564237461) (lf 14564237461)) (node (lf 958547) (lf 990876589947060238) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 112159112495180) (lf 14563877013) (lf 14563877013)) (node (lf 33539064438813) (lf 9371783757939645825076) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555816989) (lf 124805576867876) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260675) (lf 8560081965106489327636) (lf 3260675) (lf 3260675))) (node (node (lf 8412490009117514285188) (lf 819750793317302300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1144014369366933558) (lf 1646665) (lf 1646665)) (node (lf 53332555735073) (lf 1022425979412856888) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375413) (lf 990874387568115734) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 1044925283839049764) (lf 548883)) (node (lf 8486322024707295297670) (lf 927841584031383580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143177) (lf 8265123232001670463546) (lf 15638143177) (lf 15638143177)) (node (lf 1013431976446263456) (lf 124807723647038) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10403045515) (lf 3285391) (lf 8191345248612301635616) (lf 10403045515)) (node (lf 97318524477583) (lf 783720901215895596) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 113257751642190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941675) (lf 8117288045344570212364) (lf 1941675) (lf 1941675))) (node (node (lf 14161191059) (lf 963865986829303854) (lf 8117540284307098763344) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 7527091332868290822190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1022405085873045518) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 1044913185855356942) (lf 8121147495) (lf 8121147495))) (node (node (lf 51131384569877) (lf 1035947770123173978) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341871) (lf 9371927873127721943092) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701903) (lf 124805307678752) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178773) (lf 8191345242015231868948) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3408207) (lf 972880883940524092) (lf 1597603)) (node (lf 11879653541) (lf 927853678659469340) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 1144016568390123578) (lf 44535388921925) (lf 44535388921925)) (node (lf 107598678076771388835266596) (lf 1022435876628267088) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112709673787531) (lf 3539327) (lf 8117396146029278461990) (lf 112709673787531)) (node (lf 11216124826914660876304) (lf 8043618180232095678508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858316945) (lf 9371954915616207143002) (lf 114912858316945) (lf 114912858316945)) (node (lf 15906676941) (lf 8191201122429109239820) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 1008905281503756340) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 8043699246124900122670) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584074776) (lf 1022408384810631188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121032761) (lf 7969669061156398088212) (lf 8121032761) (lf 8121032761))) (node (node (lf 1288081174635397134) (lf 1144039658604183652) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 14161600707) (lf 8264979114614571089974) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 1022431475628900388) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178785) (lf 8117288050842128351254) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3277145) (lf 1044953871141371992) (lf 1171591)) (node (lf 12550758563) (lf 1144027563506122780) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 8486484170782192386124) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608413863) (lf 6789068428839538032652) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927820697673220230) (lf 113258757996572) (lf 8560136028093227171896) (lf 927820697673220230)) (node (lf 12282388643) (lf 927836088755142700) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 1144037459111051360) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 6493929531958414721038) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 963872583899070522) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751533025091626) (lf 1144009971320356910) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 122610379350227) (lf 1022408384944848918) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523604031) (lf 6936696429023057936404) (lf 8523604031) (lf 8523604031))) (node (node (lf 1351717) (lf 837764092583575580) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 8412724203990356328502) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510338141) (lf 124806381420592) (lf 6510338141) (lf 6510338141)) (node (lf 3391789) (lf 7674674279463350894614) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253509) (lf 3408231) (lf 972865486348337184) (lf 1253509)) (node (lf 103915460010125) (lf 123153356161052) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 8043744299713359953998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1049465172316979368) (lf 747682209934393356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956877) (lf 9060679708) (lf 999907975236206654) (lf 9731956877)) (node (lf 103915996995733) (lf 8486529189186280128556) (lf 103915996995733) (lf 103915996995733)) (node (lf 118761350267028) (lf 1022407284762116108) (lf 118761350267028) (lf 118761350267028)) (node (lf 811091) (lf 7305631307199385174030) (lf 811091) (lf 811091))) (node (node (lf 120409073868947) (lf 963883579015348302) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548475) (lf 8265060178308352278580) (lf 1548475) (lf 1548475)) (node (lf 123709890977997) (lf 103364428587068) (lf 123709890977997) (lf 123709890977997)) (node (lf 3383707) (lf 7969822183543728963604) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 1008901980485435420) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 8265060181606887161914) (lf 7047028807) (lf 7047028807)) (node (lf 6510288929) (lf 1022439173552586808) (lf 6510288929) (lf 6510288929)) (node (lf 3408183) (lf 8191291199919214952470) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 96767358517296) (lf 1204357)) (node (lf 3825541159) (lf 1026920777309929500) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 981886981401952314) (lf 6107553867) (lf 6107553867)) (node (lf 811075) (lf 1022425980218163268) (lf 811075) (lf 811075))) (node (node (lf 13624369291) (lf 3473779) (lf 6936804524210208047140) (lf 13624369291)) (node (lf 1071953480082866342) (lf 810742498980167724) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8781650092016033906830) (lf 9371927891819419615318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859787) (lf 6936714439023520940044) (lf 1859787) (lf 1859787))) (node (node (lf 12013756563) (lf 1035923580867362862) (lf 8560280156475442823248) (lf 12013756563)) (node (lf 101717107859607) (lf 819750797746552878) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 846754801915494414) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 8560181040999756775438) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214780943) (lf 1035951068658057312) (lf 2214780943) (lf 2214780943)) (node (lf 12416589985) (lf 8486529193584326639668) (lf 12416589985) (lf 12416589985)) (node (lf 69825364451415) (lf 1022435873407041568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293461) (lf 828747003898298390) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3211601) (lf 108861986488382) (lf 172037)) (node (lf 15637815465) (lf 1026932871938015260) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 8412643151291691417676) (lf 51132727140365) (lf 51132727140365)) (node (lf 1062977070778040516) (lf 1022438076188426328) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7527046280383705464964) (lf 126452897726469) (lf 8560136018197622521894) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 837764096207568940) (lf 11879686313) (lf 11879686313)) (node (lf 8265082710607389065360) (lf 1035947768579670106) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 15906480301) (lf 8117504218126684389388) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546404981246148614) (lf 98964972961844) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511308765289616048152) (lf 927837188266770478) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384921) (lf 1022420479438716948) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 747682210471264276) (lf 1040507) (lf 1040507))) (node (node (lf 10625756950164750401552) (lf 8926462064) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926681079912863791333380) (lf 7896125297933001785398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612375) (lf 1044959919126413348) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178789) (lf 6936714444521079078934) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3391835) (lf 738678303980027936) (lf 335889)) (node (lf 33538124849165) (lf 117655261069340) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 1008918474234003532) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 8117234002149041668108) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 123154228576284) (lf 1044936275599540280) (lf 1187857)) (node (lf 6863008549520194945170) (lf 963864886311043116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 1144039658134306916) (lf 14698569875) (lf 14698569875)) (node (lf 17114718383) (lf 8191029986742780477454) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 102263507845178) (lf 5972959257) (lf 5972959257)) (node (lf 103366643826858) (lf 819754095744565300) (lf 103366643826858) (lf 103366643826858)) (node (lf 122610245001371) (lf 1022424877619511318) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114775774) (lf 8191075026037589147668) (lf 17114775774) (lf 17114775774))) (node (node (lf 88255274378863047984037892) (lf 981879282806915100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 1026920778115612726) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332690018337) (lf 1022435874480783408) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408175) (lf 7305757412386998288406) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3539303) (lf 7674728328156437577760) (lf 1384593)) (node (lf 8707709976289488486540) (lf 125352379449372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 963883577471844430) (lf 114912858300615) (lf 114912858300615)) (node (lf 893027) (lf 84671791087628) (lf 893027) (lf 893027))) (node (node (lf 10805715085) (lf 810742499852582956) (lf 999917870841004094) (lf 10805715085)) (node (lf 101716973625493) (lf 1035922479812231212) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 846753702403866636) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 8560009904213916385294) (lf 2023651) (lf 2023651))) (node (node (lf 119859250946194) (lf 1035941173053407310) (lf 119859250946194) (lf 119859250946194)) (node (lf 1548469) (lf 918833288083767348) (lf 1548469) (lf 1548469)) (node (lf 14832853197) (lf 124807858569286) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 846758097967349780) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 95665565057052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 918836586618650682) (lf 5973352521) (lf 5973352521)) (node (lf 123710025212065) (lf 1022424880169648188) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178809) (lf 747685509408800800) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 936836693758705696) (lf 286725)) (node (lf 127005875314855) (lf 1026919677798285340) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270279) (lf 927843785873408058) (lf 14564270279) (lf 14564270279)) (node (lf 123709890961569) (lf 972880880249536572) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7379454317793767374980) (lf 3342697) (lf 7969930276531855818784) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 139646433361948) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606508239) (lf 9371927887421373104206) (lf 131406606508239) (lf 131406606508239)) (node (lf 909355) (lf 1044919785341386764) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 1026915281966759980) (lf 8191345268403510935620) (lf 14027202705)) (node (lf 846776247694688404) (lf 1144008871808794668) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151126) (lf 1022435872064864268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 6936804512115580141582) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477269) (lf 981902375571374166) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216705591) (lf 927840487338524724) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 127558583795816) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 990873288056487956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3260743) (lf 101165405028408) (lf 1335431)) (node (lf 3825606697) (lf 963872580610506780) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 9371954898024021098554) (lf 13893198019) (lf 13893198019)) (node (lf 1859747) (lf 1044959921273897028) (lf 1859747) (lf 1859747))) (node (node (lf 24740957921293) (lf 3187075) (lf 7969840206738331500580) (lf 24740957921293)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1026938370838528086) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194661) (lf 747674508118507532) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182728842672787832836) (lf 1144009971790233646) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 828762948696850582) (lf 8264979110216524578862) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076770979996205891734) (lf 1022438071222370318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375858209) (lf 1144037459580928096) (lf 6375858209) (lf 6375858209)) (node (lf 12349472928) (lf 1035926878395613236) (lf 12349472928) (lf 12349472928)) (node (lf 69825364418639) (lf 1022413883442593828) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 990876590483931158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3408215) (lf 127553684439102) (lf 1351813)) (node (lf 3959808043) (lf 963883575726948380) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 57731273252903) (lf 1044959923018727518) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5301723147) (lf 95666571690012) (lf 8117504237917893689392) (lf 5301723147)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1026943867859796064) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 8560280119092047478796) (lf 7584210991) (lf 7584210991))) (node (node (lf 963870386017198214) (lf 1008906381149601846) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416622761) (lf 8486511175887282241582) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 1022435872601735188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1933500) (lf 936833394821169172) (lf 1933500) (lf 1933500))) (node (node (lf 2617548835) (lf 139647037456496) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 918834387595395126) (lf 15369609413) (lf 15369609413)) (node (lf 1144037465621479638) (lf 1022425978204897318) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326245) (lf 8191102048734865047574) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 8191147090228696973344) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 1035947767908483100) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1026932873280389196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642343) (lf 6936651388628737638412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 126450682527751) (lf 8191291218610912624696) (lf 2214731789)) (node (lf 31339638464533) (lf 981879284283686956) (lf 31339638464533) (lf 31339638464533)) (node (lf 14161584277) (lf 139646433427568) (lf 14161584277) (lf 14161584277)) (node (lf 62129454063665) (lf 891797398144729102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877015) (lf 1026932874152804428) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 8264979113515059462196) (lf 1548349) (lf 1548349)) (node (lf 999919527894007962) (lf 1022439171270885398) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8523751521) (lf 747678906165018644) (lf 8523751521) (lf 8523751521))) (node (node (lf 99517413531813) (lf 94566053412892) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 9371981917422762115126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510321753) (lf 1022420481854636088) (lf 6510321753) (lf 6510321753)) (node (lf 3244337) (lf 8560136009401529499670) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 1044923084815794208) (lf 155659)) (node (lf 8486285992611741450374) (lf 1144013269854748700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 8486466146488078221370) (lf 15638012101) (lf 15638012101)) (node (lf 8302034753247350751392) (lf 1022439173821022268) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10403029131) (lf 3457387) (lf 8117540257918819696672) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 8264925065921484406828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439662223) (lf 9371954909019137376334) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958125) (lf 720652910354235404) (lf 1958125) (lf 1958125))) (node (node (lf 10134659219) (lf 810743599364210734) (lf 8191327255104513048646) (lf 10134659219)) (node (lf 34638441930775) (lf 810743598491795502) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 1022398488803180558) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 936826793187852302) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384602653) (lf 117656804786262) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228309039) (lf 8412697181293080428596) (lf 4228309039) (lf 4228309039)) (node (lf 6510338139) (lf 1022418281220735008) (lf 6510338139) (lf 6510338139)) (node (lf 3211535) (lf 8191291198819703324692) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3391821) (lf 1044936278955327544) (lf 1597579)) (node (lf 11879653543) (lf 102262098051100) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 1035930176930496570) (lf 14698504331) (lf 14698504331)) (node (lf 64328208785445) (lf 1022439174492110918) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 6936804525309719674918) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 9371765739143089799212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461298454544) (lf 8412724223781565628506) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693613) (lf 8117396131735627300876) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147925139) (lf 927840488345157684) (lf 12147925139) (lf 12147925139)) (node (lf 1107986675685179542) (lf 9371783754641110941742) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526963769431) (lf 124804905730068) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 6936651393026784149524) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375858191) (lf 125352379449349) (lf 6375858191) (lf 6375858191)) (node (lf 13624713411) (lf 1144013269855305780) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 124805576114212) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408159) (lf 6789122477532624715798) (lf 3408159) (lf 3408159)))) (node (node (node (lf 188423) (lf 3178841) (lf 1044949473094860880) (lf 188423)) (node (lf 11745452195) (lf 1035941170838618140) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 9371909871923351961676) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777095) (lf 693635715870916620) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113811198713999) (lf 102263507337244) (lf 846777889176649784) (lf 113811198713999)) (node (lf 12148170915) (lf 918828890037256236) (lf 12148170915) (lf 12148170915)) (node (lf 1794259) (lf 1035951067651424352) (lf 1794259) (lf 1794259)) (node (lf 8523735119) (lf 6789068429939049660430) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 100064618741814) (lf 2214797335) (lf 2214797335)) (node (lf 34638576115755) (lf 1026916380069101614) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844770185290) (lf 124804905746454) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2089087) (lf 1044919785878257684) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 783720896249823260) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 981884781841825846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 1044959919260631078) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8560081966206000955414) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3457381) (lf 8117414157129253093408) (lf 1384583)) (node (lf 130304007577765) (lf 1026943867054456860) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 112158240014412) (lf 44535523106831) (lf 44535523106831)) (node (lf 108807751456828358694338600) (lf 8191029985643268849676) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436088337) (lf 9060614172) (lf 999902477678002236) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 1008900882047959084) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832672917) (lf 84671791390732) (lf 14832672917) (lf 14832672917)) (node (lf 974947) (lf 999883789201817614) (lf 974947) (lf 974947))) (node (node (lf 12416458905) (lf 112159246712908) (lf 12416458905) (lf 12416458905)) (node (lf 33538661785629) (lf 7600977391653600460852) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 124805711085606) (lf 51133398229021) (lf 51133398229021)) (node (lf 3416479) (lf 6936804515414115024916) (lf 3416479) (lf 3416479))) (node (node (lf 8412526037914533249156) (lf 837765192095219740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 7600977394952135344186) (lf 4899528773) (lf 4899528773)) (node (lf 6510321697) (lf 1022431476971077688) (lf 6510321697) (lf 6510321697)) (node (lf 3424565) (lf 999881586957074454) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 91269800378406) (lf 548899)) (node (lf 1384489) (lf 963870381587218460) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8412697184591615311930) (lf 1663051) (lf 1663051)) (node (lf 1013430876934635680) (lf 124808529051710) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 11476787339) (lf 3482023) (lf 8560280130087163756576) (lf 11476787339)) (node (lf 131403519221903) (lf 8043591158634331406380) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 1144027563506401358) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958115) (lf 8191075021639542636556) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 981880385204600878) (lf 8191327260602071187536) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 8043600166933097791534) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1022407284896333838) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 7674737325460087685134) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569869) (lf 119855693824090) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685090993) (lf 1008905280094470196) (lf 12685090993) (lf 12685090993)) (node (lf 6510338127) (lf 1022424878290599968) (lf 6510338127) (lf 6510338127)) (node (lf 3195157) (lf 8560280123490093989908) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 990895282450038844) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 963882476215304220) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688581) (lf 1144016568390189114) (lf 51132458688581) (lf 51132458688581)) (node (lf 130307766132933) (lf 1022438075651555408) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112711552835723) (lf 8925708295) (lf 8191183122324250886182) (lf 112711552835723)) (node (lf 11879702701) (lf 8264979109117012951084) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 1026940569324912730) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676909) (lf 990868890009976844) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838675991) (lf 1026919680013271092) (lf 5838675991) (lf 5838675991)) (node (lf 11511025036863824265240) (lf 8265060175009817395246) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691900407449987383320) (lf 1022413882368851988) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8120901689) (lf 8117243013746342936596) (lf 8120901689) (lf 8120901689))) (node (node (lf 1318945) (lf 1144039658738401380) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 837769593765707830) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862871) (lf 1022435873675477028) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211553) (lf 8191075027137100775446) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3293529) (lf 999920073890840668) (lf 1237127)) (node (lf 12550758539) (lf 981902372551442460) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 981896876469731404) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266394310) (lf 6936642381429482881036) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842263877932630150) (lf 117656670355484) (lf 936849882932035640) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 8265105209906579554348) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1144037459111116896) (lf 14430134467) (lf 14430134467)) (node (lf 16040911055) (lf 6936651389728249266190) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 981886982274367546) (lf 3825410069) (lf 3825410069)) (node (lf 11585104750433446281258) (lf 1144009971320422446) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122610379350171) (lf 1022418280549646358) (lf 122610379350171) (lf 122610379350171)) (node (lf 115457101795695841518534718) (lf 720657308400746516) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528357437477) (lf 918828887084204060) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 1008906379606097974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690051105) (lf 1022424879364341808) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440941) (lf 8117396137233185439766) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384581) (lf 3424615) (lf 990879885126254624) (lf 1384581)) (node (lf 6936768500368374268044) (lf 1144037459110920220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1049465172316979368) (lf 792718206208180236) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805715087) (lf 139646903238684) (lf 972891874627551294) (lf 10805715087)) (node (lf 99517816152213) (lf 1026915280557473836) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960373522580) (lf 1022408384273760268) (lf 120960373522580) (lf 120960373522580)) (node (lf 811059) (lf 7674566188674247294990) (lf 811059) (lf 811059))) (node (node (lf 120409073868939) (lf 981897977524863054) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107381) (lf 8412634130898297126964) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 124807187480636) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 8117396136133673811988) (lf 3178761) (lf 3178761))) (node (node (lf 56628003282983) (lf 1026916379263352860) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416069) (lf 8412634134196832010298) (lf 5436416069) (lf 5436416069)) (node (lf 6510223393) (lf 1044959920468590648) (lf 6510223393) (lf 6510223393)) (node (lf 3424567) (lf 8560226081394077073430) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 936845489851727920) (lf 1335429)) (node (lf 7046766631) (lf 1035927976698888220) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 9371927876426256826426) (lf 13893214411) (lf 13893214411)) (node (lf 811043) (lf 1022431477776384068) (lf 811043) (lf 811043))) (node (node (lf 7453250302387237781643) (lf 3506547) (lf 828752495550857252) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 9371756731943835041836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1008923971792142422) (lf 1712209) (lf 1712209)) (node (lf 1859755) (lf 7231862344203410636812) (lf 1859755) (lf 1859755))) (node (node (lf 14161240211) (lf 95666438012974) (lf 8560289163674697580624) (lf 14161240211)) (node (lf 135802102669479) (lf 9371765740242601426990) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 1022424877082640398) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 8191291195521168441358) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228128791) (lf 123154228707424) (lf 4228128791) (lf 4228128791)) (node (lf 103366442483872) (lf 1026919678603984948) (lf 103366442483872) (lf 103366442483872)) (node (lf 6376087639) (lf 1022438072430329888) (lf 6376087639) (lf 6376087639)) (node (lf 3326229) (lf 846761402407813142) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3244369) (lf 114359544709182) (lf 303109)) (node (lf 15637881001) (lf 1035940071326973980) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 927853680941187148) (lf 51132458639373) (lf 51132458639373)) (node (lf 1062977070778040484) (lf 1022439175700070488) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 918828891447050372) (lf 9060614149) (lf 891803990382592038) (lf 918828891447050372)) (node (lf 11879686289) (lf 837764096744439852) (lf 11879686289) (lf 11879686289)) (node (lf 941365585509941392) (lf 119854821408858) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1957999) (lf 8191291194421656813580) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 1144013270325116980) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 8265105211006091182126) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 124804502372372) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007707) (lf 792718206745051156) (lf 1007707) (lf 1007707))) (node (node (lf 15100813465) (lf 9060679792) (lf 15100813465) (lf 15100813465)) (node (lf 11953940559313576148996) (lf 8043699250522946633782) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140202699612367) (lf 1022413883576811558) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195173) (lf 6936723451720333836310) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3440987) (lf 8117306070738196004896) (lf 598033)) (node (lf 90673421238059478307651620) (lf 117655797940252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 1008918474770874444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454243941) (lf 8191020978444014092300) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140973581) (lf 123151744991239) (lf 7674737348549831868472) (lf 1140973581)) (node (lf 1482805) (lf 9371909854331165917228) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 1144039658134372452) (lf 14564352197) (lf 14564352197)) (node (lf 16040714415) (lf 720660612304338958) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 927853682484691020) (lf 5973155865) (lf 5973155865)) (node (lf 103366643826842) (lf 819754096281436212) (lf 103366643826842) (lf 103366643826842)) (node (lf 999920078253867210) (lf 1022425977131155478) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17114710238) (lf 8560009907512451268628) (lf 17114710238) (lf 17114710238))) (node (node (lf 88255274414891845003001860) (lf 1008900880973791260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 1026920778652483638) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510338129) (lf 1022438073504071728) (lf 6510338129) (lf 6510338129)) (node (lf 3440943) (lf 7674692293861860409366) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3178857) (lf 8117450185926272122912) (lf 1646737)) (node (lf 8707709974640019669132) (lf 1144039658134208540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300559) (lf 963883578008715342) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007725) (lf 936833394284298252) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 837764097616855084) (lf 1044953867785797694) (lf 11879456909)) (node (lf 103915996881045) (lf 1035922480349102124) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 1022420478901846028) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 6789140487533087719438) (lf 2023635) (lf 2023635))) (node (node (lf 119859250946186) (lf 113258624057422) (lf 119859250946186) (lf 119859250946186)) (node (lf 1548461) (lf 9371864822732938641460) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 124808529657936) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 7674692292762348781588) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 837768490630152220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 9371864826031473524794) (lf 7047094345) (lf 7047094345)) (node (lf 123710025179345) (lf 891816086956720188) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211577) (lf 792721505682587680) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 972865490777735200) (lf 548869)) (node (lf 100617059360931) (lf 1035926877187244060) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638012103) (lf 8043744288718243676218) (lf 15638012103) (lf 15638012103)) (node (lf 123709890896033) (lf 990895278759051324) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1138699) (lf 3359083) (lf 8117504229121800667168) (lf 1138699)) (node (lf 34637904994319) (lf 139646433427484) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945487) (lf 8412724217184495861838) (lf 122609573945487) (lf 122609573945487)) (node (lf 811051) (lf 6493974566855176880140) (lf 811051) (lf 811051))) (node (node (lf 7674638256168252850316) (lf 94566926385196) (lf 7969930297422576746566) (lf 7674638256168252850316)) (node (lf 846777897163456660) (lf 6715425586424339398702) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103367511432038389123694614) (lf 1022438071088152588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135255098540210) (lf 7305739393590442262542) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 51129505521685) (lf 1008923973335646294) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228341807) (lf 963869283820683316) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 1022407286104293408) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 999880487445446676) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3293511) (lf 972878684917268536) (lf 1597575)) (node (lf 7046832169) (lf 1008908577555300380) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 1026922977138868282) (lf 14698537163) (lf 14698537163)) (node (lf 1876069) (lf 1022431477910601798) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3219847) (lf 972867685371592740) (lf 42334217805837)) (node (lf 62125695688749) (lf 8412535047308448284716) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 1035945570093285462) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 7674638245168773726220) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182836929063844724740) (lf 837768495663366196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675685277862) (lf 8412553062806469427246) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798002144061472918) (lf 1022439170734014478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 6051207677487115059220) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228046863) (lf 1144037459715145824) (lf 4228046863) (lf 4228046863)) (node (lf 103366442483872) (lf 9371981916323250487348) (lf 103366442483872) (lf 103366442483872)) (node (lf 6376054863) (lf 1022418281489170468) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 999883789738688534) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3424599) (lf 990899680496549956) (lf 1613957)) (node (lf 11745468587) (lf 981897974504865820) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 8412679180088710447180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108203214782563847118798918) (lf 693632417335984140) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5301985295) (lf 98964972404764) (lf 8191291214212866113584) (lf 5301985295)) (node (lf 3959873587) (lf 8412634126500250615852) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1026943868396666976) (lf 6107619411) (lf 6107619411)) (node (lf 8523735143) (lf 5534689832924518449166) (lf 8523735143) (lf 8523735143))) (node (node (lf 963870385950048390) (lf 1035927978913873974) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 833265998702641304) (lf 1008901981559586862) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1794139) (lf 1022438071625023508) (lf 1794139) (lf 1794139)) (node (lf 1802428) (lf 972862191840198676) (lf 1802428) (lf 1802428))) (node (node (lf 11208532131) (lf 139646903238776) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 9371864823832450269238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144037465621479630) (lf 1022431475763118118) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162407) (lf 6936768487716607623190) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1106053) (lf 3514795) (lf 8560081971703559094304) (lf 1106053)) (node (lf 95119232770189) (lf 119854284357660) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 9371972922318135263308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500754985) (lf 675616914080448524) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473613) (lf 126452897726492) (lf 8560226100085774745656) (lf 3288473613)) (node (lf 33538661720085) (lf 981879284820557868) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836805) (lf 1022395190134030348) (lf 14832836805) (lf 14832836805)) (node (lf 7583965233) (lf 936833394418515982) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805780629) (lf 112159112429644) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 837768494254080052) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 1044959918186889238) (lf 1810525) (lf 1810525)) (node (lf 8121098337) (lf 7674638249566820237332) (lf 8121098337) (lf 8121098337))) (node (node (lf 125905692598437) (lf 1144008871808172060) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093574) (lf 100063612108854) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 53332555800609) (lf 124806918291512) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260721) (lf 891795194289569814) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 846766900234387492) (lf 286731)) (node (lf 8486322021408760414342) (lf 837769590141796380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335817) (lf 963872582355566650) (lf 14564335817) (lf 14564335817)) (node (lf 1013431976714764448) (lf 1044938474623098940) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476770955) (lf 3506539) (lf 8191327234213792120864) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 8412499018511429255212) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606491791) (lf 1026933972255146062) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941731) (lf 7231844329804901122060) (lf 1941731) (lf 1941731))) (node (node (lf 10403094675) (lf 918829990421299246) (lf 8560262136579375169606) (lf 10403094675)) (node (lf 31339772698647) (lf 9371756733043346669614) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 1022399588314824718) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 990869989521604622) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 1144031962157006934) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216672815) (lf 981883682330198068) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001999) (lf 846764697520144416) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 8560226080294565445652) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3457357) (lf 103364428283964) (lf 1335443)) (node (lf 12416524455) (lf 102262634922012) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 9371981919621785370682) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 107598678076773038304280644) (lf 1044959921408114758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 7674674288259443916838) (lf 81000834017453136196747268)) (node (lf 11216124826914795126800) (lf 7527109346167288709164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461164236816) (lf 1008926170815397978) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315497005) (lf 846753699920838668) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147957909) (lf 963869285229969460) (lf 12147957909) (lf 12147957909)) (node (lf 1107986125593821334) (lf 7600977388355065577518) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691792317210438467608) (lf 1022405086275698708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577650871) (lf 675621312126959636) (lf 16577650871) (lf 16577650871))) (node (node (lf 1288081174635479062) (lf 125353252028516) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 14161584323) (lf 7527109351664846848054) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 1022424878559035428) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490079) (lf 6936696430122569564182) (lf 3490079) (lf 3490079)))) (node (node (node (lf 319495) (lf 3211609) (lf 990910675612827736) (lf 319495)) (node (lf 12550791339) (lf 113257214492700) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 8265123241897275113548) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805324288199) (lf 5903624713299868942348) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 113811198697611) (lf 112159112134684) (lf 7674692312553558081592) (lf 113811198697611)) (node (lf 12148170899) (lf 9371864818334892130348) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 9371981940512506298464) (lf 1728707) (lf 1728707)) (node (lf 8523735087) (lf 7674512145478718750734) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 100064484589622) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 1035923579323858990) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191374922) (lf 1022405086409916438) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8523735135) (lf 6493974571253223391252) (lf 8523735135) (lf 8523735135))) (node (node (lf 12013854883) (lf 810742494416699420) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 981884782378696758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690051161) (lf 1022418282294476848) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326247) (lf 6936804516513626652694) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646727) (lf 3506533) (lf 882793492458749984) (lf 1646727)) (node (lf 103915728511117) (lf 1035951066443415580) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 1144026463994773580) (lf 52232238784527) (lf 52232238784527)) (node (lf 128108541542600) (lf 720660612170121228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436219409) (lf 8926461980) (lf 8560262131081817030716) (lf 5436219409)) (node (lf 101716973740181) (lf 1008900882584829996) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960776290500) (lf 124804905664524) (lf 120960776290500) (lf 120960776290500)) (node (lf 974931) (lf 1044919785475604494) (lf 974931) (lf 974931))) (node (node (lf 14563942553) (lf 1144026464464650316) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 7896125296833490157620) (lf 12685107381) (lf 12685107381)) (node (lf 53332555702301) (lf 124806382174256) (lf 53332555702301) (lf 53332555702301)) (node (lf 3514795) (lf 828743699457835028) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 918829986595848220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 7896125300132025040954) (lf 5436416071) (lf 5436416071)) (node (lf 6510288977) (lf 1022435875017654328) (lf 6510288977) (lf 6510288977)) (node (lf 3473717) (lf 1044917583901868054) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 990883187822133286) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 981884780365135900) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 8486484160886587736122) (lf 5302231115) (lf 5302231115)) (node (lf 827491) (lf 124809065988158) (lf 827491) (lf 827491))) (node (node (lf 13624270987) (lf 3391859) (lf 8560289137286418513952) (lf 13624270987)) (node (lf 96218744414351) (lf 8264952087519248678956) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 8265123247394833252438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958091) (lf 8560009903114404757516) (lf 1958091) (lf 1958091))) (node (node (lf 12013723795) (lf 1008901983103090734) (lf 8560262142076933308496) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 8264961095818015064110) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 1022408384407977998) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 7969885230639977381902) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164982626875768844) (lf 119855693889626) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12685090977) (lf 1008905280631341108) (lf 12685090977) (lf 12685090977)) (node (lf 8523620447) (lf 1022425977802244128) (lf 8523620447) (lf 8523620447)) (node (lf 3227925) (lf 720660612841209878) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3457359) (lf 999902481704796220) (lf 1089541)) (node (lf 15637749925) (lf 981896874993221660) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 7896134317226884448332) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108474179749) (lf 1022439175163199568) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 774698310208405636) (lf 113258757996549) (lf 8560118003799113007142) (lf 774698310208405636)) (node (lf 11879702697) (lf 8412553061706957799468) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556881) (lf 1026940569861783642) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941709) (lf 999876089398935564) (lf 1941709) (lf 1941709))) (node (node (lf 5838659603) (lf 1035926879268028468) (lf 5838659603) (lf 5838659603)) (node (lf 94300641405253634983526424) (lf 918829989012013102) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101272279) (lf 1022418280415428628) (lf 15101272279) (lf 15101272279)) (node (lf 66527500640313) (lf 8559964871516177481748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830173) (lf 126451891093509) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 837769594302578742) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 1022438072698765348) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 8560009908611962896406) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3342681) (lf 1044956070164627548) (lf 1368199)) (node (lf 1417261) (lf 1008923970718318620) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 981896877006602316) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266394278) (lf 666609714825691148) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927837190414786694) (lf 117656804573212) (lf 972878680487870520) (lf 927837190414786694)) (node (lf 12550824099) (lf 8412679162496524402732) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 9371981942711529554020) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 7674521152677973508110) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 1026922978548154426) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 7527091336166825705524) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733373595) (lf 846759199962005526) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204243271902) (lf 7674566191972782178324) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 55528894341157) (lf 927836086473162780) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 1008906380142968886) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332690018385) (lf 1022425978875985968) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 846759197478977558) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3457383) (lf 999887084515213344) (lf 1646725)) (node (lf 8707709976289488486564) (lf 1035953265466703900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929432590) (lf 8412679181188222074958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 128108541313192) (lf 828747003227209740) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11879456911) (lf 139647037456412) (lf 999913472794427454) (lf 11879456911)) (node (lf 103916265447589) (lf 1026915281094344748) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960776175764) (lf 1022413881831981068) (lf 120960776175764) (lf 120960776175764)) (node (lf 679987) (lf 8117288046444081840142) (lf 679987) (lf 679987))) (node (node (lf 102264984453258) (lf 1008919575289135182) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107373) (lf 8486421107193269551156) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 15234973758) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 8191183112428646236180) (lf 3211529) (lf 3211529))) (node (node (lf 56628540203047) (lf 1035923578652311580) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 8486421110491804434490) (lf 5973286981) (lf 5973286981)) (node (lf 123710025212121) (lf 103360737296444) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473719) (lf 8560262110191096102934) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 990888685380272176) (lf 1597573)) (node (lf 3288670245) (lf 100063074762780) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 8486511182484352008250) (lf 13758980291) (lf 13758980291)) (node (lf 1876195) (lf 1022435875822960708) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3252619) (lf 7674674287159932289060) (lf 1155085)) (node (lf 1071953480082866318) (lf 6863008545114027376684) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 53331750412365) (lf 1008923972329013334) (lf 53331750412365) (lf 53331750412365)) (node (lf 1663147) (lf 7674584201973245181964) (lf 1663147) (lf 1663147))) (node (node (lf 7748434236364146507923) (lf 95666572230702) (lf 8560280160873489334360) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 7600896323561772761134) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 1022425976594284558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 8191327224318187470862) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375612439) (lf 123154362925152) (lf 6375612439) (lf 6375612439)) (node (lf 12617973936) (lf 1026919679140855860) (lf 12617973936) (lf 12617973936)) (node (lf 69825364451407) (lf 1022439171941974048) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 84672462176278) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3260753) (lf 118757591285822) (lf 565253)) (node (lf 8560118009301034123428) (lf 112157702848540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947140) (lf 927853681478058060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1044961022799544484) (lf 1044959922616074328) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 918828891648401540) (lf 94566925828124) (lf 936839987327385638) (lf 918828891648401540)) (node (lf 797232803100295312) (lf 9371783753541599313964) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1008921229322190992) (lf 1144034160576168026) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584211047) (lf 8560226075896518934540) (lf 7584211047) (lf 7584211047))) (node (node (lf 819738705199775878) (lf 1144013270459334708) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974313) (lf 8265123225404600696878) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509721) (lf 1022424877485293588) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007675) (lf 828747003764080660) (lf 1007675) (lf 1007675))) (node (node (lf 15100813457) (lf 139646433361925) (lf 15100813457) (lf 15100813457)) (node (lf 11953940561512599404548) (lf 8265060179407863906358) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202699579599) (lf 846767996055027750) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227941) (lf 7305658333195195957270) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3473755) (lf 8191093047033168429088) (lf 335897)) (node (lf 90673421238059478307651596) (lf 1144031961552699420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 9371954907919625748556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500755045) (lf 8559955859918876213260) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731791) (lf 125353251864604) (lf 7969885253729721565240) (lf 2214731791)) (node (lf 31339638579237) (lf 8265123224305089069100) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564352149) (lf 126451891175526) (lf 14564352149) (lf 14564352149)) (node (lf 7584210993) (lf 747682210068611086) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268893333) (lf 963882476215304197) (lf 10268893333) (lf 10268893333)) (node (lf 103366643761306) (lf 9371765743541136310324) (lf 103366643761306) (lf 103366643761306)) (node (lf 999920078253867162) (lf 1022431474689376278) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204243271902) (lf 738671706910261268) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88255274414894044026257412) (lf 1026915279751708700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 9371972910223507357750) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332689952801) (lf 1022439173015715888) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457327) (lf 7969840199041750106134) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384601) (lf 3211625) (lf 7969885240535582031904) (lf 1384601)) (node (lf 8707709976289488437388) (lf 126451354222620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945543) (lf 9371909873022863589454) (lf 122609573945543) (lf 122609573945543)) (node (lf 893003) (lf 972862191303327756) (lf 893003) (lf 893003))) (node (node (lf 14026940557) (lf 918828890909671468) (lf 999920069864292414) (lf 14026940557)) (node (lf 846777897163571364) (lf 9371981911925203976236) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106488855) (lf 1022424876948422668) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 747675607630135310) (lf 2023603) (lf 2023603))) (node (node (lf 981886983751221386) (lf 113258758275150) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685058221) (lf 8265069185507607035956) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 124809066528856) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 7969840197942238478356) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952419553286) (lf 927840484519739420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 8265069188806141919290) (lf 7047159881) (lf 7047159881)) (node (lf 123710025179297) (lf 1022425979681292348) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227961) (lf 828750302701617184) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 990879889287249952) (lf 90119)) (node (lf 127005875364007) (lf 98963563118620) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 8265105217603160948794) (lf 14027399365) (lf 14027399365)) (node (lf 123709622460577) (lf 1022438074309378108) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1006739467) (lf 3391851) (lf 8191291205416773091360) (lf 1006739467)) (node (lf 34637770711055) (lf 7527055302971760164908) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 1008919573745631310) (lf 131405666967695) (lf 131405666967695)) (node (lf 614443) (lf 6789122472035066576908) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 94566926450732) (lf 8191291226307494019142) (lf 1204243)) (node (lf 1499191) (lf 7527082325669036064814) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 1022439170599796748) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 8191183109130111352846) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477261) (lf 1035945571099918422) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216705583) (lf 963869284357554228) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034767) (lf 1022408385615937568) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293453) (lf 1044916484390240276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3342663) (lf 990893083426783288) (lf 1204363)) (node (lf 7046897705) (lf 1026922976333217820) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 9371972912422530613306) (lf 13893197963) (lf 13893197963)) (node (lf 64328477483077) (lf 1022435875957178438) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 8191291207615796346916) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 819749697698054188) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 117655798153302) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194605) (lf 8117360102938608271372) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182836931263069331460) (lf 918833288956182580) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107986675685277846) (lf 837765195719196718) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798001593970114710) (lf 1044959917650018318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 6124994653782087483412) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375530511) (lf 1035953267681312868) (lf 6375530511) (lf 6375530511)) (node (lf 4765294659) (lf 98964100481076) (lf 4765294659) (lf 4765294659)) (node (lf 8523604055) (lf 846766896543399972) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 1044919786012475414) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3473751) (lf 990900780008177734) (lf 1105927)) (node (lf 12550774955) (lf 1008919572671741980) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 963882477960216652) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563847118798886) (lf 5903597691702104670220) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723237347941498886) (lf 98959536390151) (lf 8560280138883256778800) (lf 81605370723237347941498886)) (node (lf 12282405043) (lf 8486421102795223040044) (lf 12282405043) (lf 12282405043)) (node (lf 6107586579) (lf 9371972933313251541088) (lf 6107586579) (lf 6107586579)) (node (lf 7449927759) (lf 693635716005134350) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 100063074762757) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1008901982096457774) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 1022439171136667668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 15839494332) (lf 990876590349713428) (lf 15839494332) (lf 15839494332))) (node (node (lf 11476967587) (lf 139646433427463) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 927841586313281590) (lf 1630279) (lf 1630279)) (node (lf 1144037465621446862) (lf 1022435873809694758) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211559) (lf 7674638250666331865110) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3375461) (lf 7305739403486046912544) (lf 1187975)) (node (lf 103915728511141) (lf 119854821228572) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1035940071998275660) (lf 1695823) (lf 1695823)) (node (lf 66528037642341) (lf 7674521151578461880332) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957261) (lf 8926396444) (lf 8191327247407931654200) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 9371927868729675431980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836757) (lf 1022398488668962828) (lf 14832836757) (lf 14832836757)) (node (lf 958563) (lf 972862191437545486) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 112159246647372) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 837768494790950964) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555817037) (lf 124805308432416) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162371) (lf 8117360107336654782484) (lf 3162371) (lf 3162371))) (node (node (lf 6641602578041397330052) (lf 810743593928343580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 1144014369366868022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510321745) (lf 1022424879901212728) (lf 6510321745) (lf 6510321745)) (node (lf 3309873) (lf 936831191234363414) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 990882088310505508) (lf 286739)) (node (lf 8486322024707362447494) (lf 918834384642424860) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638077641) (lf 963872582892437562) (lf 15638077641) (lf 15638077641)) (node (lf 1013431976714698912) (lf 1044959920737026108) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13624254603) (lf 3539307) (lf 8560262115688654241824) (lf 13624254603)) (node (lf 97318524510351) (lf 783720900679024684) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 9371981930616901648462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941707) (lf 7674566187574735667212) (lf 1941707) (lf 1941707))) (node (node (lf 12013707411) (lf 927837189810274350) (lf 8560289158177139441734) (lf 12013707411)) (node (lf 34638307581975) (lf 6863008546213539004462) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 124804905680910) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 999877188910563342) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129237020685) (lf 1026940570734198874) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341879) (lf 981883682867068980) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1022420480244023328) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 8560262109091584475156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3490125) (lf 936852086921494588) (lf 1597587)) (node (lf 15637749927) (lf 1144016568389681180) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 102262635364410) (lf 1679437) (lf 1679437)) (node (lf 107598678076773038304280612) (lf 1044943973456347206) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017453136398098436) (lf 3506559) (lf 7969822193439333613606) (lf 81000834017453136398098436)) (node (lf 11216124826914795094032) (lf 7896044227642150830124) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 1008926171352268890) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941733) (lf 8117414146134136815628) (lf 1941733) (lf 1941733))) (node (node (lf 810731505810817156) (lf 981883683739484212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 7896125293534955274286) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 1022407285298987028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121032793) (lf 7674521155976508391444) (lf 8121032793) (lf 8121032793))) (node (node (lf 1288081174635479054) (lf 125352379449351) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 13624729795) (lf 8043618185729653817398) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862875) (lf 1022425978070679588) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522847) (lf 7674566193072293806102) (lf 3522847) (lf 3522847)))) (node (node (node (lf 581639) (lf 3227993) (lf 999917874867585112) (lf 581639)) (node (lf 11745452171) (lf 113257751363612) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 8412697194487219961932) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805324288167) (lf 6493920523659648335884) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 783705509597364358) (lf 113258623778844) (lf 7969840217733447778360) (lf 783705509597364358)) (node (lf 12550856883) (lf 8412643133699505373228) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 123153356292192) (lf 1728659) (lf 1728659)) (node (lf 7449731119) (lf 693636815516778510) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 918836587491065914) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751533025091634) (lf 95665565597742) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12765696389844703002698) (lf 1022407285433204758) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8523735103) (lf 6789122476433113088020) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013887651) (lf 819749693805658140) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 9371927874227233570870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690051153) (lf 846773493613166640) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375405) (lf 7305739397988488773654) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187973) (lf 3539301) (lf 936836688792502304) (lf 1187973)) (node (lf 130304007577741) (lf 123152819290140) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 1144026463994839116) (lf 52232104501263) (lf 52232104501263)) (node (lf 128108541542568) (lf 738675010679635980) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 82209907429036952849072140) (lf 8053293063) (lf 936857579513495614) (lf 82209907429036952849072140)) (node (lf 103915996995749) (lf 9371954890327439704108) (lf 103915996995749) (lf 103915996995749)) (node (lf 120960776290452) (lf 1022405085738827788) (lf 120960776290452) (lf 120960776290452)) (node (lf 974899) (lf 6493974567954688507918) (lf 974899) (lf 974899))) (node (node (lf 14564139161) (lf 1144026464598868044) (lf 14564139161) (lf 14564139161)) (node (lf 12685107373) (lf 8043699249423435006004) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 124806919045176) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 7674674278363839266836) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855876) (lf 927837185984806940) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 8043699252721969889338) (lf 5973286983) (lf 5973286983)) (node (lf 53332287299617) (lf 1022438074040942648) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 8191246163922941165590) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 828759098794639408) (lf 1138821)) (node (lf 3288670247) (lf 1008906378532012060) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 981886980865081402) (lf 6107537483) (lf 6107537483)) (node (lf 843875) (lf 127558583386174) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3424627) (lf 6789149506826970382372) (lf 11476885643)) (node (lf 792729753094504590) (lf 810742498443296812) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781650092566125265038) (lf 981902374564741206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958059) (lf 6493992581253686394892) (lf 1958059) (lf 1958059))) (node (node (lf 14161207443) (lf 1026916381478387758) (lf 8191345275000580702288) (lf 14161207443)) (node (lf 101717107957911) (lf 819750797209681966) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 1022413881966198798) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800679) (lf 8191246159524894654478) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478164998020239958028) (lf 1144034161046044762) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685025441) (lf 9371954894725486215220) (lf 12685025441) (lf 12685025441)) (node (lf 52232909938767) (lf 1022431475360464928) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277077) (lf 792718206879268886) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3490127) (lf 1044938477978583100) (lf 106501)) (node (lf 12416589993) (lf 1008918473160097820) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 8265069198701746569292) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497435301) (lf 1044959922079203408) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918813498284261508) (lf 125353386082309) (lf 846767993571999782) (lf 918813498284261508)) (node (lf 11879702673) (lf 8486340038001930223660) (lf 11879702673) (lf 11879702673)) (node (lf 1008921229322191048) (lf 9371972930014716657754) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941677) (lf 8191237151226128269324) (lf 1941677) (lf 1941677))) (node (node (lf 5838921751) (lf 98964972896308) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289750265880) (lf 8265069182209072152622) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14564384969) (lf 846758100450377748) (lf 14564384969) (lf 14564384969)) (node (lf 113643491687329514818043960) (lf 720660612706992148) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6509830169) (lf 126451891093511) (lf 6509830169) (lf 6509830169)) (node (lf 11953832472922519257092) (lf 9371783759039157452854) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 122610245099727) (lf 1022439172210409508) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326241) (lf 6789140491931134230550) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1630343) (lf 3359067) (lf 1044957169676255326) (lf 1630343)) (node (lf 26941055082509) (lf 1035945568885194780) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 8412724216084984234060) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870067985174806694) (lf 7674512144379207122956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927837190347636870) (lf 119855693643804) (lf 990893079265787960) (lf 927837190347636870)) (node (lf 12550824083) (lf 963864885774172204) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 125352379547748) (lf 14698569923) (lf 14698569923)) (node (lf 17114718415) (lf 8117243010447808053262) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825475609) (lf 102263507779642) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 8043600170231632674868) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 1022420479572934678) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114775790) (lf 8117288049742616723476) (lf 17114775790) (lf 17114775790))) (node (node (lf 88253503491431971867082756) (lf 963864884028997660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 9371954895824997842998) (lf 127007486189767) (lf 127007486189767)) (node (lf 6510338137) (lf 1022431476434206768) (lf 6510338137) (lf 6510338137)) (node (lf 3506477) (lf 7231970436092025864214) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253521) (lf 3506535) (lf 1044923081460006944) (lf 1253521)) (node (lf 8707655931444491223180) (lf 125351842578460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644899552838074382) (lf 8486466157483194499150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 128108407095464) (lf 846761401736724492) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14026940559) (lf 783720902088310828) (lf 1044949469739221054) (lf 14026940559)) (node (lf 103916265447573) (lf 9371972904725949218860) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1022418279878557708) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 8191075022739054264334) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 119857170497674) (lf 1026933973664432206) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058221) (lf 918833287546896436) (lf 12685058221) (lf 12685058221)) (node (lf 1810651) (lf 124807724351556) (lf 1810651) (lf 1810651)) (node (lf 3227913) (lf 8560117993903508357140) (lf 3227913) (lf 3227913))) (node (node (lf 88858040197222780681601030) (lf 95665028186140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 918836586081779770) (lf 7047028805) (lf 7047028805)) (node (lf 123710025212113) (lf 882808887701962812) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 8560289131788860375062) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1044931880908816432) (lf 1138823)) (node (lf 3825541157) (lf 100063611633692) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 1008908578629353530) (lf 14698520779) (lf 14698520779)) (node (lf 1892579) (lf 1022438074846249028) (lf 1892579) (lf 1892579))) (node (node (lf 15944059559947) (lf 3424633) (lf 846766894060372004) (lf 15944059559947)) (node (lf 1071953480082833550) (lf 7527091331768779194412) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62127843434573) (lf 9371954913417183887446) (lf 62127843434573) (lf 62127843434573)) (node (lf 1071986468854513834) (lf 8117306059743079727116) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1220629) (lf 95666438078510) (lf 8560289168072744091736) (lf 1220629)) (node (lf 100617327796375) (lf 7896044228741662457902) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1022431474152505358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 8560262105793049591822) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128783) (lf 123154228772960) (lf 4228128783) (lf 4228128783)) (node (lf 12617973920) (lf 9371972909123995729972) (lf 12617973920) (lf 12617973920)) (node (lf 6376087631) (lf 1044959918857977888) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 936833394955386902) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3293521) (lf 120956614574142) (lf 1155205)) (node (lf 3154485291) (lf 112158239719452) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 9371873843126332932172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1062975421309026468) (lf 1022439175968505948) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1171471) (lf 94567060045852) (lf 8560289140584953397286) (lf 1171471)) (node (lf 1466419) (lf 7896125292435443646508) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1144034160576233562) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523751535) (lf 8117540246923703418892) (lf 8523751535) (lf 8523751535))) (node (node (lf 963853893275631750) (lf 927841587856785462) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639145) (lf 981880383795314734) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 1022425976996937748) (lf 15101272265) (lf 15101272265)) (node (lf 15906611389) (lf 846761402273595412) (lf 15906611389) (lf 15906611389))) (node (node (lf 123156108083344) (lf 139646903238768) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758931139) (lf 8412634131997808754742) (lf 13758931139) (lf 13758931139)) (node (lf 9371954918371161194702) (lf 124805710331942) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260709) (lf 7674593214670058078230) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3490139) (lf 7674638256163890004000) (lf 598041)) (node (lf 90673421238057828838834188) (lf 1008926169741606940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 8486529206778466173004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 57731273498697) (lf 693636815382560780) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473615) (lf 125351036682247) (lf 8191246182614638837816) (lf 3288473615)) (node (lf 33538930286629) (lf 8412697176895033917484) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832787653) (lf 1144040757645934694) (lf 14832787653) (lf 14832787653)) (node (lf 7584161873) (lf 792718206342397966) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805780631) (lf 963882479503720524) (lf 10805780631) (lf 10805780631)) (node (lf 846779546229620890) (lf 7527109350565335220276) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 1022435872735952918) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 8523817073) (lf 7674584206371291693076) (lf 8523817073) (lf 8523817073))) (node (node (lf 99517145063587) (lf 1035922479140667420) (lf 99517145063587) (lf 99517145063587)) (node (lf 7896134315035445444742) (lf 1035927977370370102) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510338081) (lf 1044959919931719728) (lf 6510338081) (lf 6510338081)) (node (lf 3522863) (lf 8117414151631694954518) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646745) (lf 3260777) (lf 8191246169420499304480) (lf 1646745)) (node (lf 1433647) (lf 126451891093532) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 8265123242996786741326) (lf 131405666967751) (lf 131405666967751)) (node (lf 892971) (lf 990876589812842508) (lf 892971) (lf 892971))) (node (node (lf 11879587985) (lf 927836090298646572) (lf 1044957166320730174) (lf 11879587985)) (node (lf 846777897163571348) (lf 94566053969964) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232641372183) (lf 1022425976460066828) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 792711603903922190) (lf 1859795) (lf 1859795))) (node (node (lf 981886983751221386) (lf 113258758340686) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576148527) (lf 8486430114392524308532) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 124809334964316) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 8117414150532183326740) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120685952352403462) (lf 981883680853491740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 8486430117691059191866) (lf 13490512069) (lf 13490512069)) (node (lf 123710025113761) (lf 936852083230507068) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277113) (lf 846764701211131936) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p32566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea427651398e760b141aa854911172034408886090af1c8c36887568ee31c84915476b91162d9c3b58b8f10ae2e543b88a08a24748543ab4b8390b61414422c8a110891dae4458b670ed61a441b8835d0aa61d125bcc4cb2245221e360849f0d12221c2384a9990ca20da445c68b1706480435a8b791116105c89c8b8e91172e9c35f86b7153209043578b9d0c2a1ad45bc873d0d421a2444588931012217489c8b8f243e0da4504521fa2d628228e6c103010545ae39e856b22d544e65d38763172a2e0c3478b878ae612f25c1c6b7153209043578b9d0c2a1ad45bc8ba70e7a1a842c191cd171e487c5d586bf0ec62e542d585ad170e2e0c1c48719082a44e43a9521fa39a2e3c2c186b7153209043578b9d0c2a1ad45bc8ba70e7a1a8491d85af0b7216ec5ca8b871706127420a8689111a219441b858d08e62e8c0629238a39b1ad45bc921f239948f6408880ca39b1ad45bc84170b061adc54c82410d5e2e7430a8ba70e7a1a8491e8bab0d7e473291ec6b516f2105c2c186b7153209043578b9d0c2a2e9c39e86a1239a48ee35e86c3174648e658592378e4645ba91ac40f0ced48ce3fa8875912621d2918c68b0eb544d639e9134a45f13142c28546a3f71cf42c5854a90af478c5d5876b0b662e1c26285b51706106439d91fb0d421ad435b8b79174e2a6424f8a090ad602948dd47718ad21cec8fd86a10d6a1adc5bc8ba71532105c25280a5088220a43b888570a95474630b91d0a45b03d4068522b826e0c52914c3c90c8945762b686ad014a4572913c40b0105489620f84cb0aea1582911c77900c544ae34e825104a644aa910c7b50ffb22743fe521f8ad62822443c887114e20c290ec8531003218c400521b898a140a90cc5350c19072e0e5869ea42f1dc43e752158dfa0d623b5d1e10ed5484e1b88744a423222c344520f8ae61d12906c3c91e2d108638182d505ae10842b1520b849a0d72903c24d0d3d2d6e38184ee915322a442b476b94122d6c5c7876b17292d6e1b8857716b543f603d807f037d2d6e90391fb16b643f2904c3dd224d481e5ca8a090ada15a45bc8b8f224b132c20f912296b7481c585838b07222d6c5d582cf23924492903c24d06b21bf41678b5b071e2eac36c875ca40b044c0a2476ba40a2eac3ad85690e7647ec35d86d70da22e0c5d38ba30832128c2a588590ed620c423883c90a4a2e1a902cb950ec62e9a901c2cf06b148063ad8baaa3ff0b3c1ad51fd899a133c01951fba3f6478c5d585830eb547ee8fd8b8723c62eac36b85a5170547ee8f18bab0b06149639287588a3f149437d851e8c93185c32451f98c3e1b4c1ee87290cad47de3928754a3eb08bc114863aa3e7187c311820aa3df47bc34448858ee2221434451f1814a3ad28f1d1e3174d47be44685470edb1db442f51ed914e2162210c42900651076210841d006547ae0178176a3d318843118032905b224c41651e78afe45328f2c6a7093e10540528440a3c71d8c5ca91e186e2477e2be8744a31b1ae48c651dd86e21d0a3efc61d0d5e18ea3b7c76f0fbd475616791d48fb71f6c8edc8a110e547661218288a3af08fc1528288a3ab1a5c8e9c37106b144de89b8688a3a30f2432451cf90ea224c42351cd8a96472e344885d1126222a8e4c69706b1471e12182c506a947160b1813ca3871c9c3ac51c189a2156a8dfc5770e8146f62be8740a377151c2208857115220a28dcc6e50dbe43223eec8930fb946de07980f5074546d610486d5041946ce02a82090daa45ca8d8c33700c61ffc3bcc8910ef146be1698705022e0c9a8d6c3a907c146ae0218229038a07aa05ac03f04da02d28d4c8a50f65469e088810f0e0946961648358a34704f4396813ea3430b1c193519f80820b1c169812ea24f1cac893519d880211fc25d519b8dfa1c0c28e51998a0e143438251978082059c0415195838a0bfc0f35193838a07a28c8c61d0c420f128c7cd9507da365a8c6c2470d3d462e0b78411231301541168082a0bb0434097505ba0ba154c82d518784460cca8c2c10d02ce04ba8c1c401230311f425f517f80ae1014041517d8dc21b94844517b8236132c0bb51798c3e1c8c3825177821a0be40975175807e02d23ddc8a50f7545ce1148055038a08328b8c0550456083a40fc8a3103d45be36c8756a2db0e1406281aea2ab1cf420b91550ee2200c42b916b86a61bd42a651558f4a20a48aa8196a2d31abc3a151678e721c6c1c787528cff103c04146798cf219fc37b834d22cb225c4508806a2c7132c8a3c56f0b5a451a8b0c7390712452c8a18752a2bf22a440144bd8996156a25bc4b700f612f28aec49d082a1102894d1290ac5456e123836f06b9450635691408c63185438586ab0c6145661b891578e861a441ac51558be611028a9c6b706f61d0a8a8c2c9060518e630e8638a29f1cb4382514d8d6a1d1a89ed13d19b9452e39c838906d209041a85149826e06b28a3c4250ab5451630e83c30c7d450e4558805914e20128a0c0a504bd44fe161834ca27b1d8466f463183aa18c289dc40b0ce944e634488ab226f229c4435135858a0d4a899c2cf05aa0832898c73b06a144be3b688aea25b02940cb512b8ac244a626b84d90065449e30f86d5040e195a892c7270eb9448e2bb855a8b1b163420a83c908e119be1218241152119b633680810cdd) (ReplayFast.packedGroup 6 0x412a8bdc03724dd45de39e922a910f1054443516b8e7646ea04ac051012944fe00f92169ea70b4c7a951398c2e473a7c8c41722d5229e1c09138914b3b8c90f417b8e7a05ea33dc043232919e633d8678914703ac92048a18e3a48a22c6c6c70b19227e39c9280913b06147c8489b830649ea44cc73d227d224e11b924891231ce493f488f8e7648ba446c6c323ad22261bf91c690ff059c8bb4865811645ea1a8c73d06a118b630a862c824300e409046458c2e19120eec03b03b9076601d81d883b700ec0ed41d78076075a1dec03d07790ee601e83b8876f00f41db43bb807a0eea055c037015502b601b80ac814f00dc05340a9806e02a2057c037015d04e60258138824b00e409240c78092031a0fcc04d03f107ee02681fa83ef01340fb41ff809a07fa093c039024d07f602681fc824700e409143cd809e0f321e7c04f079d0f2e02783ca87a7013c1e943d1809e0f42323c6170c8d1f4645387d09057229c41540159122005240cc89110311efe44887be8f0b22443c2483d912221fa3f2c8910fc9208e448883c902f22444114811913a205a3e4c89d0f911e8644e87a08f2b22743ca47f790221fda3f7c8110fdd1ebe40887ae8f5320443d4484990ca2122417c865105d1eb643287ac8f4f21943d3488391264842434c8a1113d1fae45087ea903b2284434480f901e2072440c80f1105215640788549083203c4204827901e209a431c86311011f9e43187e68f97218c3e547c190c61f0240ac8a510291d9e45187668f8b228c3e246f791361bda3c7c8990ded1a2644786888efb2234344477b91121a22077c78f01dd018e3be80628eeb1dec03147738eea018a3b4c77300c500563b48014901b203440888b10ea54a9e2d08389069e1bd439c83510d0e1bbc34187531156216645388590a9d0d3639e834c86ab1cf41aa434f8e7a0d3a1a9c73d06a51d4e39c87528a971cec2a5454f8e76153a2a3c73b0a8d152639d85488a9b1cec2a6462f8c2a18ba944c05725114a2e02b928aa50f014494351c580a64712916c05124594a9636c875aa347014c8d151b3845246ca8dac055236902d607d80b4a3eb18748fa51ad80ae46b2902c0532409464e1149192a30b01048c2505d80824172104c0550411082e02a820a841b0154106421180aa08421f1c05707c50f9e02b83e687c3015c1f043df80ae0f7a1f2c05707c9083e02a820e83d3010c0f4513380aa44ca8a6c579229902ee01f80ba816f00fc05b43b38c420eca097c041025d034e02880d281af014406b46578c3e195a09fc053027d05060298140828b014c0a2414380a6050a06ac05101a9033e02880ce81a3014406840b9807e02e205ec03f017904f6029813c8c77187431d463d8c3a18f232ac61f0ca9194e30f865283cf010c0f341ef808607ba0f5c04303d507b602181ec878b01141e2463f8c3a18fa8f9c05523e546460229190a53316d41d79299091d4a8e4008336a5432f245ef86d7178e0f2458b80c507ca3c1494d80f307454a7e2628bca8eab16d43aa83af0df202523b3c76700294a76076904aa5372c5c5e48bdf07ca2f1c06a80c507923c1294cc0cf00560f8a94bc83b09594a56939828ca0970fb4255501f826e3fb280dd04b203e1b7c80d504b8dc21b948254095819e024c04a869ea527154c0bc43af892e12541d783e2a5230f8c31083b10e094a3e382811d225d4a3634d825304a21c1426984d5006544be34d8699013647a241bc7390d9611cc3a9912f106d4a2e23c9289875e0f82943c09501a14a1635581d504b54a0e02b851ea5031b2438b8752a4ab105424e8472a42f00ac2139254a1eb13242784f839d663e0c0c090729f23060473f4f539dc600b4089820b0659396e7a981850312396a7a9cf9103023b02745ce8b1ea6063c8394f0f9e1e43d423590f09dc7014c02a832c926b007c0108176925b185c364871f03ea191a401d217100524a63ed82888fab224c3ea4065926a006400b8065003a01d42d785b30b6a05fc1f1892d125203141e48ee2a27f090c89f527f898a16642a44835912620d293ecfff24f7060473b42d985b21c1293cc73d04860dfc1a6527785ce21ae43588930fd949d612d87d390d222843e952738fba20228b2d1650ded49c610a8dcaa4bb4974031526f80c64974057526d849a0a82439c873114220ca935c89310d549a60248391018d1dde44e877700c512ae255923ba476018a933c16101051e76451879ca49305ac9244895914e225437b526588d6498e27e8970a4c321343c9c8a50f25494692881b8a4bf0fd4299525da49a1dd292dc7b50371496692c85850b0e162463e5259a4b2322c2cb8c9ea4b316642ce8c72a4af31fc2d18c94a3530abc19b87fd0fc51e068d48780a4ab0f8c24c47f391421fca929c70b112f228444b86f6909f2274427478991461e22928c84f113a1ed2927c8751011473e38e8501239e1912926c8a50f01492e0b6924981fe020a923c10101051fc640287f0a48b14cc3bcc0630ef22142921c063095a48ee91d8776a4830fe40ac85ef0a6612b491fc84f2477227441d49b38f1a1ef644e87bc936326c44d98082a47303dc041485f82de020a0bdc7190b3213142a4885f10ca202c45783510d061d4a0bcc17b004e05e2915c3511116153a90fc32d064a044c0b0813ea42b1bec2ad52018762)) (q (ReplayFast.packedGroup 6 0x185c4a589490b062f9438891cf0b5616bc2d68bc917ce2f1c36292a1256a1d4c45688ab10ea47b4450865d212a2f628e7c133221a2f945ef87110b06252c4a48bcb25622f9c36292a1256a1d4c45688ab24d647b495b8bc9098a4abc5ef86c50d6a473a95bc583099214d48de857d212a13b43508bd9076a1c1c32e862ca56b0e241ce92b386e22eca958cbe50b062f7c2da85b3178e1b1c8de86af17b219b432e81f2a55f2f0420b8547255b15ac50e52a1856e0ad4041510d8266443495050958d5e42543a0488f8ace105c44752ab8db247da950cbd317ca44b63b092a517cd44760da912ca21b2f4c9068bdf17a644349508bc91e3e04cc2dd8bcb098a2f942a1852b22de1bf441b8bc10ace105c2a3885d10c249ac3d492a90d421abc35b8bd90cda2a9c383865d0c5e44740e881d50e7e0bf45ac52a9906e2f042b38743143a0d8c1bd81b5032e029455352a18b7a4832886cbd3221a48365f391d78ec22f928b8c6b50af21d02886cbdf178e1b1c5e98f1f0266104c5e483e507922f942a1852b21ba1cc489c910d23ae19b485fc6af0e81163624e858c88271c948b741338266104c2c18f1f17a642fc5e390afa15e2f9c2d385a1179243868b88bcaa15f3c7c5e98583253a2f242cd90aea17f3c7c5e985830b3e16942d48bcb17922f9c8fb87250d2a42fa78fc5830b2a163c2c98be717924a745e3489f86e245a22fbc6af2379104e78f8133082612bc5e08bdf162e1b2430b85f717ce1ce41c8889f115a42bc20b91bd0d421adc441823f154d17de5ef8b1702662f9478f84130bee432636b875a9e0f109487045f78e22185c2fb85ad0b622f2c5e484c521921d12209c13323b62f7c58b849b1e3e2f1c2098be7018a2f9436484751e0e1ccc78e92a117920f9490652a18a6a3c7a8edc0f701a942fe268855b0ac6180485f4833906a217223ac7110c2e16cc2d78bc917960f242628475106621148ed85010e5e228294fc6b50e854a7636b91f69e3f04cc9248bd317ca2c5c3b08be70dae3c7c8fb8bc90a8648ac29586af21ce19b494dc731223d3c7e5e98be50ec22f9c5ef87110c2e12142de85bb02862f242a18bcb0a561314864916917b219b432e8f1f1fea069487d52998a16150a940c4c10202040c1d15249896e20de35a85810e81104e1c8889f115a20d438b86c9018a20dc23a8413083210541e48bcb17822f242d584d1222b15c42ad43af8dae16d43ae413382660ebc39292490b061d7434a86d7178e167c2c98bcb222a2f4a93fc223236149ee11881eea4df08e43385249962e04cc1d792418e4a48ac917c68b0ead48ae3a1874106c60de41b88b5917660e1444c880b0eda425215dc4190a8d0ae615d82b90105470626885630e0a149c08c91c4875f04cc5f383af0b0616842ca85a917962f4c5e39171884a445626890e18ae6156a85fc5212167044c09e50958aca46fc2c08bcb17823c1620b854a9c5f1dd43f382b0928f03cc04148778a3e147426a813c886316ac8e043af962e2f9c1c88bdf113e22b439c8be50ec22f4c21891bc826721dc1d790b324522f945ef8b170d9204cc345868f0d421abc35a86b71c5d04ce43b83af216648a45f2917117be04cc32e873117b23c144a385b50c72150c84a413390ee0ebc859922917ca2f245ef8b170d9204cc0f98bd30a8614ac88a85f3211e03fc0df413390ee0ebc859922917ca2f2409985cb0a56150c88f50b390ee0ebc5ef8bc90e3a2c5c3648be70e720e4444f88ad0862471a1d7cbc91296160c2d3858f0b4a166c5f38bd3178e2f2c36b83af084a03d494c4f0597922c5c5ef894b07ca2f1c94d83c9018a03d47824947a2e22f7c85986430c722a6486f475584860d520f9cbc917be16d42d783e5178e2f2c1e484c521c21ccc89c413397a621dc9148be522e22f240a18bdf162e1b2485f911b21d23fdc0f9873302661d54887913907ca1314857475597a62f245ef894b128e0f245e3904b0dae03643aa5229847219d290fc6d70eb9485e07a80d4a42308fc44144918d2a124243bcbc910ee163c2d2859b17a646565e390afa2c62f2a43bd21117ca2f7c58b86c910ee1a2c34786a10d5e1ad435b866d1c5f2f645e08aa70cba08fc8578bc917be185c1f28bc70792228420a8e2f242d42be5e4861723de43a42478733078e44e45bc929e90ef2f945ef88770cb219745ec86390e8218ec8b984e5212b2a643978731215e190c86e4a9987520f8a43bcbdf162e1b2454c8bc7018a21da54cd21115322f945ef8bc90e3a2c5c30b90950b762f2c262839d21931cec1b1837b06e20de45538bb316b208fc1c282c306a21c248b2509588ce2f945e48bdf162e1b244a589470eba0ebc37c80950e8201e407991d7041e19d484a90bf223643a486485f302ae07cc399919522712a665f28bdf162e1b244a586d7178e031443b8731254121de5ef8bc90792185c4508877153211dc20c91bf1795485e89b8870a3df16ec2da8bcb17a61cec26284170ace47ba8ebc4c523ad48465ef8bc9162e1b245f387390b4e0e4444f88ad0862473a219c65d17b110c65f2926b17be1b2430b86a10d5e1ad435b866d17b22f0455387070cba08fc3168883086610c420b911923af15dc5e551cf9792169c5ef871d238f1d0c1b8837b143a46ee5d99161154d45562b59154a32b013c94e504b809e) (ReplayFast.packedGroup 6 0x21dc2d285a917922f9c268853b23ee1c9434a885890ef2f7c5e386c710d20b74099887717921c741e48be5162e4a944a44b17978e01ec58b80d5018a3c5c2018f0690ef2f7c5e386c70e6e21a416e84d117ca1c4443b8be70ae6156c34791c68e6f2f2c39b813310d212cc16e853f0afa182239bc86917be2f1c2cf8be51e3e1cdc5e44f1f97be2f1c5f287110b3e1b1c4348877129325245f3487790d204cc29d8bc705ba01fc03d92ab0e4a2c5c06a8877018a3c1e2028f1d0e5e3c82434c86917a60b745f2876121922f9a5acd1cb111d21a65f28bc717a63c7c16e813300f62f7c8968b1701aa03149588bc9079214ac78b84031e39216629090b30ac5210e1db880f00c51cde36386170ae23f3a16ec58317be0b745f386c50e2e2f94280c76112922f4a219c5770e890b762c18bdf05ba16cc2d785b517922f2c5e3871d098a106436383c917ca15c4322872f0a02216442142dd97be185c5e9843317921c745f2852b1e0e16ec5e5873b098a20dc5e0888f10ba216c430926b10d21ea495486a10d5e2f64383865d112e1cdc31782bf03a20b745ac8379065e0bf283ec76d0ded3c1e2e08bc717ca2f4c099807f00f62f7c8df88370d5e2f0425b8bd90cda127432e8a1d037e06d4844494b8d5e18e223ac091019d10ce2c19240826741f423a8bdf21ba2f2409985a50b364652099cbdf17ca1c4483e894b17be04cc23a907d1e2a43745f28433243e1bec7838bcb106e46f42be8bc10d5e2f6432e92ad224110ce5e48f1517ca2f7c5e383e5079210cc88750dda1ba14945f385a90b4243845e350dd97ca1c44292894aa1b7044c0b0813ca0fb11d40998bdf1e2a2f945e98f1f0ec244b45f38b1724561a2c35791f717b22f2432e852b223e05bc2a15025847619c278ac23b0ce915c620c84c510b221c223acbdf026615c48128bc90e3a160c23a894b97ce1b144a4c57d20fa46f223acbe5026615c48128bc90b062f7c2d785b517962f1c1f284c50d8e0f2478a894b0cea11d403b8167129245bc37d8f198afa13ba78acbe5179214a42199138929701e411b822d0476252436c8299053e093c0684949978e2c5c06a80c51e2a1cbc78c44758b6a2f1c5ef894b1292020c0de8475017e031458b86d9254242be14e829f0496083223ac5b5178e1b1c2d78bcb0832160c23a8477093620c430991ed0aca151a847c84510b541f63a28a1d0d6e0dc48dd50678fce1dd2812c535099246f42be88370d5e13bc276874505ee0f140178ff582ce04ba553c24d06b120361c4880d254d15c60998bdf17a62a9c03e816b02c205bc2b88be50cea1d845f385bd0b762f242958ff50cba2f648b48371143a05e40da90049feb423c7fa819b21f515c60998aa702de05ac03b8bd30b062f7c5e384bf17ca15c45e483e5079214ac8129104954f2f4c099832f17be2a9c5f2876117ce16f42dd8bc917962f4c2958711106e2f04447885b10c221a43d492a90d5e2f64383865d0e6d2a9e5e98bdf178e2a9c5e483e50b820f245f285430a5645c45e38bd3096e2f0424e9104a04b17cc2f6907c9de3024406b4aa78b0615c68eb8bd28a7b469c09741f38eea1f9c15741338a7a07cc55390af03e62a9c099807d17ca19d477885410ae13bc6399872f21d115c694d90e68a7b07cc55381331de22f1c03b859f0b4a16a45e58bc917ce134429e872523ee148434a815f0ab618442b884ba9de304cc03e8aa703e619d45f28bc717be3bc45e483e50792437c398910e9de301dc29e81bb0c2218342bf84ba83e7160c553813300fa2f7c5f286750e2207cc2da85ad17ce2f2c36281bb1de21d4c4558805073e2ece1b18371176507ce5ef87110b06185c5e386c7204a2f241f281f317ce06ec7788753115a21d47e7c8a1086717dc21941f397be2f241e486c70e22160c2d781f317961cbc39884c50832140486e884702da058c41a90671f9e066423b50258e22160c2d98be703763bc43a988ad115649ac8f692b69de30e24959839e954f4ac45e98f1f026601dc5538ef117ca1d848968be7162e1b5c915868f0d6a1304247849507c600ac0674ef197922f4c03b8bdf178e0f9425f83c9220e17cc2f6907f02da442a553cbdf25622f2438e8bd30266185c5f287610a562f9c553916f0dfa3bc42dd8bcb0e76131441b8bc1111e217442d886124d621a43d492a90d421abc5ec87070cba225c317873705ba2d64096837905fd3c4e812873120a13bc65e98be502664ac403e8675179201dc5ef8bc70b820f9425f83c922e22f0424e90db0e624422553cbd317ca1d845f38bdf17923c7c30b8b171de21b2491588370d421adc5e08aa7047e47ba778cb1717922f4c03b8bdf178e0f9425f80d50792031478985f30bda3bc40b68f14a56b04e43ce8768a5632f4c78f91d7a3ae2f9c920c41324822c5a5d9d2a717652246262854f1122105c2b28bc1239f1ad43a0510d812248b284ac09101a104ce8868133129625248e7909525622f249528be725424ad42d38be517be1b143888753115a21d48b18bc917be185c5e383e50792228439890dea56313442b9855b21ff1a3c3a05095a39e04cc5e590950b42166c5f392ab179142565ef8be50e22473c099894b12924a945f386c525424ad43a988ab23da2f945ef909517b219b432e90fea55f15cc3a0868f16f1473e886813317be))) (q (q (ReplayFast.packedGroup 6 0x40c260534980ee150a9a3c45309814d1637d84eea6871a2c34a8460a59b1ae4966534182da150a652c65b19494cfe0408079097d4cf61f88776a6771cac36a82070ca94ce635b874888ab112422a869e8657087c01d804b029a488a191c32b0dfa0c8a99bc23b25b94cd60aa810909fa04e2999c4db0e094cc643a878ea65f0b2c1688344a65b212429a84b8a657046438253298212048a993c1c903d54c9631a86768f0f017c02d806103ae1f043cc87872647048400580a6a633017c02d800d001e4c62990c0790ce14c7e3268672a63b0c7418b8704a6370c7c3825319814e4b7e96f8122a62f03dc25d531580b60184141808703f202ac92687c6a62711f428c83dea6230b8c984530f88a24c3604580b6a617025c0bb530980be01840ed81270f821e62983c30d038607ea3c5d24d0f154c1605c86b30d3e099431d5303810e031a980c08901e20342194c7010df20ca297fc23103d5489e02292268023488c03187a3104e04e400883caa5fb0fe42f780eb09554bee1fc8e36a5f316042304dc79c4e371c3218e3c95330ffc54c52f78386075a97ac26903d106562bb8194a5e70b3c8a74947928e0a72978c0f901794bbe0af8142a5db03cc06a52eb811605da974c1d122814b960488176832b15f40ca9123197a4b9465652e78442488a972c76119754b8e36b87a8a5c30d6c1ae86fd0d2e1d5a96fc7850f2d4b2612683608f4b22a43d252bf9726330c0ea8aeaa577044c09f431385820c4a953c23f05153c16600849d17ed1ea639387568ddb1a5c1b04443848644c20d6c2cf0e0906560d6857d032a15142b285c30b02454c3d48443257e152c3768681082e2fdc51e8ac906d220323d4d15310c21ea491e92c91e0a0d8c9538c1f14562fdc7e78ab89e0b218491e915309921d0c34692db0d0604cc39687051e0a0b1c95d914b152d4b6e60f8761185d4b266188cd118da2a0c58083691f9d4aee1b392a69e0b29bc3b08a80832b15f40ca85650b024b247828442a2671d845374f058a96105c3b08c5888873c1463643158da61ca41ee8652832b1db4457885b0fe615142e285c306e215948ab81330b0213243a1868b0d1a1a4435086b7257606541c791670d9a4b6c9058359057e1bf416b817701220a8414e81f104560adc188831522660cbc09883dd073e148c29c81be832b15142e184c910c21ea442e882d19a22c046368a83082e06d47e780a506d6110c0ca8ba9076a047c164919909e1455e1b882cf22ad4b762088676a5b72d3c96cc76116894b560ea870b0c5d4b0620c854aa5370cec8eac2c705fd437e1b790de835b47542b281ad253549062628548835b1cec42d8861108a48f40d68381058a22241a7835506c60904960916f10ae4b0c39287430d6e15f492052c1951e140e35b8742835b216c4229123035a16f42da8c0d026e1c8426292c10a0506b62be8545224621843d78565183e1704392916f164e0e2c51581b50359448e1b891230e8548ae393916ea3ab475409987270a8a45bc3ab868b0d261b5c91592d925aa13248de85c0a5b3159494dc58125354b56430923d25aa1c12915c565164e30048de8581183e2fdc94d883324554b5e1bc8742a5ab0afc3a192d106c60dec1a98241151d4b4e168820aa5a30e143aa52cf848a0a72966c2450d3d4756099872723aa1d5a965c1d505cd4b267828c6aa5532ddc24e8b80a5374aa42a585bd25354a36164928d23494b1e20c86cf08ed4b161ab87048d070b141c08682a3f7105c8fd51c98eb21d6c37e91c8a4832b5c575924115fd4b0e38f871519b94b0660f852b185d4afe2b28548a57b0db43ad869723494aee38d871519c54ae60ae813c8d0721843b6923d115e0d543419166a56f1ca432a5233a4660c42959c2c906b54ac61c08c30a4231b3c9084cb98cba32e2956c25306b94aa62a58549082e1314623529b8832105c61d50e7849a439a145c0c50d9e0a2a92ac2c50ee1490609b852b243548ae06286cf24a91bde37b850288e704dc390921a835f106406286cf08e506b60d781ad180204dc2de8c0ca3df0e048ebc2c5069d473e0b18142835f1064062854b035e1ebc43051cb80f201f40df51238d161a4489151c78db2093489151c182d606fc03c8344a377104433a51a7839e00ca8cac07b078944e626484eea25b0efc276512180ee130288fc2c905fd44560af813ca21f0dcc3a451098482441e1618352a1d309041a850df848e0d62844c2c90e092f2612390e6978f094412991fc976702348ba4501883e4452099c1330a0222445f38bb30b4216a42d38bcb178e437c5e44bb3a11204cc280889117ce43a44a48bc1082e15f43a28bb3101628743b691058ad6152a874d2af1795065e3d38196a1bf1ca486f50e786da4692870c42516f1437e212861f09a20f748e0851ca1bb2de434791be91231c8c368875c8a0314042c190890b6a16b42d88be717962f244488861247a15f45d98744a11304cc5e9885724193f3e2b3911c962f132c2764501978e2c5c5f386cb0b062f9438785009e3f1b543294f078392079a5efc0f705392c5e42b813290930ea41ef46f790921bda4a4c57f239d21de36887230806104432948698da21c8c32b8653045e19da42cc4c909d9032612780c905391cde1e284ec85bb08bc104413390d21cdc8b1873710d20b74099807f178e) (ReplayFast.packedGroup 6 0xbdc8c2408f811a023c34f54718a1e51c2a3bc03903721ecc3da87930eee0024091521d8a66487419c54758c6a0f129d9c2292765513e01c944ea8e700e40aa83f9289d51c60b192ba890f03c48ba447b807e03e40414263811202e425d826f04c611ec243869ea8df2054410529d8b7a4a72149c37d26710a3e14782930d3d51b612b80aaa51310143289288a64b102c992546b8bf206faa34c1630a1e04faa33c77510020cca973c04d07e2190c3ba87cb03f5498601d814f00960ff4973451782aa048c930852c822f145c08b813ea8cb044c8e2546389160f7a40bc2150386076a1e5c48b2129001640b9223000a0f2aa30c093051e034aa2fc3ff0916212233fc1030cfd226e44d8e4a84f709d413d80fb016d517627e8d64a6ab038c9aa53d9812247a2535d3d914d5516e6be85ef1af54f1ea1e93c6a8af1a6ca2b544580a601541944de3a88a36946f182e51a69516606e8d1ea8af09ec97f8278a8ab1b8c6cb4b7f8c862dfaa29c65b18d12e7630e861f17322e743318b9aa887510471183f31c6d49c6a2192711b71514617292f6a89f488ca26c7970245512e07894498112033aa23d04b1a915076021803f04f54bfe30e862325fd32962c083c49947187430f8ca7194a328a5d1d41d17455116a228d3905be34baa22c2e105c636a2a21c22104363682a20c3fb07ee386aa1fc0e301d63402a09d41314e14c8e3c99322947328ec32e8a38a86750cc67d81811a7150ce0c19432a87b007c03380b6a8774f9c6c1543985f25052a1bce370bde38f2a1ac04d00923452a19c18719cd0aae37182aa9b7736ec6ef82171b9536ee112821b1b754fd620193f4a86350bc6cc8d9d0baa365aa17d42f1c62176471a542f8bde177471d542d9a8617bc6a0542b910620241a954298506349aa13c6e31bb550960c28d60a7cf187430f93e6a847052c0a88d5f2096350aa10c6050e814ffe3d3880aa7cf4f9c9ff941f8cc6199c53a541d8cb62e9aa0dcb9b0cba2e82a0cc0db2445505e4288532a0970574085812e88d311a482554158c3a188c9e954138c3a187c536865d14d53326a088cc10cce3322a08c65d0cc6330a3f4d15f0fd1503e01380b6a81b35bc6b482e31a55502e0748e2ea813013c0258d5aa80f009c09754058be2367aa01c6f90dfe187c31085230a4211f41f05401a8021cbc3988deca80337cc3998e3ca7ff187430f8a7d0cba29da9fbd3f70bde17a471c53f79c66179471853f3a7e64fda9fec61d0c4608d40f553fba7f6364a920c5852481464641b9190a7f717cc70d53f98be638da9fbcd970bda36629fac61f0c42142c1f142ab85060aaa9f9c5f10be638c2464c8c51192020a461c8c11186020a9f8c44d27df101c1e253ed8d6e1d029e4c04127914fae37c8701064d4fa66dc8d4905c637ca9f3c61d0c3e4f9653c8a810cb629fa9f1c40701fa114426053e1915620141a753df9c82367c0c293cb1b063524034905ca7bb4f7468281811a894f760c2818919cd4f6e9ed8d9b1a0a06046a293a51afd4f6e9ed8cef030a33b49d28ce6a7b706240c78d67274a34b29ecca6d0cb629ba9a3c0fd268d419e83382a8a7af38dc3728ddea7ab05bc0418237046609da9e9c23303d54f460a8821b26b1495e3a5925924ad4f3e6c58d8505c634b26b1ce2b1c7613f46b153cd8456082a9e5cd831c8206140c48d491a124f2608693c7811647a29e2c61d0c3e01fc03e8670a787218491e834ea783103c08184bea77f1de429653bd8d161a4414e53bb902e21429dcc6b30c714ede0b185130281206640c8850a76b08b4106531ba3464c6c09e53b3838a079a9d8c0fb22e94ebe167872b064d4eb60f591ab046a19529d5c2d504a20d629d4c165025d0b7632b82dd0ca54e9e31f82350c712cb625284a3165905ce0b992aca74b05a482e53a381f211829d0c0f308e910863818420a2531a74128825322514e7e262854ea51b1ca4946539d8c3e1ca49cb539b89e2115c277539986e61d0a9cbc4c90e09228630b88a0a257057c09f45518e0615442ab912b06c14e560b081428843158c2158420a4b71ddc92d539381160d729c1c5770e8d27b61b8920293d716ac28049e7a49a1f824e5c9f723be25244f686a513f24e0c1b191bd0d6e1abc4e589f30cce0dc44f5824106f2279c16181d50c5e4e46433915f06a51e3e0ea878f24d618ba9c7c8850f9d4e36441878e90db20bc436538b8b5e1d729c4c23503dd4e1e2be938586f21d129c1d3830d5e27cc38389f8a70727e438492d713cd4e06120834ca6ff1ad496b537d8482272a9bdc72b0e094de60e28208a2930e3c8a453778992150a9bad13d19914dce25b84c101ee12629b8c1010c0e06fa9b7c28703ed4db617181d6a6d7045c08a8704a59b02240789175016e4c04067841b0db64b3236ac6d505310816016802901e6057c067820502794da60b18513027d1196084812488bf1a2c34a845e88bb1194347845c86bf0b54128835ea6cf048419988010f314d9632181f8a6c71f140fb936184fe033a9afc03701ce1da29aec633089e0f129adc64d0a220f8a9acc0e3006e012c08487730f264d42997c23b02de4cba9abc6910d3a11829aac181015d4d4e20784c0a6a30604091525180c2017402c92510a59125e35893368923124424b42ab8eea1f9c155534f8cea4d3603e8542a697)) (q (ReplayFast.packedGroup 6 0xff47f1863726ba113c27181c10066026404b869e83830ea41f483c50c4a04647ee83fd1fc64d7431b81c91f72355c01481c10e0a073c34f8479109210b42ac8520838307041f486371aae19342aa928b03963eea227c3e9075204646ab84e91fba0ff47f1935d0c6e043402b8045088e1a7c04b8033039e0f0c27187050c9a19b208dc11b1fc60ff47ee844f09ca3f7a227c2cd1cc6046c7f183fd1fba113c08c81c91f72015c022805f00b601841f4818f234e3eb40b6860725121f1c260842f260a1e0c3ca8123024e003c1718fcd112646247e28fbb04ae1ef432f931503f23b4c13f8474a60b53340548ed3010a52ca944c05f00b60fa492687930246049c00582e3014e3f3412b88931f89469e08d8fe307fa3f7422783a9023251ec4d9cfe10c97068476984812129113e1d4811928f60946a798fe08237047c22781190752015c02283e91aae18dc08d935d0d3e025c019825102e918ce08182390579155602d806107d219341f0922908ce12047e28ed304ae0a0c0ec89b32605113e08c83a907d2111c23c809910924cb421684c90aaa13ba08dc3e90752046431b82cd1cc607247dc80451aae00b408d842f089a3f7c3198447089e1a7a31bc64b08fe0f82319c18f00ae017c02d94ed0f2e1e14a6680af1da6095c07b848128c23f1208dc11b023e0b34731811903923ee41d4805f00b60fa46ab83c50c4a4cac326935b09de48a47e287bd03023eb4302845982021302166c119011609ee07e948c823307241d48057008a0fa46ab8fdb07f20fec7ee8fe326b60b341e293330c663e6c08c84591cc6022c01981cf04f602ea22ccfdb07f23f741d483e907f63f8c9ad8d57059a4ccc7cd811909ca3f7c2748f2b078a18cc31281c91f72015c022805f00b6063c22c87bd00663f1404c8091012e08e49258ed30d3e3eb40d0864b1fc2142c54c445983824cbc98482e31f990b361d483e91fb60fe47ee83fb1fc64d6c0228d57059a112c22c9333078618dc9958f9a8c6f015c31b808d234d18de34f864b0cd90b367ed83f91fba13940e48fdf1cc63f6c1fd8fe307f23f747dc83e909d20f0c795818f059a118420d92891f76070c33b823b04723f347e282e3092f095c3c342cd885e0fec7f183f91fba017c02d83e9092e3f3417181270f2e1e1405782571f8a092611c867683930ea402b804507d2355c98282491fb60fe41fd8fdd1fc651d431a823526b64ccc27281c9263e4d0c9ab81e9083a1ae434f4249849211f4a778fe084930fa442491ad09921ca412494eb265a1482124c3e9109246b43948249075218dc02b80451aae111c1e194f51fc60ff47ee85352666072401982cd267e4c9aa7ac3a900ae011411a864b0d3e071c98f803284930fa41d48637260a355c01494f7109246b4a7a84c90e52092413c81030462520429c8fdd0a420ff4a758fe3088e192c34f4637889e18dc1e254f587d221248d684c90e5253e429094f50a6a0f0c99f81e8a9f353e41f4884909920ea4a75947b089a13baa7cc3e9109246b439484c91aae13a47ee85210e0a0ff4a7582f31fc60f0c9c454f79aae11fc23c869f012e3e6aa7ac3a928f63f84a77932d875251ec7f083e9265a53ce08080f71f5a53c60d08ed2a9df120476981ab1fa94c161d483e91aae53bc7ed80fd08a20f14a3a86371fc60ff47ee932d08fe11e40479304a9df0ea402b804507d2355c1fc83fb1fba3f8ca3a8635046a4d6c98f9333039207a40598032a9db063c0918f9b020e025c01954eb87d20ea4a3d94751fba0ff47f154e9820612ea923c18103123cac7ef84e71fba0fd42758fd68973121407b84b89033057c92343b790320edaa73c0f501294d26310861f0dfe1be428e916788020f8263ed16718fa167c64c51678b4a166c641429f80f64d2214bc29f0d2e0a5a8a4c6af0e913c7678e84fd1e2d1ebe8a487af1162459aa72c2cf21bd136626c855aa9c70b3c55354e181e64252a6fc4d10b72156aa6ec33b2341536e015802f09ae05d42b054d986ce0d3aa6bc0f929ab022c8ba510b9e3a444c235910aa653052499454d3a44614c642885308173114405c54d184aa07b2995c11b2655533e21c818f299b021ca6651458cda1ac63589144a9730a1ca5c54cd81b602a2a65c25522e953260e181f6a98f100c0415411a8224dd2a62c72f0a65530e2ff81bea983209c03154bf8b9606faa5ec7350a5d52ee24280f701a152e632181fca96f100c0b6850b0bfa150aa5ac2e3067152ce24080d084fb1e64400833884e709cc348827ca63f10140138021003200b431a91fd03d60b3498f8704a9631cac33954af82da11ea9bdc02d0412082c169937aa95b06e499187b29033206429654ab82de0d12a54c3cf28de0eea328c65104194ee60f393b903d5529e36f84aca94b115c05b54a381f202daa50c4f70285527e11d8082a93b132c2b052e38b824b8c2e1549b8d1e1262a4cd36b027d525e0b79188a92b1e4ca49c7b3037152461239202a91f022407880b6a91b114405b548b846a45faa44c4cb0ab9521e20686070a855216027933ca90700640108082a903005c00f8082a6474934991547fa6d651a21d5c3ab078951f644a88710c9151ee206847d0a160f7a3dec06104ae4c640ec87bd0f7e1e0c3cb80a70016048a9a9c235008a03f42289475004a020c2a09352a8f3) (q (ReplayFast.packedGroup 6 0x13148b291d6a55716cc95544d7885600ca214c4d70852156a494c1f512524c529a1c73d28554cce354861503aa08fc1b588850f9e4502919c1f524664cbe32e892c93d713444f5532d805200b40bb53278e7a105c441854b0d76160c3ae53258e721b3412183871106202442e83550dea153298fc2a5047e4e3c12e4e99814a0dac74c408d817602349c953198e3e07d491993158cb624b2989c2c329b14c3e1618365270118be3858809100e49ac3f5862f0e620b9a984c32f07394c1630b947ca6070544a3b521d82b64872000c04b000100461f78010889308e422443b787ea0eda973c21b25cd00160278004a5fb054c9b352f982b24bf22b8c59f0ae144762b6911ca523015c94848878d4a221a8b5c41722d50f0e1fe83c2a5ef086ca5c52f5a3e64dea3d7c5a70f5d4a2e0a59358a37708ec8dd528988224d3a923c6b525f120362d0880c8cf708a433d47b1858a1ec2132c3fd04c910b60a9842c9033014c40c51b381ca51b28d6c42929b5469e10a9450a3270564a11518d807e4f1a8c5c15126a146060b29370a2ff086c9b25095843e4db20cac58303291a0e2d08682889f08d42274637880a18da7f0c40f24513f7e0b694869fb7102ca3a4651845e19427ecc21525ed3f5e346945691431b1c4504fc588224d6a7d6c401262526ce06d9302917f08c497a48898e7a222243fc04110fd121e044848690d308a49bc484987fe212242fc1c523651ff61ff91ac8f7b010c8c947b184820e0c1a641af8b3e06ba3c5c23710bd1e1e1fc80ed0ed11e0607e80bc8d6320f442844e389c61c1233fd3bb0a59004602784fd0003004400280010f4604e2326c04b029e1dda325c1c303b118ce912857b0b89155607b84852129125e347849488ff1b6c249444f8c6a07aa1e1c22704fb056c3bb426582b61cd4299426381f65352128c0f508e9025e13180971fae0fcc7ed83f51fba09443038fad0bf63f8407b94f084c7025c7eb83f31fb60fd47ee82510c0e3eb42fd8fe11f360fac3258fd884a3025c7eb83eb1fb2015c1fa8fdd07ee3f8c1f98fdb00b60fa413282631cc60944795804109ce05a47ef854308760f0c7e2827d010612fc117846709023eec7698283010e53343c580c684fb025c7eb83eb1fb20fd47ee83e904a23cac0b485430a163f841f994f31fb5094604b8fd707d63f641fa8fdd07ee3f8c1f98fdb07d209f40218235089e150c8bf850b04a1113e04b8fd707ea3f740b68fad00ee3e6c1f58fd907e63f6c1f4864b23023f8213ec2631cc6099404b8fd707ea3f741fb8fe307e63f6c1f48fb904fa01f40b78fcd05c611247e2825726321e1a224d34b0d6219da13ec0971fae0fd47ee83eb1fb20fdc7f183f31fb60fa42a1827d1f8a0f0e9e083dd245109f61318e6304ca025c7eb83f51fba0fdc7f1805f00b6095c3de93190f0e189417193371f99098e1328f9b012e3f5c1f58fd907ee3f8c1f98fdb00be01841f48d57007e022c07e83c3230245fc11a823b045e08e47dc8fcd1f76070c1318f2b085a1e5c3df94cb26d9098e07e808b021a4c348ba912504c609f2216c2e3024d0f0e04b8fd707e63f6c1fa8fdd07ee3f8c0b7816d07864f041d243c3812e3f5c1f98fdb1f360fd47ee816d1f5a03f41f58fd908fa26ca132cf9b012e3f5c1fa8fdd07e63f6c132816902da3cac7d69247030a398c1668fde84cb0f0c7cd80971fae0fd47ee83eb1fb20fdc7f183f31fb60fa46ab8543085a11fc1ee82651cc6491c0df8fac84cb022c986917508aa09948a2442d87d2025c7eb83f31fb60f0c25f427d811645d4224827c8787025c7eb83f31fb6040407e8fad248e398a19cc78103710b3607e8453261909f68c6817c839305b40df41c190d219b204bcf9b012e3f641f78fdd038213a479541c1812e3f641f68fdb07de3f740e086071f5a18047ef85cb07e23f8c02f805b07d206140e48fb926a6398ca49863500be1e4c13e825527120b6c093427da49a08d431a805f00b60fa499180af05b610bc0f5803128e9072604b8fd907da3f6c1f78fdd0382181c0e483a084c71a2c34b82748393025c7ec83ed1fb6072422880fd07de3f743038fad0bf63f841f48d5704c653c20e4c0971fb20fb47ed83ef1fba18047ef86071f5a06142e5805f00b6398c0e4825529260fc47f183ef1fba017c02d8061249a1eec99180a705c600347e681d90c4a4cda0e4c0971fb20fb47ed83f11fc60fbc7ee86011fbe181c7d681850392040c2fd85cb008a017c02d806107d218cc13f92a503721ec43da87c50ffa09f48c58f151f7619040e181f884fb074408f805f00c23f3418282e31416281c3af83388393398c0e880971fb20fb47ed83ef1fba181c7d685cb07e23f8c02f805b1f8a09cc12b81b9117e1ecc1d2924d02de08ec0539227010e03dc76941c1812e3f641f88fe307da3f6c1f78fdd09d213947958fdf03823ee40e48079047608bc11c8fcd1f763f1417181c304fa4c3c731427d831e125a0e4c0971fb20fbc7ee84e91e5613947ef81c11f72072431283c3012e3f641f68fdb00be016c1f493e32696398c7e2818f0f79073e13e8126839700941e241c987d2025c7ec83f10cee3f8a0e0c0971fb20fc47f1811b846a4c9204bc0971f3502e607e80b8823308e433f409782320ea402b804507d2355c1668e6302363cac08684e91fba) (ReplayFast.packedGroup 6 0x5236357948c8af315e4a6f553387020b9a9ffd1ef27fe4472a98c80322811d261bc8748a5d309041b492e8aa5f01dc25d519b8e4a1c14293919b02c64dac09e5279858a49e2a80cae306fa2e323a3c68f0e8d51b61d483c4a7c31e5499449e793ce0aa2445c4ed09de0f04445538189de13cc29f83c4a68707142274c39878a13ca5c4c69508c50b9e38382c506620754987836505ce201a5c0c4a3094a30e25b8c4a516d52a5620484f2911704b404147b18b421d4a341c6830a950ba68a982e90ebe1d845b88a6f06d22baa1a7c34f152e0d9c4f0434f86ca0da450342e98ebe1d841748a9517024b5c8a986b523be2bac6568a6f18b21ec4445834e97031d7c3b08b8116e2454c5754b8185d245a43af8761058a1ec45b88b932a5a330a5b8c2e923bd2a56174843291631ff42914681a47a22c4405876d098a16643a986810a9d28063fe84f08e9b198c450434f8ad6105c3a686f10a990ba63af876106c60dec1bc82e90dce1c1c3848a010aee15f41a74a01a17e2e6a174c37b0ebe1d841b18b8127020ba43788cad15d629bc3d88837101631643b6856b0e9b090439e84170d5a54ba1a7c2c514022a545c4883704821ec45b8880b0ad6105c356876d0e9a4d0a174d3810de2130c1bc875f06c60e0c162946d066220dc2be91bd217e1a849f08ae3098a2b5c1a78535100e13bc3f582e8a7c31d7c1c1873d04821ec4a80880b196629dc9f08c60aa5f1d349ab546d8e7a281c54b8b8d106e46f412087b116ee1a8440593e18ad6105c9ab876d0e9b1d342a553818ebe1d841c18715058a4f846568a6f106e4e0462c53e18e2a0d8c16283830cf20de43af93e1106e15f485f946d15c627849c08ac8a8db1d7c1c187b12a02202c6598a7718c21db48a353e1940e2e3441b8b772703508c8a3c56b27012e061bd875f0ec20d8c162837928da130c37895310ebe0d8c38a82c50ae6451c85f8b8127c254ba5c0c73d152e2e0441b82410f621b2c5bb93c7101151b61bc875f0ec20d8c162946d2a632bac5c987b12a5a15dc85f8cc2a8db0d8c16283830e2a51b445583790ae646fc85f868f086254cc8b1875f07061c54a979530aa671b2c3a9858316f154be3af82c515a254bc6465531970a168c5c0552f8f6254b60ea86ab0c5d54ae3af8ae28b471b2c2d18752aa5309ac1d24197832e202a135c07900ee0d12130c26104d61a7a953c2a5254d549e0ae8140aa4b0314963431386620c4aa91c24306d20294152834d100644eaa82d50519614e3e2dd8425271e532a173c7eb05cd548611b9196aa3f01dc15e551d87b20eca0b8c2d702e20d6aa8dc16b037d54661b487b0848b0acc122551783ea201c3f98310a43700b40ba492d9112493c496508f826e166c90d908f0a91545639e8241278f10549e3539983ea191a8d2c6950eb50dce1b991a50d224e62a89c75f14e54a1635182a525aa1f4e3e99284a9a71cb4a6955118116528aa87c37922d10bae0ea92d510d60baa9f0c6cb071216a49f087528fd30b0c12081d506a61fa4175550d87124c3aa85c4d125e554263559500aa0f18bc1a955058ebe32b2a81c69d053954061618365261e0754317478f8e1e1ce430a86670f1d219e8af8866a9ff0b1c19d8324910b1b3c20a8884a8a31064a2854fd8e4e135e3ab87590dae1702214c42909ae156a660c6671981537e20f94dea3eb1a8c441463b83ce47d431d54fb81e60342a7cc22b0579110e1c2844296fb2df45b8535185a24d421bec6b706fa1d0a5becb93093e2df2a7bc7250e0953d602180410605475e0ae91d6a9e70f7439486d305b932562d38c94a8db1cf4402946ca9e308a410554ef9116153aa76c70f0d7e2032a75d4eb0b52168463f54eb9962167c64540ab810e036c05552078db2481aa6dc72529a716e43ac54cb8b76487aa36d46d112941ce7868fe9033241caa5cc18d1cd92be6579865d15f1523602280430c7d151e2c18546a90f1c9428e547d883e1182174c11f05d1135609d84d5023951ee3ca883aa8ef1a64382547587fa534aa36c6850de60d32a30d25d2999515e1fa94d2a8a31b3c441540f80aa015c32b481183ea2232323c6bd0cc61c4432343b9907620441dc536d80ee503a2afc4250b5a157a16cc02f00620b629a8c2d30065449e99d9351224d217e03f807d0ced0916122936d259e217c13a542b903a1deaa11c73d10b6218444b923d0d0a0d522b8c57111414f8e021803f04e541ae015802f02e93dfe204860a883712bc20d846084bb0294356825c9d5f3dfc757818120d54f1e3568882a77706340c7906a9d933bd47d881a7212139867918f59034e3b22723ce931c8e069c73053938832153a768c1a11da14e3e37d8562a703105c2a6537b81f602f25e7c68b0d2a116a5a0cbcf29c62d029bcc40b0ced47ae80e8f3b030a3fea7c1c02b23d53a2e0318841094d39567c18e8b030a062472a537182c604fa66ac66319a9026604c808b08c14db613c948f052d4b3e13c948f259d4d9e052931ea6cb466c8e28526a6bb00ac068463b8cea18ea9add3a70cea18e28fad3590102102c0f3863aa2771a9c12e4649879215c43245129a3ea18ec89d863e884344a42108360a6b318fc9d381e6a6af105c3448883247a21747c85353811602ea9a8c23b080a19da9a7c7dd0fe94c5612691a4a3af042c09f5165858a))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc3ac489787024952417d46f079d1f5e13583a28ddf033c23a92ac8cfb1b5c24c443f91223374952875b0eb2470c5a786bb0dae1c343928be51922329c0fa86ef10e221e4402876f0fee0c448918c2e86230dfc16291d924f20c4415183632611096e671825b0eb10d46653929d1921096e2c185b30b5e0ebc6538cbb192213149c941d18cfa0742129c25318420e240e8c43f195e45c46678c5b087e32bc3eb8aed03a22e542bb938483a329c4052825318420da4120825b105e4c3c40487d52276450437281d103aa3314357863f217e0ed42b283508faf10fc3d78cae8f6310041f147af8d6e46fa38ec7190b4e1d4a377c71d23a1158ea3b85628cfb094c6108389133d151e38f938a887f29c4aab8417087e334c2b5867c888b0d9c883443f84b61db42a386b518b610fc2228c9c887f10fc2a386b518b6105c3578cc50c2a094c61086b715da0904667825b0eda1b04a8a88090b3e153c37a928d06a9111626284448dd318548fa428b84860a2c93991308a8f151c8a98aec8a8f1ba41298c2104824b5c5ca82c306ca1bbc2a387b119121ebc40383528f63096c3b6859f25a21d023d7c25318421cf436b929d193a131444b870d0ead1bbe20b95568a8f096c3b686150c2e1bc46628ccb217e22442b285468dd3096c3b686e9106e111462d467d84b61db42d0854a888b451c538443fa53a32221a8c4450cfa10fa1a6c61f0c3a19ca1a4c8570415096e1298c2104b60d241c48cd284b729c41a48cd30fae202c1298c2104b60df41a68aed2a322f5212dca7104b6202c1298c2129b22e521a6c25318420de4163833b06fa4dfc17e8aed25d2316a1a4ca7104b6202c1298c2106a22e541be8aed04820da41a4834c86a3202c1298c2126260d26129928d1841096e1298c21057e0b0c1628b9517aa096c1a486ef19a60d2e1be872706f20ceca7f82fd22d21ef212dc351115e2bb41298c2106961ebc1618b95058a2f5415f87d710160de419d82fd03a2096c15187b0915f094c61082c306fa2e523d7c25318420b0c5ca8ccf0d4e0df4576435184a630841628bd50dde334c405922b168e090c1a846ef84a630841618b950dde333c45786bf0ea6160c96b87af0d1e2de4657499fa51a334a3d8c253184244d46168bd48f5f1bbc3d8435f820206fa144c37f24f207d4939828884a71ebc1b892b304a62e543d7837124162d1c8ff8bd5199607d41af82112aa60dd4576899f216d268611d83448d2f08d40f4425384a633143d7837106be554c1ba8aed06b60d7437e82c90d2e4eb45ca81d5213e267e1b58a7084a71ebc1b891ff24160dd44d0899f06b60b241af835b06ba1bf416b86910d2e094c9ac82dd075200ca751c0ff05791ebe1b8940b195e1ebc901869127051ebe1b8929f27561ebc5ea8a712aa60dd457689a118b64d4c0528ead06d62e54873916d168e332c1088ea28f5f2f548918cd3281632bc5389553193a48142d381371fd6154c7f48ccf0d7e1ebc0d9818b031206147ea8e651e5a0db4aa29185074555662c190c8a817502c8918cd29d4707d4751540b8b42502aaabc83718b5502ea058a70aaab075484f540baaa60dc441b8c5b0ad6105c2a5876d115e1d0c66786910d7e27b4a058752a3a31b1c8e85553a246334caa98391168d554e8918cd306e2538c1c78bd4aaa31b5c2dd875aa8a3022c019540b8e362f52968c5650a96105c2c08c5aa51b0e141c08b4724562f52908c04300820c028b6c2c929ea4a323aac73d0ea9228632e88a08eab167c20c9451101221748b692d08943164c1c284190f561284404885d0ea945b637a854e894306dc06286cf08320e14121873d0c2a1f7441a945124220a2c14681af0d46085c250940a8f5710648b687ab23da20143aac54f0dea1d52908c6152421320e2c98c82a4231aac908522182ae06e49108332aa9f2c641c18b28a8a3090ca28554d8b16166c64e5423a846153aa4fc58b20114abe3df87fe985b0cec1ce4c2ba2de2d3a37bc73d058a04dc39086f68407195c32982dd040619da614c36d06b530761c78bb4982b1b5c2474c0b88060f8a514ca29185630725ffc72d0a452fd61da84ec956f103ca4f4a298afa46f441b868b0d6e2fd45ff92af182a2adc61685a1182a28a40bc856b20a52ade60a8c2923ee302c2cd84c5156e2fd451480a5182a05e42b5916b1cfe1b949bd901c97ff160c8de86b7156e20dc5fa8c292a9a30b42d992150b6a302c60a8bff098a127c514916b8ad61ab4052916a985730ac3b28c28aa9b30a43af8c2aaa97103c8125549906a11daaa3c409008a014407a878aaa8b09b4131460b8ade5224305954382ca41728f5c0bb017a4d4c9bd92f1004e01dc09791ea9d0f3a1c0c78f4eaa83009c03b812eaa7f1cec44784c520f954f61b59090857713142cb82baa58315a42c392c0899b13d426683c4aa770424a275517882e220a9ddc1812775491e34c92468b471c642d152d58d564b521bac3750a054e6603c8676a4ef105c2b38440a1231aac96a81d524ed3d6632e8cd89d270d9c1b48a9a9cb7396c8488f59031e3a4a927d279249e4e629c5c2c52a2e49e290ac5730e8216bc345868f242a4e2aa9cc68b23ed54de3ad95358d161d0a9bec24326f91a1642d8861112e48f434283528a0316bc280552f80fe54baa6fc38121e52e6e331865d1735) (ReplayFast.packedGroup 6 0x1874600837903da36e454d82010d261a6c6ef82a504ae2c3468484870539329e100861d0d1a187c19d866d190e329c5d5874322a62a6ca0a8db907264f5c6ef876504ae2e5c68489490f01329e1008c870c3e1874336833b18020e4c9eb9153072a367ca0a8db90c3a1a343a08ca71a9232ec0c08d83059a342265dc9e503aa29ea657c6230c4206046c18d090116044c01f803286ef0ddc0f44c8f8d7a1b046474ca7a8f2360a64ec0f10105326ea138e40992308bc8f94c898c3a187c03d9320990f187c64386670cb63382643c61d0c3e335466d4c6b8df21c04148832484cf1874311826718b708c40f44c3b9b3e51546c44c2f83aa2c02616c6ff185710242774be58016462a100c61f0c3a19b430e8cd90c3e337c100833b02e650545d4865d1b7207544e0d153160126f623380d48403080430e8cd9138626fc30f8cdf0df21c0419381730cba367c70b819f1a4e360c29dc11327b109d611583a28403187466c89c3137e187c66f86f90d361c040d9827518020e5c193832502be30a40b9865d280237cc70b853b128e01e41008b5117ca11d41b083851861251e349869b128e47ca29dc3970c3e337c30e8cd90cba377c11189bd138202041f4840d23e638dc13f80ed03e6054c6a491d70a7643f2614c61d0c3e19b2610c4110ce13006346874284eb187466c861f19be1a6c346833b0cda05cca0a8ba90cba36e46cf81d5072a0e6413a8b0097cb349c70b82851bbd2f5630e861f26412e9ea148dca974b103425f4b95847e4a125c3c40f06992e0e5c185f30be244425c1d08b0bda42125bcc4c90a6a3c625a7cbab173e19745d24b478ec605ca58cc40d24711f463e887d8892f1a2c24b4aff89924bca568d351229d10a60bc8175099600a4214467d8d16526a268c72509a22bb2212c4250cf91b463688723281d29c6201840d091d27b62da92a493d7010ca45460b845a082221fc125001e076a210c42113da10fc305847915a1182e21f89ea88f30dc4907443f887e29c42c18cd10b264384649443f887e160c87085950b52321a21fc4d10b0615bc8b18b870a6a1a6423c82c9273a542c21f4479970e1a6434e868f0a6a15bc30584d108f12bb602980570a4d25ee4be897b00652b462d38595193527ae4f58ca895031bf49b2443f89de13b44dc843e88f311e427749eb8b1e169466891631925182e2b7948888f314d44f5904b20ba182c28f807708f127b62108c3113da169c60649ed93da29c62b990ff08610b4639682d10e0927b621092db186114063b08172884327b4a6d85830842164c2d28c9b234a2e1a210c4212ab2163c63c44218842160c8648c868843160caac897d12f631e45268421254a470c3ac91c9167204cc90286fb06de0e2c09b850126a62b4473280a5187527b64f694db181927b62c185a521923002147c28f012911e6200919d097611e434f49b982164ae24cfc057298d22ae07995288e9f0e3c1c88b188aa3162c2ca8cbe88570b2461441738e9e30bc0b88c6b06e24a7a0b8c17115fe10bc3a78c2f06a232ec4dd89b902e610ac2109353150202943a78c2f11562a041b891231d62338c1b58391174e4c545a7442b82e62a042d1874f185e0d4465d8195036a10ac2dd899e885705c457f8a81014a168c2b6842f0b96324425b849d1d724bc4842417395021d3c61789b906a232ec4dd81730aa205c421789ed26a602ec21581950ac127b60b88aff014a168c2b6874f185e05cc0ca8eb282e705c457f842f0e9e30bc1a88cbb137626e421088ab26a647c45404171885e1d3c61783511976168c4558bc913da2f94540836f02e605c40da8a712672065483a90eb29464ea475a818d1f0929c63a78c2f21be1bf41c7838b1856338a4f6c74f29ca30ba455c3511976168c2ca858f0b26338c6538c910e4a532a0cbc369014a065c538474f86a232ec2bb91bf106e42fc3a286b718d6335c1b1837915fe2a045d3824103aa54c45bc45ad8ee24d3c1464585844646a21a8c74f224630bc1a885ad10c248f44558aec86a31d3c2d185870b0a0d423a7c9ed185e168c67185890b5a218491e8aed0e9e2d1c5bcc36306f60de457f9109174d2d1e540873b22d2335c30a915315fe0da412086ab06a64d5c1618c6b26fe2e9a576ca8114e22bfc1be9313174d29c61b490e893db2a044cf837122d2335c9d5837306ea2e9c57f81ed06d655524cfcce3133e2d3c1c6915717c9267e671837129c60e3c5f245ad8b462a042b4854b082e16b2455c381070a2d3c9158be48b4707442d19387174d19261b6929b23fe480c086930a8b47074454091bd0d6e2bfc2d191e1185d10fe3fe851e84b7105c882424d99c607441268cbb04b610fc42b8be50b0616cc2da8cdd2586329c64886c7026e192445581f5169d22ae1268cbb098a4a9442b85b519ba324420c83c91706153a144c6c905111a0638c86808b5b20dc63545a3906e31ac120836905860d4c40487d50afa450485f81d519ad0a4e12083690e76451c35686f126ad09362b7921519c60a4c1c8838f07122d3c5f28c2f049a27b2149d0dd242a338c2c185ab194e1c642d68c910d962a042d188ab100a0a4c9098c2e852745849898aff05262e9a12dc74b0e4e096c42e8835133e329c1d78c9124561d643ab8857169e160c2d786bb19ba32ec1e480c5083211da4cfc727115f)) (q (ReplayFast.packedGroup 6 0xd663ab820083fb37043e387b30d361c0430f86210ea238841cc83931b2637e41ac8151030649cc1c18eb51f5a07f471143839c3603ac87441fd9c32190c0fe838314510cde6e086f90d264bec708833718012e1e7108e110df21a4c5f143379c220c1c3e3861d0c3e0cdc02e815102aa364c70e94b728d238640138b871c4610448124b87a5ee190c68d81fd01e64d8219bce11060e1f1c01c861d0c46469493983371c4649e49618b87038636b402193211a36037c06d9308a643014c98ac53b1aed2e1e9b781fb03ee346c321827f01aa122c70c4337a34a38440b08053060e01343e3823b170e36b40e1936f03ee346c13f8281019e374c00b8089290233f41f483370ee52e1e11d861d0c46010c0418b8707d2386c3b980e701da4c2667e88bf1ba549ce30e862300b2085410b821b1b5a374c7118267117e3ad49398cfca34b187430f807b2612086c8d2530981b201ec026861d0c3e1dcc93c91a4a5f71be4380832ca5e70524084813909ee1be4380861f00fe05bc9488e1d266a3862974c4f70c3e188427d84ff1c3a302c70c52db846e187c311820d23e60c641488e111ab24b460d28d1aa587013410d8772a55b01340258dc106323562939cdf9031a1ecc87491f58732364a6d0c61d0466187c1f48da1234b409471150e983664fec0dc4da1a1d251041f88103133e3862001cd3d060e47646e087010c3e0cbc001923903ea36b418082e3140907c69398da1065e07c437c870118520c94711861d0c3e2f845558bda866f039c06d8e1b1a36014408c432981ce386a001c219009a187431191f5065249cc6d092ad066e364c8d283350ff21ffc3e281f70006070c9118dad117e33f406d8d1b00a24ae68d48d76866f47d493992ad1b420ca410c804d0c3a188c19b87f90ffe1f140fb80030386488c6d680e3117e33f2956c68d02b63874273874086530cbc0f8861d0c3e36849468d5906520c349568e2317b6197c5f052ad87d23ab2946c3e924f23ab471151f5865e48e493991f4a50b1974711527987d243a41f89275995e3862939c3091c2148e6380826705fe4bfa8facd3d02a608646d681c305c607dc3e291f18ff20cca8e8cda10669469616d92ff1b5a0b7c8cec3971bf136866d0914f9d5a10443998e1c9fb302249d84da18e62388a662c0890169330e273914e990f4a4470c4c2784b23f62600ce2117c71d743a88200973f1a4c34d829d19212c365868173169f1d846614b0d8ebe1d8c6624afd845e2e1a555c65d0cb605ca49ec6e102e50d860cc8d0e840330a430e919d15560d8449e91f11802080430f838107162cac5b48a29247247d432d8c30927b0e046134361a3e22aac8ce8c010d361c0430e862306b20dbc0f68c2906c22e7c64391f486c34674555838b0d361c041b0835906de47c460082010d26187430f8afd061636848e8893d161a2d3c5f18d6523b214ec14e4da195564674184830b07161a6c38083610c4647c430e835906de07b41008331138a27245a98b0303aa353c6d089b90a7647648d24afd8c4647c430e81ed1802187c6d28df3169e075457e525580a2015415052398d261a6c30f917325fe0a628f8cc291802467430f8623040247c41088aab190e2f8a8f8cc0104021a4c34d87010c3e48e414c917306020804349919d0d360a6489d8aab1802321c6f9830b23e148e660082010d261a6c38091d905660a8462d80510602321c61491a91b0547d66f993e90616412c6b24be39be60c246e54aab840218745ee915315561aac5f1923905461a343a192d706c60dc48fa8b5d176e4b54120927497c7080430f8be30c3a2f7432e8be8a473080430f8be30c3a2f745f4865d18020e8c5f3866d0eca4f5ca00860717ad47d6100861d17ba454c1bc8aab03aa2d728cec61d0c3e321c8ce51f1937235928ecc61f0c4608ac10651d1a42224ea8d4c0410c461884048810d0065469660082010d261a6c30f829b22e644ec64393e8a33b19b470b516d830233c289dc61f0c4608bc1064d519aa235943218d5a9b7f4f2403394d49803300434692d7237a20dca0a820121c245b46df8395185244ec0b78c8704d60d146cf808109824fe289dc20121c230a43468c871b9630041c9839522da377c89d8e17050246f45a4516d8d261a6c1c98298a29f17c470e513ba80a38f2898d0ff1c4943ae8758d949eb3119c3fe4c87990e187430f81731eb2337a888d11107fa0fec7185111a5f638f2883c3f107de38f2882c61d0c424fc287fce370c863712875cd870c86367a874c3f707fa3872870c61f0c464ed2845c61f0c420f8c2db83e0a0eb1a348de4c2f99b230bc5d44eb58c3a187caa54dbf84021c0430e861f199a331c5a48bd7172e07d46df8da106fe075461190df15dd219e96a8867261d3ace6b38eb1830234aa756c23906992bf630e861f15fa2bda62dc61d0c46316a732ccfd0872386a671c0a522a9337630e861f04763372670d39b07893376205867299af33bc6c482571b0933560f482f504f1334e6b48d6d04ae33b22e8c5d129d5333e10f82231b45332e22883c4997738a42f48e24995f187c310851307c52bf6581865d15f9329e2bd83c4840308046438ca7185232bc16d86f90e02187419383252356412c9f44caf9852329ca2286f90e0230041bc8a0b19760e5c6cf8327195e511a65dc62322a6) (ReplayFast.packedGroup 6 0x3040f88dc1045608340078e1127d6197c0af8e1b03fa06fa060c0090006364c6bb81832a8a37e2007c00f0026379c08f92391b5a0b8c00481530072187c311822b041a0c1c9f5928d24461ffc8e8400f809a012421840098026379c08f8223043e374c91c8dac8007030470d80131bce054c0018d590212003c67e81d702421e5c00487bf01da0ca46e98dc127d647620ebc0131bce187431182db05c60b846d68df904e207b2007c0031ab2042402580c11c36004c6f38153023e00e430e862301ce002409082db05c636b491c93fd03da374c711944304aa1b8c71740098212012c70d80131bce054c01c861f0c421e443cb879d24460fa4a2183ed1c320f8c27b8139060e0c3489d8dc08007030470d80131bce054c08f80390e02187c0298259055e1ffc3cb865f0012346c02487730f760aac6d6830105c604846bb8107001e075c0ed867119fa095c6e98a0500060cd48a792848ce3188c310803f28a10aae0608e1b0cbe00e412c80131bce054c0048d1b00921dcc92682af0f2e014c08f86930d3618743118621008648e46e982ab05b60484083800b006635dc0458cfd014e095434b87bd1c46370414d86e3050627da155c013023e48e46e980491bce054c01c861d0c4646ac9fe81ed1b82388c12a82aa8013014c0048dad00864c52004c2af0f2e19c46e980c11c36197c12c80530026379c0a9803905c604846bb8009001e14ec3b9803f0f7633f412b81d68ce3014c0098de702a6047c91c8dad05c604846bb81070a7601c41288c6b0279197e0098de701b203b407080e71ba6346c67e81f10112370414880ce855f030470d87bf055e03b407083291ba610c668d8dc106ef08ac14891f2855f00e40608e1b04b2004c6f38153244601346e080090026379c30e82af235636b417188c6855f047c380861f05b60c0497e830722e509661f483f907da49d470e40c19aee004c6f380c105b60b8c6d693fd170d0306009811f0e020abc67e80c11b5a0c041bb8df91fae09644e643778026047c38080c106020abc3388d93072e36b467e869b0d1a374c13b8257139903063388d93055e33f460080131bce0ddc0a980390c3a187c31180c127fa07b48d58e2304aa3704991804d0ee6281432f8a028183030468d80130e02047c17f86711b261a642188da11ab110c6080815f022606fc895836d0c0a10c40bc40c180261c0408f82ff0086379c0a980510aaa024429d91e91c42356408392e902421e443ce80c1027130060098de701ca036c6e98d1b03e237045f1c29127410abe08f86ff055d19c65f18e1086ef187430f8213044e388c2078670855f0b3427940c18c3a187c311830722e637041868d59022604f403e83768027004c75a82af1b2603045c34be38346067c71085551a352e1e9f38e228f3f0894a4242af80260404708951b03fb1be434985ff180103066bb80130302061467e82cd1c3d004e00987bb0072386c0fe80c11b820ca43cf8dd3170e364c0a88e11042e01343bb87e305020aba5c3c68d072a1d0a4dec18f1aee4c3467e479f8f3e47d2410c5f9170d1e7e3cf8d1b033e38423cfc0130f7603046e083290f2601444108dad0732364c0a8879f007e02248f48107198a37e4172818302411e7e0608dc100261eec19488211b5a33f43cf83931bf120860288237002618743118043282a07a445f82f505b6095467e8df9031a4c8c0a48d770a7635623cfc259234d0ca670d861d0c4603b407080e71ba6346c67e8cc5117e3f646fc8dad04aa469a060c1fd1c3608b48f980c101da03846e982911a3507f61f48be28183030487083191ab2052411691f304fe4ab401c87770fc64b6c1578dd2818308b48f990e11c220c646ac80c11ba60a4496840c18c3a187c112866d1c45004e08f86930dfe1a6c3cf801321c208b418c92db060e47cc6ac8e1125e60a740d4819b1c42364c079946b09e5004e01c8dc1009a07f46ac814924e6321c3b9801321d2386a009c0131b8207f46ac814924e600e40268c870ee603048128cfd01ca038c19440c184fe0364410840d0802103c70e8e191c4613f432180c107a226f468d40139b8207f46ac814924e600e40268c870ee643a40098e1aa1d303b40758329a3ea374a009c32919fa07f46438d591b821f1c4109025081a10042078e1d1c32388c27e917f0c86004c1e750259b8207f46ac879f0df21c0430f90e91c3a500c9488e19204a4cd2874cdc103fa35643cf811f0dfe43a49748e210bf64d1c27950e98212052409c9025861e3842643cd590c3e18841f48be31d6a388c1f88e1907c211f42408e21034e346a194cdc103fa35640a49273009a00e437c87010c3e4094194807f02de05ac70e8d9301c61dcc5f183ef2806321a812c07b01b21dcc5f180f70202346c0cc8d9297c7187430f8be2865307f46ac86930d360ca46d08d1b053211d46bb432983fa35641948d1b1b43069470843299c2237040fe8d59029249cc02687c700720c3c0fb81c3035236b46bb8e21008636842aa83290ee507f60fe8e1097c74094a2141fd83fa1f841c882008fc31be419bc6930ead07f66e087e103fa374c10b83371c360abe07686e5055d0cde6e0869302c20cdc37c861d0c3e1d5c10087511c422f8caa58e2297c749e43e388210c423eb470c864322fe004c1c1d4a1079d07f637c869303fa))) (q (q (ReplayFast.packedGroup 6 0x124c0b2905d0c3e188c10685a30962112467f8e29032637f22d1c61f1c72340c7188dc71c7a10e436f8c668893059482e80bf0962171c2248d090b4633a2224c1930891171e7208d610b471cbc27e8ca28963187c311820d05b61a4ca3c82fb072e500493890af243a1d3c6f244499c0e38046ab843908d613f461a443182ca417437c86930dfe05e43ab86490b920cae4dc8522825b000408684eb09d2012405f86930d321bfc30e861f0c4238ec71f8d9d0ab638d424a85e107f203843fe8e2b08d604b41e2918d0816341c72180370872064c2538e0b107651e41e18df0825b059482e810d0d321a3423080991b7e2f240be400189d613a4024861d0c3e188420383c5085e114400087fd025a38ec71f8d071b3a38ac01b808701b6064c0b283ef1c164174a3c82fb1be236dc0ad821f0eee1e0c8d983971bb904b621780490df21bfc195833d025a36646778d9b1b2a13dc2918037010e036c0c983ef2096363c17d94791b0a362c10f815b0eee018c3c18855236614bc6c487352782367a195c0490c3a187c2e585ff1b3233bc6cd8d95006e036c0c983ef1b1e51e46c5815b0e6619b42998d9f10a2089c911412d80921874311833d1b3233bc6cd8d95010e036c0c983ef1b1e51e46c5815b086201f40ae812d03d635346c284fd06560d3442894bd1b3d10c619e94791b16056c1f7803720ba4aec17d8d4d1b0a13f410f832b0eee21443c1852f23661cd46c484491b3d0cf60b2835e800318743108407078a114427584e9008a119c25784b1086211f419e82ab1b3233bc6cd8d95006e021c06d81931b1e51e46c5800102ba4f146a68d9f09fa1cd46514001a8f2362c0ad83ef0092187c311905d25760bec6a68d8509fa087c3bb80010f1a0c1c18680c71b0e09fc108433d88ce043402486f90dfe075c29185bd23d205740df904b040204f404294811b3233bc6ca833d042600dc06d83ef1b16056c3bb8d910f1a49a2218c2ab1b3909de00184eb0c3a188413b8d9b0b4605940808407078a10c425781be8863101c0808431097d168e2c1869909d602fc349861f092a1ff419a84e90dfe160c37c861f0ffa147408680450c3a1a343108e391c5213e463a8c7712e247a404c83c5081639041a8c65d18f509de2c180030df21a4c34c86ff0aca156c13b93c90116015c576827b091e0cd43ae897112e6166410042778b06159400184e906a209dc30684318d1a508213bc4e90862101c30e8621078a160c2748049017e011437c86930d321bfc34d868d0c3e12642588057153213dc290815d2096020c10981bf1b3233bc2e6803701b6064c6c7947905f6362c0ad93bf07fa367c08c8b9f1b1209dc66b829b1b0e0a0c54544318b061a6437f85650ab604349a484630b9a10c49d48d9888c7160c37c869324ae116e3ae820088631594346874886a3160c34c86ff0aca156c00184e9017e1a4c346861f092a11843fe833506a210c42e685cf1c6110c661b856b18fd0d462c185650c110cd6236846f1c49000e34691bd00050ca639786df0b45075e37c86ff00a6015c2914009a4c2505a001c00900a2000c95c8d3c80130ca46c98d1b03ae00240018d3d066a16dc8eb835087ab10342a143358fc200242e383291b260cd41a8c1991ab10cd60eb80090dfe143c27685531aed0ca63f081d70012000c69e86930d32187430f8165065206fc87e91cb01fe0404079908b0ce6374c70d8d1b0926386471186e308d60abc89e8aab19190ca63f081d1168e08020ebc7e10c3a187c10081d70cda388c3b082af8c3a187c66442598c3a187c51c41fd8bd2062451b41d78402075c0e8876306a1075e34681fd0e86454c1bc81d683fb030470f80031a7a07f412c8d9309ce387415781010bda386a157c0031a7a0aae0b281be84b3000c6618d3c83fb454c0608e1f15ba07f467e80a50b0231320fed1530182387c2c0878126f6386c6e986e5195907c6346874083af276430e8a610c4627fc0f681d51b59030634685650e8100266bb86990dfe00242ad8e21000634f437c86930242030467e93c900a6015c5768d5909321d749749259130503060018d3d0242027406086990d1a00242318d1b1c3e38843498e1b092a39942e7846d186d03060018d3d0242346c71081d7020203020ebc1d7081a1a643468009013a118c26041d780121bfc2764009800634f427380091c42175c70e412180a246a2060c1a11b2500260608e1d001238840018d3d00821be437f861d0c46048427b852115da4d2428e815d021612041ea91e91a3601248a985810f0233f401b80db03ae20640f494811b2636b40818bd502b2374c711821d24f24efa0ebc0790981048670e81d71c3213e452a91530b021e040908cfc83af187c31087b082432b4c0528c428183000c2738d3c801338840018d3d0df21a4c34c86ff0c3e18840048d9302ca43f40df80f31a3612540d383e11aee356408684e70a3a44aa009c0f3037d003e07c951a801338846bb80031a7a01040ce81a11ab2346c029853a8007000c009800f0745000e09080c119fa03e400480030d321a34708882103fa387c22d89bc8243030467e80f9023e1bfc0df816d09e1030600480031aee063c70f818d1bf21be43498e110eae08043a88e2106e24a4a007c0090006003c67e8181031a46746c9400f8026379c30f862301f6) (ReplayFast.packedGroup 6 0x1d2440c84fe8e930124109827d1c29147632f861d0c42101c1e2842f299a1dfc3c489b304fe1e0c3ca924d01b600dc02480bf0c3e188c14282830a3a2e9c105822d0452084c6f98db904fa10b471e84e91a9114760809105078e1bfc1f882250ee6147408f856389de181c1a8451d8132011428e856300a644bc0858d3a8ac71d2427484ff880e500c30e8621078a026408091050d1a0d4420d85ff09fd14760a3861d0c42101c1e2809902024414346851d0e9213a41a8841b0bfe158a3a4c61f0c4634c4694820b045a053469a451d9a7616ac08086f90dfe13a4a61851c8ce30524a9d465f813233b41e3861d0c42101c1e28099220a1a341e0841b0bfe181c2b143c1a20a04041a8c3c1037d09f61f7827c818f187430f86211b2e101c8828099078a33bc2178037010e036c05487830efe1e24063827f06a232446c3828324de36221a8c7950092367c1f881d31b3213a469693291a9a0d446c58153044e1dda1a8c35107870c6487043519b0e0a1c6c841d387e21f2402486ff0a520f0c2778d8b28723614110864d1a9a26e418383191b224bdc6c340c18002126c34c83c70d2602fc24980c103a6000c6cd84e50c3a18841a8840b078a15ec9f98a4686a3187c525861d14920cd46cf41d38006074c1a881f088b716cc0df435181f2115c1a841d3800600040608699078e1a4c05f849b09261be40e9845b09ca158c2fc85530eae17122b1c6f90dfe14742d584ff89fe290a22dc61f1496187452486990d1a188423083c508160cd472041d38d320f1c34980bf0936124c00188d1008a1a34897865f03a6118432441d380060f1c34c8693017e126c24988d1008a44bc32f86f90dfe1c04947915313aa041c070804909ca074c68186710ac6147471d8a451486166422d467182be1874311946b0bf2472c07f81e91bb2095c6d941d3800613940e985f90bda291a0e9c9d50c3a29241e386f90dfe188c28e8a4309f2351ca39821303a607a46db465f878e1be437f84e90216148c52184eb1c7213f46b046498dfe187431085c798560f1219ac65b149900060008d6700020cd42e34633968e07422e3c003017e07c42e39105008a1a4c34c86ff0e02187c02b87fd153244bc24a84eb0a3204722e3c00303e244146bd80bf0c3a18846bc846b0c920f142bd92251af21a6400191050d26124c27286f90dfe171c28e87570c65171e00191051af613946be85c70b8236022e3c4f90baa171a324cd790d32000c8828693092613946be86f90dfe01ec03f94bf28d614746c084f90b8d0f0602286ff0c3a188403f807d00d201dc0b683c107890cd600083350006187431081f10bf2115c87e83c48b7f1d5c2df43c191161bfc1e084ef02ca520c097461181f20d468a980bc866b36040d58d7481331874310840719950006000809906a20cd48a994d68b9f38fc0d38d60866b000c34c86ff0c3a1a343108335185a0f1427784610c0e09da19ac0bf00061a4c34c861f220a12543fe85cf066a38d42358e2a8b9f000c272861f0ffa1bfc37c851d0b5613fc2e386f90d261d74100876318f1171e83a8c7289ff358c27f84f909f6356a27fce2709fe357a2d5c15f25750d4604c8001017e000c37c86930d321bfc30f8d9d1a5a168c24a8d970ffa03842368d9506a213946cc94310a3a13e43088c7288c71874310808b08ae4654a5243518c3e1ff46ca8d2d0b46365c6ce86990dfe156c6cd818f0322173c6778d8f2a8a118c2938d4d09fe3dfc30f87fd231e365469686ff09de14d41a8452780a616aa231c6f90dfe118c4ba85270b57044c33845a38c3a18842039105078a366c22885a28133000400186ff0c3a188404c8407220a0f142778451096234b46cd85a3831e33ba258c5fb04ef04040e440998002000c37f861d0c42026413b83ff09534fd41e2939b248d09de05f86930d321bfc30e8621092612c487e83c504ee12a40af8113027a13bc2a987a90b8912c637f85f90bfa13ba13bc6f90dfe18743108277078a12a429184ef0aa617e42e044a98d321a3427285fd02da1184224c0f9037d09de37f807b00fe1024a3584ee8133000402480030d32187434686211a5a365c0708277081213949fa9471078a366c8c78d951a9a10bc2308099032211ac0a481091b1e02d46c484311076179c25344318072187431187950eee0494109821d05b607ac6c243518c3e31dc30e8c750212052431083c5085e31ec1a8865d0f2e1e8c6cf8125027233741988d8a86a3365c30e861f1046001425482130ce630ea13bc0bf00061a4c34c861f04ee124c54c85191a9a06946c842779b2e3664000844900061be437f861d0c3e1ff46ca846b04ee19c408985231a9a13f463a8c7706520d446cf43298dfe1874310840b19c109de00180011a5a18743108cef031e366c652840b025b367c6cc8d9727e60ca2000c0bf0006011434986990c3a1a3431084e9021a13ac13b8001025a10c46cc8d9b1b2e11248f493c9013233bc1e281930872102c1ff8d8f1b3e124c6ca947908d6362c39a8c3c8893365c6cc80bf0d261a64029805703ae353424992651b2910c608684eb0d321874346862102ca417421883c508c202646df8bc902e910c60b2905d09d613a405f86f90d261a64036808107d2102c1ff83c121fa4f2424985cb086216bc2d582012576537434c8693017e)) (q (ReplayFast.packedGroup 6 0x1a4c34c80090242149c9e4805703ae50f4249842f04e214cc69384a904fa25c2299c0570a4e1e3488893f70a661d24332884110aa12b47188e251aba13f42964665808e1874334865d0cca22dc0314669808e187430f89a7117219a403147498c3a187c3338663134d14ce02b85270f1a44449fb8749108221542998e311a42389c23584a68e931a6434980570926015402385270f1a44449fb861f0ef236ec03188b5117622e43a491308ef3149c3c6861d0c4622fcaa29271118e018c0c5803b1b5109c60eb805700aa187430f88e511c223546e391310952197432d88a28013000c04c8c29001250e4138904b287600048c9911127ee06cc001804527be0d4630f8d7d1ad2352c01d822100964efc27b84fd153235e2138c00900020bdc4688c2928750026614943b0012000432f8c290006026488893f71b0635f46bd8d7f1ade0d440c5822702e635cc37182fb1ada35a405a803b0112343c024877904c90026000865f1852000c04c911127ee1874311904b287600240f6827111a335fc0c58d72801300040d98003008a4f7c1a88d7d1ad200246a548c79c7236d40048d6085d71c2c175482187f2129c91f852c8f7f19346848d031a0a33c40ac85e50f7d16fe00080dd0c3e000c203940315321e743c69409013219342df8d091a0634146748cff19e2179427e87bf84424efa2dfc0030132193400080dd0c3a188420383c5085e01143498623299a1e0c3bb821324e216fc02a80330106040c06447858c3e000c203940315321e74a04861d0c420f1421786ff09de026400080450c4650e4326874f00a203dc0908033232e021410982370f0a1ec607480e319e91e163c687848f3b441c71383fd1c591e360ac814b1abd1e163b9924d015233b23a7c64d2812349c6908d231a2633946868d1d07fa05642f2822101c613f49df47498dc6345c2358dd48ce7013c0268dc28cbf05640ab8dec8c9b00ec01b8cf08b7f084c8f992708b4703aca2c451d807200ec69744a99c7a517471644318c3a187c6338c690cce317a11ecd6507e2356a108c21104790d466be8d830e6a35ba096c61f173a0d445558667174102b602880450d3218743468621081213940b783c5193a1182000c00100061bfc2548d1100a204b42039105013203dc21880ad0b7e14746cf80450d361a3427493d51b1648e4398893d1b1114766cf861d0c4607a462d82331b12362c370851c815b04b42188d9f080e03dc04c87011b0a19342748d2d0b4602b466b95471b164f3c1808731141102b62748d2d0c3a18841e2842f19de011432f87970f0a1efc05780ad01ca00346c490952a8e362a32fcd2d00a21a6c346861f265210b46a68d8b195e058c9ea918921d6277a326c12d220a1bfc2df4431a20a1bfc21885bf89de04846b345638476465a27fc2fb27f910c604c84071d5a10c46778d8901ca187431083c5085e13a475a8d2d1b16168c0a980af0f061e5409382db27fa4f3a218c61d0c46095434b8cd6825b30a42188d9700a2011434c868d0c4618846cf812d0dbe13a420484e51a5a19246cd84610bce03c40448033020e13fc6c495471b161476398817289ff10bc6cb8d9f07f6187c07684ad10761e540919329028e054c6a680831b1632bc11690eb14f910c66cb8051008a1a6434686230c4230a46cf812d07f61b7c27484e51a5a19246cd8461032210bc2f380891ace363c019853b2a8a041c6a68d89029203b40258431252d12a6001907521fa4642237c6df27ad0f1e24087fc878303e40e443518c3e2e8c5ce434d855e074219ac15f037d07de1ff8ca6818f50040e840c18e5e05ca000c00300020304063800303ee187c23387fd0c3a19b49f3827d9c6e11ac71641f78006101c34694210202119c25f41d38bfe0cf2063c61f08ce1ff437c86ff0c3a18846ca846b08de365c6ce8407220a02641e28cef085e00dc06d94cd0f061e5442780c709d236641f781d31a9a148c27e864d029e295c109852f0cca0d346cf41d38f9233bc06d8037009202fc0e989b91b3e0c1c7568b9f1b12361c141821703ee09f40e18d8b28723612063c6f90d261a6437f8d2d09de4ca42fd8d4d0a1e51c42b085be8183000400180c1018e365419a861d0c420ffc1e2861f15321ff402b80bf0d261a6437f849527ea14646a6835127364f246b34351885e1a643468cef08c25334275878327c234b219acd950c3e1ff423e8d9d03563642063c0030c3a1a3430f8621018e101c882810101320f141e08351083630a419a43c18c3a188420383c50c3e1ff425783c086b34f9c68440c7817e000c34986990c3a187c063840b06b21ff454c84950b62472c33943598d321a4c05f84930006031c1ac800308160d321acc0bf0d261a6c11c822f1baa370c14d828313dd031e05f86930d32187430f8359018e124c19ac3351c590d6605f86930d320d642498e2d0c3a187c19a43598d261a6437f861d0c3e18843fe83ff09521252063c6930d32187c3fe84951532187431083ff078a16c434684eb27460d42060c001017e000c34986990c3a187c1e380c1018e30a41ac84931c6e0cd6525833514910d6637f91050202158c32f861d0c42101c1e2842f299a1dfc3c489b30df21a4c27f839106b113fe28e84ff1bca0e646e844ff89d2197c30e8621080e0f1421794cd0f06036c01b83c7008a) (q (ReplayFast.packedGroup 6 0x357a053c2270002060407180370c3a188c02794850ee61e0c3c9918b024e10b400582db1b66534405340b58002000c0049105286e0034a168181285e172c07180370cbe444402285ef1bd61cd411380b50aa60484712804f0ee6018c3c988550d261a64994852f1aba13dc029853b09261702090c0010006187c54c85192516357205ac00100060024882945a801b000c2758009801a00040da800d0dfe13bc0008009006e038c0c481871c7235fc7038159024251e46918def009202d472083fd0e6a089c92240b5800200340c486ff000602d420384ef1afe04846918087030e381ca3c8def01c6187431083c5085e3ab457e84ff1bb637246678db50506095c4f391b28013003437f84ef001200046818d0502b2062c6768cfb024251e4672804901ba30a467b8d030c3a187c68483fd0e6a089c922812b936a2aac4d5400d9852003412c861d0c42000c05a8407078a0024000861f0c4604ec03c810301ee11f4106812b0cc904ee006800104b2056430e8621000602d420383c5085e1bfc27780090c3e188c09d87b103ae083410983590b7e0d44a018a990f3a50243c481210ef10d4600681d70c3e188c106807d0dfe13bc085813c83af04ec0048359025736ec00080090f62003412c81590c3a188400180b5080e0f1421786ff09de011430f8623006e26e4a018a990f3a19cc3b9917b249a095405494cd010a075c8f4812b021a07b466941d78c3a188c035805103d21d3a09dc00d04b2002430e861f23b20d44029805703ae239447088d51aa212a427e8661027633fa1a8c00d23b2000c05a84070c3a18841e28009008a1d241ac813b801a4764000825902b218743108003016a101c1e2842f0dfe13bc004861f006e038c4dc940315321e74339877322f6493412a94cd18b61d3c0908d7f1b0617941a8400d84b21bfc00180b5080e13bc30e8621078a002400080450df21c046148669027611f41ac80e3001a16fc11591970106057419345bfa7ce377a23ec61d0c3e040c25a8ddf1bb61794535400d8006011405a84070c3a18841e28c290f7e04ec000825902b2002430f8359006e16fc1e3877f001a11f492e45bf8002002405a861d0c42000c20383c504b230a4022813b06b200dc3df81590f3a19cc3c687770f06003209dcc290dfe02d42778053004201a4a228785287216fa006cc29060e000412c81590c3a188400180b5080e0f142178009008a187c1ac800d01522a640429403027647a23dfc6ff09de1874311821324e236eca1c81eb27d6014c081888a801b00dc05494cd001a349c68a92e71a391d2637f861d0c461d223c6cc29060e000412c81590c3a188400180b5080e0f1421786ff09de0024022862300a203dc1ac80e30f7e1d261099271111607aa334cc29060e000412c81590c3a188400180b5080e0f1421786ff09de002430f80e90e9219a407b83c70f3a1e3433983590f7f048401b87770ed21e0c0548085001a4d8c6b5478d9852187c00180b50cd20f1c3ce86ff080e13bc0908749000203a412c81590c3a18841e2842f00120d643c4804f11be238c477865d1c591e2630e917b04aa095c3de8d688cd31bfc00180b5080e13bc6148749000203a412c81590c3a18841e2842f001219a43bf835908fa1de220dc61d0d1a187c20d8a6a8eff187430f804911be238c693865b11d111f61fe847d1a4d1de601b861d0eee45ec3c1825504ae53343de8d128e93089410e82231b7250e46f9447d8006000430f879d07fa1ff423e81a11c8519a600080e9054630a412c81590c3a188400180b5080e0f1421780091b7650d433280370cd2372c68a83fd28c119a60008009016a18743108003080e0f1412c8c290cca00dca1a82a31b7603a40ac842f0cd2349c69183fd0bca496a334c0370c3e533414187830efe1ddc3c4879d1eb226ca332c69b0d260a8c14d861d0c3e34246728cf3050627cc4fa865b13ed0bee11d922684b3000437f84ef03fa34840908d7c83fb067c70a41298d261a6c30f8623045a082c8c4810317bd02d6004800103661a643468461016a04a471c8d030872184c0fe4129800202d407580030c3a188434680090d3211841e283ff08160fa403f864927ee0564094852d10a2213c3da82590cca19a40c4818b19fe33b467d804f20ba0bec3df46699a0a38a401b8187009e35fc703922328f2089c6f7466581d606e212cc00101d6000c30e86210d1a1a6423083c5081601b402293cb037104a600080b500061874310868d00121a6423083c507fe102c1f480810c9213dc09491d7095104a6346869908c204a411382210c9a19946f781890872096451f46658c3e188ca1c92711b5e083427e83191a9d1936678943919ed04a6346869908c204a49fb861d0c46199401b864d287207ac67b82db0e6a4872094c04f1c5233fc094818911dd19960ac80eb27ee14ce9118851298904a67148cff031210e412c40b580061874310868d00121a6423083c507fe102c1f4864900024fdc7188d011c6e38940ac803701c6013c09480b5277d04a611382211bd650e46d840b589ee13f48eb8d5c8013000400180450132002406c80eb01d2168c7198dd700a202248f480b51c02062c094809906534f9c71b4129865208e4094922680131bfc00484ee84fb35fc0c28d2a84e338cc0c28d40801330a400180990002) (ReplayFast.packedGroup 6 0x2d4aa2940d013235ec38083010d261a6430f8163195e020c2498239045635ac6bc8d8308d62dfa095c36100010486000805306c2352a05ac0fb0c46187445f800301320034002840909d2000402286930d321c0418180b50242551c3c585a300a6015c249812b03ae07f46ad8d0d1a9e355c23582e5125507f60008151292a4ca20ebc1d7000104ae02b8055008e014c00085a3000600142728cbb0256075e68f81991ab904ae001800509ca00042f483ed1b6a35846e482150ce1048600080b502a2000c00284e90c46187445f851d001a13946f181270f2e1e6440081210256075c2f485dd1b6a37bc71f821f27ea38a402781f787da488a0ebc00100060014090809909ca17ac719412b8006026409580008243000c00280b5001a00040a886230c3a22fc2748de3024e1e644008099024204ae02c80eb0b4637ac1bb83331b8a0c2470941218006001405a800d00020544311861d117e13a46f19495024d02d6001800509d2188c30e88bf0a3a03ec04c800d09ca102400080451a8a35042f480eb016a014c0b18caf0f16020c69f8d350426013c1f6815724b502d60008003000a13a404c8d4101d613946a285e90c46187445f8d2f001a34a405a93eb1bc634d48ec821f1a620c3491040b58002000c00284e92a8e029e0cc8d0a801b000c00284e509d200049ee80092a8a00346a2818b1a710036001800509ca00040c281831c0d0026001800509ca13a413e8000800b30a4000861d0c46001400680091c7a02d411282211bb222fc0eb4009800a084c053800300120004349869b0c3a1a3430f862302420884095845703ee082c1e181fd282a07a445f82f5259d07f66d5819b1a9d07de30e86231b7622fc938412b8002003400281210442029c10982250256075e9f3943304ce45b4697412b8d36187434686231b463354a0a4121801a001402e80590426029c0018009220a000430e8623286e3524090941503d20b6c17a82551c1e060c09594ad1a1104ae0068d4900020024053800500064414a1b8121282a0bd470781830c3a188c3108457117e0f146dd83ff21c2494418c84a88243000493890e10632385c0cd8d64816b38f41108db2800b000c00484eb000a000c0048d7d016a118c68140b5800a00040018009220a44446a18d7d008a4a2c6af80530a7607f4690400580060024882800103664fcc0538003001244148888121016a0004002842f0256075c09d8159065e07dc29941d78012000c8829111014e0484310861d000a10bc275812b078a01fc03d813b0002056423180b7004e34ac01c93bf1af213dc27e813f1a9504ae00191050002168ca47943e800b000c0049105000204ac0048003220a444405380b50242001409d800102b20cbc0eb825903ee018c420835109d634fa1a8d10509d6119c6a08d2b095a11ac3718d0b221a34ca12cc003220a13ac22b8d411a7e11aca478d0a83af002400191052222029c05a8121027600040ac803900c61ddc42087b504b20d4422b93bf248a075c256866308610d460019105294e340212cc001030206e20fbc039007600dc3268ce6827719cc1e19408800b00040ac8003220a001409d81d7094e20ec42794c483af13dc00191051c4a13f46ae8161257635ea09dc003220a0004095c0d90b4650fc04494a4800b0564296884b103e001407580e90b4638946eb83d106ee43fa002c52d10a220840028e248243000c00491050002187430f86210ffa0ffc54c8467078a13dc275842f08ae15ec090943f0255048600480030c3a18841ff83c508ae13ac8828001285e17bca1681211a0104ae0ac852d104221546808d41006e060446d8062816b00040ac80030012441430e861f0c4238dca1b80eb016a1ff41ff8a9908ce0f1427b842f104102d60008159000600248829437016a342471b80eb222238b402780370ee61e4c05384eb277e352427b84a923160584083813e816b38b40278001000600248828e3701d650dc0ac911109d6352401c813a814f000c00491052222000430e86210cbe02d4053812b1c7a38dc684943701d613ac22b8d49078a00e41ff8e2d009e04ee9df84a90a4e360a095c003001202d405380010cbe4414888861d0c4213ac0958ded1bd633dc69a85ef01d6115c01c83c507fe37a402793bf09fa354c2938d6e8257000c004910509d604ac05a80a70002197c88881d70012000c882800103ee38c468180eb08c6516c09d41f78012000c88280010e6a07dc2f78d0108c6516a0fbc00900064414000813b03a203ac2d1857b291e3402095c61d0c3e00e46a187350255075e0018009016a029c30e861f0092075c39a89af155626da0ebcd031a42115ca47413b8012000c031885504ca340c2318d7c816b04ec11282270442373405a8da4827737cc111821f1bbe36e405ac4eb2471029e053800101c6000c0049105222202d409d84eb2606352209dc001000606042758d48816b00240008003027602d40c084eb1a6902d60018009220a04ec053800101c600dc32f9111016a37a4027925a8277029c000865f0006002488291110276075c2758d4283af0004071803700061874310873503a207dc2759245009e34fa09dc00103024f9a05ac61d0c420ffc1e2857b2825029e000865f0006002488291110c3e50bca1b800d285a02d46f68227014e389c54c85192516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c3d987b5001a33d43cf8cfe814f0004001800509d21394004809927ba001c3d8800b02a206e2044c0470012000c00284e509d2192430f87fd095e0d32023c0010006001427484e5001202649ee80070f62002c0a88089008e524c0008003000a13a427293dd000e1ec400581510c9210bc3c9800d024e33dc16d82e327fa33c2023c0010006001427484e5001202649ee80070f62002c0a88649085e011a044c0010006001427484e5001202649ee80070f62002c0a88649085e3ad4023cd0929260036926879317ca02a2004c0070006001427284e90c921a643468461008e30a405380091c6e377c05782231be500260538007001a002411382251b99003605380030c3e0fec1f880891c4a1ed402b800d0ff90026004804700164c0c00040099852011c3468003000a139427486490d321184000800b02a200e4003842f001209c40c2852707f6376c64d8d61044a12b4025923a814f1a340038c29008e000c00284e509d2192434c84610002002c0a88039085e187c05380ad015e0fec1a693e70a6a061454c8c9b0276490a057c00b0006001427280011c8202bc0c2804f07da02d2056c007000a000c349869b0c3e188c1098dbb015a0a7410540b5801619c46c185271ac902be00180050812000471693f5195e0882053c0051852000c27284e9000209c41944089808e000400581510006001427284e904e206e2023c007000203ac0748dd6801b1e543468003000a139427486490d321184000800b02a2102402286930c3e2a649fa8caf09ee14d424a81d1011247a40838123284a00040058151001a06746f8400d8f2a1e8409283310271002e30e861f0cda000c002861f00162a6429a800109ca13a46a293f51a8e174c0e882af1a91002e0008003000a13a434684e50c921a6469f800b08c2011c00485271a52022c21780071a6603a46a083ed1a8a17a400684ad107e1f9c0cc8d0b01e2033c243827f04aa0ab2023c003000a13942748649085e00040038d3301d234fc0058d4107da35142f4800d095a21043db868d0d3211840dc814b1a52149c695400d800e000c00284e90dca34ca005c001000e000c00284e91a6603a42728649085e1874311809927ba339c0058d491d6a34d40ab811d03721ecc92680af04aa095c34b8d2e8017000c00284e90132339c01b800109ca4f7402780071a6603a4324842f08120114349869b0c3e08941f8800d1a6a05bc094800b1a6203dc25a86430536342ca6682830f062d0c0db8776801b0fc40038003000a13a469982250132339c01b800109ca4f7402780e91a8a19242178157290a496c3c185d3299a351c68585551a55002e0038003000a13a4699809919ce000427293dd0812011434d868d0c3e05bc8c48d310c86002c685805116324f541198d2f04ae277a005c003000a13a4204816f008a4624698864319ce000427293dd000e34cc324842f0d261a6c30f80bf299a0a0c14d878312321f24041917f0466070c69740078006001427284e90c92102402286990d1a02d423081031d5a001c6a4800b1a7e0034113821b1a6a525c698400b816a000c00284e9000e1a3427286490d321184000861f078e029c005400d8002001c001800509d2011c69a8157016a339c071803708123ab46a4812b001a013c1f8925a808f000405a8003000a13a40038ce701c600dc204868d09ca192434c84611d5a3524081800d085e0114aa3878b1a16014c0238057299a34a469f878302964cf2003c003000a102427480b51d5a0004380800701c603746848ce52a8e48e41808cf719e20b8c0964007801a001c000815102560ce2005c12b00060014204868d09ca13a43248699016a1184756861f0ffa32bc257834d1ac9001e0958003000a13942748649016a003430f825903fa001c67f841b0ff9001e12c81fd03ae00040a88003000a102434684e509d2192434c80b508c23ab4006842f008a53340548085000e002ca278267033a08f40298caf23d2044c6bc423d8c3e08f41e38d0c84cf0014001861f04fa0f1c1338d7884fb34749fa8d2484cf187c1e385551c550966001800508121a3427284e90c921a6405a84611d5a00342178001008a3424a668d831a4e01442aa853b0443390c0ce8d6483fb013c000815100721a34001800509ca13a43248699016a1184081800d085e102402283f103ae19c43b9944f0f26002c09380a905b633a497f805319e21e2c2168cf683af1a34001800509ca13a43248699016a11840818409008a089c110821b03ae33dca4b8cf283af000c002840909ca13a43248ead001a10bc00094cd26aa095462d927106ee344a095c003000a139409081d71c5204ac6bf41d78006001427280b50d1a13a4324869908c2102430f83c727ea32bc2e78d2282570004001800509ca02d40908d0501c6102427486491d5a390408e81510072003421783f10256348ca668783249a1e54a4292c32652089c6e48d61078637ba095c003000a139420480b51d5a04847208d05023a0004022805106ee14ec6e493d11ac104862f58000823b000c00284e509d200042f58d44816b02d4aa280fb00060264002840909d2011434986990dfe1c0409080510112551c8f4811d02c632bc06880cf091e31ac2878142824302d4aa281210256343c6a586230c3a22fc001800509d203ec02284090f16) (ReplayFast.packedGroup 6 0x6947d743399d22421421b907a865307443af899c86073fbc2358ff08603015c02890871dee11ac83f42f5911e20cc2c642af891a122434f42ad8a1e473a150c161022e4c7409e81430a364daa14dd217091a539a139c2c704e50a2600b8ab684e71cb49cb4271a1fa150a133c15305c60cca12cc21d05025322127c03701ce1dd2047c781016e09bc047424d847e0a9444687d104b9091e164939c840701ec03c867483fb1914439847083d70c8c969832683af1b6c9364171807200dc726413b882a1b04238412985820cc400c40cd805600bc0be409b849e033404d4125894a127c5fe40d38d6e09cc13c81c703d501d600b805324cd01ce01e843707e6210a038c857145101be72f81991c89011606283851e21010639288ae803713142a64017808a005c00d8931126e1d9449c40178082005ca7a86fd0085011616d8017008201c403987430d1601143d48344808b005c3a186b700de05c403982bd0739010e9178742802f0de400b403f830239ca01ac2430511006638592ca802f0dec1b180450aca0104891801b291a05c4038806f00e601d40fe8837002e23244858931124a23e449782af124e090c671401780320104891801703fa05f400d81d7106e523401a803f0586049406989ad12d204ec4ca403f807e010c094894f11f607540528e6e81a70104a46803f0586049410189631206263c35680a519d6034a101c1250e7a010400d81710c2a080c489890112c21aac0ea91410f9e1d5c44286d713261d9463f4203824a0b0c1a9813b2a5a23f209dc6150d52034a092c1710486090447b40d386a62024405876d264d00d6020883703fa448c00d948d02e200d446088dd116623b446c88cd11ae232c30a870b05860194469929d0942233a032c7132a7d011600d8266808304944e2801b13461d944df401ba91a006c46e8171122e0494039807100de01d44d8803f135220dc4b191bd0afa04ec35b83af057a240c4bb84bb054a029424f8ea4803752340b8807100de01cc03a801b123e230c33b8041106e2432020c1711236199c0928923242a244c01f856b237a15f435b8ec3014a23da00dc01b024a18542e5824d0d461b0c09289c5242a265439d88ed106e46f48ef89690d6e0d8c20b9367120d006e0928041106e006c4df91df270e199c8a9836312762e54484404191ce199c8ef938722a60d8c4628b951179006e00d801d8d6e46f200dc07300ea523433b817100de0af400d896511fa15f433382a5048d006e00c9215002e448c0be807300ea523433b801b120a2404333856b0afa415200dd123291a05c40378041002e006c00e804500ea02948de82710afa13d409d93870d160ebc3ae80d307be160c101825903aa0192149c73b26ad091e020803f1d523da40c790c6824b049412391531209094e1b481d52a624c3a123d48d04a6091c4d44253906e2592123c8e70d5618540fe8247047e1b3439c82531326105c441885d052624dc156895684a720dc0fe823f0d9a1ce40ea933306d6450420b87cf0536457c1c38898848f05c448d412582e21d7c48f824705420df43af8379024a0ab49bf890729ea25344ac8969057e0e34a9188ec848f52343b1875f02e201bc03982bd06f61adc9f689ad04a650742b2857f0ae61854351824712d226544ac841726490a863af82a105ea1d7c48342a1854a52344d6893903aa0a84021803f1d2e029447642f586f64f8a157c9270d5224ca156c04100860db48a842a9858208f214dc03f008625844a983711d3109c60208045099214d427841f3899615bc2b0417182e209c40f9857d05364fb43af8904853709c40f9817105361ab402280410afa13cc26184f516f207f4a46938723c20aa44c78993125e254c38382c30f1d0aa63af89a9131224dc473859903aa029412c4171853609c40f98739291a07f48ef91bd135a05c44ca83630d421adc30a86bf120e0dc4476895904824d5a14dc29b054320dc4b4429b906e07cc3af896484fb012c95a427183e618cc0f987610ebe266a0f9c1f304e220dc4b6426780e20104022807504cd09c60f989c5137e09c400c801700e601d4a4681fd0cee265c3b289a30afa4784479817d0ad64152138c07100de010c022807300ea1964333863d1361099e27a937709e5096601f8043008a3a7c74d8ea1086a17ec74e41fd8996010402281fc847b1854929422183aa3a620f9c1f322de075e0388041008a01d40eb41fd8aee13ca0f9c041008a45bc95286fb027617d427841d78df61c942a184f0836f1c0c279413b80820114096c6fb09e504ae9e18548825352344aa4127a5aa0d943e94125858e0cec908412180aa014434e8695054104762d385a912e103c62d085a912e5037607a94f8817f0ffca3640b581020f5c10540af806e0124a0c40ad85060aa2054c6e307f607ca053c07900fa501c8ba409989ba1c12044c727075d011e515800d8eca2892005c7651455000e00083b50005002637c86ff0a461004a01400789fa0eda002c1c300b601643e587c110c607ec40b83310cd5000e37f84f28003002c001800509ca00042748649001235fc346869908c2001c2ef8e3f0aaa51c469181991ac100260018099000e000400284e50012002e0908006801317cc71940078002002c0a88039000e000c00284e509d21924217800901321ec49ee80470112)) (q (ReplayFast.packedGroup 6 0x6647cf43df8cce196c57d43b190920f7c1d884f2913706840cc8ff6913306640cf8fec8173520405c489782260502449c519028922363728ebc91171b947c648878806144c0b18542910b0a1454748838b16320a439c5e70bb63b02437c2e105ca426a436c53b08223c7a435c21f2969210e3b181d090830a44115820888e714ac239483f9002061c44d483b82e612942518c3c90671ca429148198cce219a40bc6e11f4d200693e8f3e8ffb3e7480081991dc11fd676d8f95034e40223f8c2e915051fbe2b391fa877f0efc01945ad83ea16941e485ac8fdb1bf41bc80428017002c51647e98ebe28ba3f3ca5b0fa71d9452c47d18eca299a3dfc9f913ee1d944f847b7870a0e044f4477185da4612343c5b521910a260b58101051116b606286cf0ee216b43fa86872a911ece203934a8d331a643498492887f054c171843e8ba703cca31848b26b9158e02b84050ac509ee2e991d683cb114407e840702ca09ec3c0943d010600ac0f293ee88af115c98645d38ba626e21dcc3f30772129a3d8c133066205ca3d5c07d2a3d1e8676f8ffb03323e5a20dc56b08351c7698991430e391e7e38c85a722c11e767a09001030239e23ccd00703323ba23cbd07908763a3a3cac2c3058a2d723c7c08109811e362bb91bf0d1e52723c5c4a522d51de607a80828d3f1a7c3bc8c9f0b3632c23c4c63527111e167409053031e3d220cbc56d036a065a3c1c05300aa0c8a3bfc055045e020a24cc68f0d16014402b84988ef3168464a45f38be617c48894777968a127c59b4773a3be06fa3a7c4a5093a29323a4ca6f146e127c5234355858a09041aa46ff8e4254fa34ec3890d3918c600c886b0c611bd603d808105791b0e0928f05183d04960928bf109462faa354c6e121890a4e1b482928d3b1a745eb469f8b2a163c2c58c988d3b0e0461146978d221a2c92a4673871e0e445824671807a00ec01b8e9a8cd30e141c88bb68ccb2cac1c78b0e8cc30f2487740f181e231f232fd0770c5241b2324c6490be217cc8794649a0e217b4837417da902520c0be45bf9f4a0664775429384821ab41494549975a0b045af454796c20b045d74477976e0b045b442cb900a47b42df85490d0e151a15dd09f21960b8c7bc4045808a2bdc57a875f15e507a616581e8808b0114546841308ee2b5415d8adf0b5e192457442bb88ee192457485b50575192657a876515e5011632f8045154a0e2c0fa864915aa448c55a8243058a0d543f888968c930114552929d159e031432481f50d920e2c12182c5252a0d52022c0450c93448c55a40458e4e1d5c36b86930d16215c5788af3245611dc57a866d0cc62b3c5468385008a476c14d90f70dca430223bc47723862a9223bcaf5254a2a344488af122462ad45798765249e2ba41b191de85772b3c3248a8d018a1b3c20c859f0576217441a866108ed1966111925a85770aec5674649959e196415dc2bb0c92277232cc65910b6211457a8713098a167c09b85050cc30f2432fc85715e119669158aa48c9315ac41b8ac489371d945d44065a3c2448c1b98065172e2ea43b28baa80cb0dc48b480648883044c19141298eca2f5a032c3750c92448c1b8866900ca32dc65f8a6906d6198465e4065a246019466d912319b2448c1b891df0cc90196220866905b6448c1b881d523be4a7c0328c6f150a4eac04681ed1d310196160833100ca334432f8a7280cb0cc4385861505821d946368a8300ca0dac24d8ca90252196432e87ed19be20b418a915d19251106891844122ae2f72220c6692426159489183710d5647848ab8be917ae4a7c5e28a21082e2f9c0528667094a4b5443684408cd3448c581866923c22bba334d1230eca2c02332c765198d198633392d510de1fbc0948b951681197e333849a848b5394122464d96021d94581464986e210ca322c07f224118f61fa83ba8c670b0c11e45e9952a13ba102c53503a102d60af8205010602d406a42fd8b320bf416582088bcb00dc07292228ba709cc82545cf8dca03b425645bf8ad2152a2d1c6170792221a2ccc2c705f902a611280a88a031d8c280457f86f2281a2bdc2a5024d15be39d951683cf04bc01681e687670e341d945618792169478b45478dea0d4a00bc017128d14ee00b899e8a67005c5684429802e10a2297c0171115149e00b93508a3b005c40c4119802e046228dc017178d13fe00b92a08573005c15c44dd802e492a26ac0171125107600b841c871b005c8fe4033802e00ca041c01701050e1eaa7838d070e2ed21a4d22b0691134e00b840d2399134607a88aa885b1b0c21641f7809e07da138c16d04e102b606f80ac84a70904129428b870a0a2a25ac703150112be1c287aa8953055c0dc449b8e1654f220dc72108350bae35582ea8277127c09d41278482049a237c49b08dd0b4631182d088e7166c23944a186fe151a1dbc365076d123607b94b28137109c04d40dd8522037223ec72729b90d2e163834a88e3134ca8e44258b761092231c2d309a911862dc84d088631cf48b2442d8d4e4c7a20dc4c5211d0f5e35e892887a31c7c91943c786d24ffa1e1c70b21210ede38587e88023053c0084377802e104411c924a822f045c98d41f781d607da1b0d19f01310d663af81d086a31a2c347849286530ca44e489a50eca270a194c3290ec21d8c4dd434d833e) (ReplayFast.packedGroup 6 0x6744a748fb91f606840ce81851d8923ee723818f1cc1171e3fa865b0dbe23ea08ac1150b8e05a4273810d270a04ba47bc439086a3a3245dce670332392244cc20d2456082a2e3c8370b8d1dde3bb88bc851f0a3c7e345c7a246171c08a47778c42060444545c7a52641ac85f87410d161d5c37d85c70259197e42b8411245222ea092c12512721ddc1c286df0cbe226478845ad871616b21abc08b06ae05d2468c4110cea08d48a248cd804e51a2464c8572456246a01fc03f1ff5227644e89330312392a0c8c18f032239da08ac837022922de24287fc8d733d2c0c68e8284f31ae413c483f8d162e2232dc65b200517d610c90b887633e7c77281a52075045608a88b70bea26541d888c9119a4e3ca7e9169239e23f442b892f107d233645b85f50f1a1702464c3b1116e17d414f84e7022a2004a4780b7004e4dc43fe43b1876222de08a874490ef062c80342f78dca233208ac8770a7e17f42da811523ae0bdc0b489a50ff92236741818920a921de08a81690a8643f443b88b723ae139c4ca90bf107e1c8c497483f927a231a391c8c7125624f217bc115132a0bdc2fe8723082222ea391d1d712050bde08a899512c2266c17b462191921b8444642f792c205a417882710e4e0e8c17b8344851f1b847f941c1a456188208ac1c10bea0a7c147878d0e7e170436b811503961be426b448991ee234208ac1c10bea0a3c1cb896107261ff4a3491cf005a0454393834906490ec62fa90fd134d0a3e0e085f512c20a7c4ca8271132e240c42b9288838307040018397051e16d485f91bd107e1a2c3fe922d00561d5c37d9380851f07041cb8003132a25844d190bf107e1d0496e86b711de45bc391828f125e255a147c96d0dbe249a0e5c489051d070685f87410d1626ac0e0829f12c226b437d89a9039507064ca85b50a7e0ec40e0901a935b48bc3a049ab934e102409687569207240c45e49a982de0e8a4d3c5fd2681265620685fb131f19142a148bb90ae3c541d1488b91761b84445490392061b8449e4989931e26224bbc7a1132a196c4bb496d92da400a4d2c779056a485a4d1c26d26f5263e372898e933f1034260499b8c3e1874610846e932f51a40b1883f29061044237496d92da41224cac6e50f41264e3728efe931f1b7c8634989a1861b8488c49778dca400a095c4c5025524ce499900692db06147a1446fa7ae11bc3708dd6917b45f445e4957927a402a177c2ef1e0d251e844892891d31b5c4748095019e1a3c0158a711816251a4a9cfb1034a3bd249ec93d2085062e0c58957206524960c98e6c8317062c4a94923924a3e4c0c08ec2877f248c1df8189030a393a4b4cf4b11ef0604741489b913623da20ed0031e86060473d43bf9d4e06047b341e983d20bfa1d9c41d077e0eca0f4c1e90609259608595268f331e647d1489782c6225a499c89d1e8d20fe0b18932900320fc40094b91e6d00fe01f8f3a92c739d40c08f3c92c302049a649599d6633bc7588cec92af062473b42f185e20262359c6b326b50bc6178892892ab08e43bc4953830e39fa4a7ce6903023cca4a6ce8f031e42124a3c6d726e6305249ec19b1f4d24ee72b81891f11248e83089231e9924e65c08c851702127c62b4937803e05d2499c13f239e1c9c9b54931926e24c44998e4d03263d5a49bc937030e060c0c58e58926f3abc0c281891ca524ce0c893bb1d2124c674493bb1ea12356333866318bd230646088d48e931d243a784a31461249e493900a925f507c9f243e588060f92495c1b5117d24a60b4853c924f22747c98925830a062472e4923831e3a12327c18f1d290736894864f039a1c1248fc6bf191d246e36c90ae922f3f34865830f2155244e26d82d90789242e5cd8667173120ee41d81d087670ecc0194909921624247bd82e32141243687290a905c63e32485c90905c20b7c7af4909a13a3dbc17290cc920f02040f749058336066478548d591aa3c8c0a68f4e920740640cd8f9692032df42518b7091fb104433b81c100fa23e244dc89b1e42068c0ce8fec91f73e9c0ce905691d3124420188e891ef3be447b8fb491f3100c94c48f7834a41da479c8f321a63f9c18690bc91e723cc7e883091f7d23ce185830f2159239e185830f21611ff63fe88e687c30b641f046218e4e07aa16cc62105b123be37a87ab0a8523b60d08ece869b3b541a68fe691d31b5c24a849108460f8a471c04b11c5239e8008edb034a3e52472c19b033a4102460c1511181073e10f82e3039d238e027804d1f79197e32f905891c30154115808291bf23747db82e51f99237617082e31f71236e80c81a51f2d17ce2ef85f291b33e840cd903c917f22fc0e848d7a2de1d643ab868b053523560a9815102923eaa469c3f307751de6028877891a33d0c36f8f4a8ffb1ff40cf819b1d9d233e1c08b1a839713cc2f481cb0105233636f8fca919708c411b830491933aa436f8ea4918b231477948c7a0161b7c80148c5869a41ba461c199033a3c02460c15702963ca245fc663198122f682f86df20c922ee7b486df1ec902e620380b891733bbc7d481a720c510c63908430916f10442a140b981fa02e2341cadd15462bbc5598ac3082e1a0a45ac763160522ce7aa8f2f03323b32065c0cb0209073e0a981ce8eef2cb43bb8b32915711447ed48a380ae0ffc041465b9dca))) (q (q (ReplayFast.packedGroup 6 0x160410284b7253a08022c8c20504010a7e0f5822f09ca1a3430f829e845f07ac27284c90b2208bc0e491cb0406149c96e412982522fa22dfc4a51105164e46d8ede8b2307ac27284c9045e0e8c99b91bb0a4f1ca439f837b06f21c149d38f070c7d12e640f83ce896b1fd42df819d11d908be117853906be12d2102c75f0ec6081225ac4c903d608bc25c899f01ee15dc1b881790a4e1454287888726d61c1425a83170745149e3d086e12016205c0cc8eec897316040f543c18eca0a3e3b18a84845f07ac11785150992406c2bb8796845f07ac11784c9051e1a54286901b05ef4b14949428f851e0724079889a851f067445e422f85ee0a3a0f5c1f103d6132420890bf106e1d0433b866d0d1608bc394865705e20d5e05f84f283d712e40f583c106ae145445944b98a1a0d5e0f584c909720d5c80d44b981fa16720f5c1eb110e143c28a8539099214dc25c827b0c420d7c3ac44b9906e149c37190dd0756164c34a41eb911a12e41ca81c9239603cc4c487410d161a3c9de81eb0d2a43748fb84950ba107ae3a0868b106e0dc426485370a1a142c17885910ca607aa44dc1a70352264c785488d897214e41af44b98972223480d837121ba05e2446c4b90a1a132429b90bf06e220dc371901b20d630e225cc4b9099242fc41b8527017e144437184f28973132428684b905e242fc1b8883720d64fbc27944b98a6e20dc25c87fc8cfb17ac8054527906e12dc4cf874101ee19f2193c527064d164e2c98a470b3e297a2c9c58b0b262912435c1b311391e560a9886a88ef1e5423b488b8b3e54921aac38106a9099e10f8266815b085c0564215842a4c1a257c59f095d11960a484648c9708543254471884611c20fec6c703f901ce0738072815303b405448839916127c62e483f87220e243324797a58a05e21abc70526560d5a3bbd4eb0b2a220a371c1f105e1167641b837b01790eae85f874109e60eac34580bf091d164685f9385122613ca2c4c589166615ac59e45898ada15a459845878b3a161c52885891489161e2c3859114d116765398a470b3a297a359c30b06123f02354d0bf106e4e0234ad1b90d52446a310c6211311197e36d950308fd1886445818f0c4110ee21d91171d8210dc8814387870e197c619837f17d1197e1c38b5288bb117419c900b022b235408a460fa2a6121a19cc60f067118e66c092cd0b8d156e2ad9048887710ec75b84351d7510ee21c843b22010c969d98f070649183e47b87968c03054409145c7a0a640240c48e808aeb414c80481851e91156e80e86e320a9098e118826288a71d2441d89390cce2232214c933113a39b40c78f3685730ae44a68f54857324ec0c081851d71098e0f481ee8423456c5d9835c80df06240374115a8a6318a047c08f022a4322047c115011e0ae423e84290422449413193010ff9084608a808f042210a4273891b08a511f68e18964857310a404784e709d20454108847d0572246a23ec08f09ce04541088453a7da4a944774429842209c41a1c39723bd098e08692ea8423098c08a889111a20844214930108a6023a108c429011e475c27384e9022a22440b48fdf08924a9429f855b01f202dc9788029004e5204359812f068619b423e81e30421156e5e7875a8853023c27384e9022a098c15cc83f0eb5098e08a808f09ce22442148fdf04c60ae4229d1d70ab510a608a808f09d222442149231053d10a608a808f09ce05a480d810d20ba4af420fc93708510ae620892890406197a14fc41126b619b2131c40d262d05be0808607174904b615c93b0811f045434a816f022a224420f812d011e0a7c22992a5289623442e38263113615d40bc44d9882248a214fc16f025a1ddc07d943d017a150429f82b8811f20dc0b7812d01f6107c08a84d9243e1b5c14f86f9011d136607d81151122249c49e860f25124c342e3408f811e183a14fd21f0df2224447e92a50c7104b620f816f025a180408a829f21924c0214fc115112225dc2ad808b11a2080c05b412d82de045445c88bb243e04b445d8115243e1be436b88b9081a05bc20f829f11224b3426c48bb9172103408a816f083e0a7c4489301097623442ad48b9822a05bc20f88910c1e4a2400188b3a59a156a096c45102591806229860089b344fc05b441f883e0e5c08a9536883f22e40b7811504e2180c459808b29ae226c0bc8175083e1362459c115112222e446888b2917305bc13892f10c064fb2459cfdf20350a7e14f80fd0c1d226e1b791c882df20dc0b74759877e1b84327c9232126193c7ad416f822a05bc34ad1c3239d05be08a90c902dd18e614f88e882df05bc34a87590eee24f408a89271122139429f922911361b7c46188b31176060431c4777822a4a948a988ee8eb31a540b7893d022a4a9430793ed11dd1a5608a816f072e54da32fc4bb0c1d05be4a7865f129e0454952816f0c02139448187771de218e6448875b0d1618e4497889a8ab722e4370889a82df253c08a92a50eb2470c3ad83a107461bec34a816f0bd2156c2a1860f0976476c135836d02f21ff24a7c11504e2180c3ad868b0e8124f620694e8924f4a9490b491b8c1e14fca7443df87be011247ec40d131d205e40b8f968ddb1bb43ac4601881a18044c746ed8eb61bf437648c39de6421c0d38fae917322e44618ed11f9123ee72d88fb1d92) (ReplayFast.packedGroup 6 0x1d8466c43df8fe204541ef84a5014a39ea481c903204120ce264850c8d331884816450d87ba20ca004c0090a6616da178c50d05e1146628c8699054124ee3d8813312730e045b24937906e1842499c83726a524be3a1868d0a660d1411b83a081a745a4069492b847619dc03f834492533dc43978f76924f15f490c43278e5a0c9a474c72f11d1210e3af884291a3249c0e8876b0ec62344467864d11aa31ba41dc83b1211249e3b2875f184632c45778c5d1d26097248bc1730c421f2495f900c91cf239c48b8fd5061a42da492c8b924521f7a063cc2927e6031a38dc71b19790a0e3b2828291ef23dc80247e382e613cc3e4c761160232f4618871b91aa31b2200c173080213ca285c4e703e21c6a200c4010ec20cc45f342838ebe142a056c217050602b40fc87c90fc5248e4b4900a92371cc47c74913906e231a2fac2270be914862648520921b148c05f84ec920739d40c68f3c91cf245c18583091f751c6e28689288d67239c3598fd28327064c72547178e1e1c6c38b49019ffa061c73a446d9e523d841878f6c877311b41dc439b82ce2682096c12d073523be4778ff890ef409c73a818f1e791c5e38b8be0831721dc0c589251ffd000e001919887cf03dc1f348fd8e6a51d247bcf45030239f2477cf39030239c2476c90906d60d9c2528aac87cf12041f348e9844a51d2437c36706d62a72293c86f1eba0b7c7b6429f853e149a24ecb3516722d345a5849d0cba243246bc4c91402521a290d04b09ce14823d0c8d716f9136626c87a091b73df417190a291b3132c27748d78b96240495446aba83605ca24dc1650a79097e0ea86ab04bd10063b0849a859715a416543e7880212fa1f2c3e507cd23561b48241014a1ab48aa48d195ca32d41108c54919f019461887651865231e05d95410179230e8138ffd031239d245fc8bf1ee641a40c08eaa917f3a1c0c281891ca110b60528417085922f630b86c90add0aa6262872105510f9e90083e68f9f02843b3454d8ebe2fe212ec24104ba1f3c454915f1f210a4e20b829306d21532446c88d110d1536373854c91771bec278401b882e006a342c287258d153637886eb0de61a142a648b9906e0f1427848b38e120b0c459435994de0d6453948b38d0a153a44ec577162d226e33392d483fb0f240fe488d85861c24342c73d0d09221e262914691071cbc39890d4902f0fdc1dd47f592c63ff2178d3db05e103268da80c88c7f15dc31f47f183a222fca0847a1995a15ac62c4797a00206a47ca460b8c160e7a266c4cd09dd1e3e03f8077097d1b8e3719002891340fc2448ee88e47482c37745f391b240122edc5db0be61c8a2edc5f3211a176c84147839dce40f40d28fa08e8f1d1c804475988161dfa334c38b0cd1196e1f7865a8e8f23947d281a31f391c8e2f685d7210d1b8e81d819b1f3d0e361c6912d0065151e12082c303aa541a17bc2f70a8d11be237895320e50ba65f88c5d05d22ef234ec69d18460e3c5d8426184c2098a332c92f0765196e1fe9080875b0eb49f7445581fa1e045d984548caf1bec276463f8e8e5272319c6b528f90d3e1a78a2a8c430d3c55c836b16c9178e2e885e28bd703f498644a380f64e6214fc29f0945178e95881328ba30e3c0994205840e0c8a0f5c20503d516fe46786648b6f1914135878f0689164637a934a8b0f1cf43194527853e3342292cb830bce17ac2f190828a2305cc3b08a82876705cc51587f1143902ce05983b28a17308c5cb8bd7199a114c5a4427590ae070413a832289e7334460f82e917a513662b4856d18a5128e636849d192508161c48204850b128c14082851db9128e77082832025123e07b84be891306947d1445d88ba401a237c46f03360664786446f9fd2067c76b445d9f46066c81f4453866212821d5c05100ae12421c8c1750ff90bde16282c316ad08be014921a840b0e4459341eb98620e145a840cd819a1be434987570b2103360f582f70a1a466417880cd08ba06da066c0cd05ee16dc1b881790a1e07ac94e8397045e1394237894b062a1c8c10242f783d60dc41cb85390a6e033411790dd0756114c15a877905ed0eae41b84c90a6e1d041d5868b0d1e1b8c288848e88a707ac86e88371346033494e8371072e08bc27384e508de252c18a82f701ea11d410288c712561222102c205150a1d9453942f78922144c0bc84b4819b07ac06685070a1a128c06684530a1a143c28381eb072e0bdc46b87fc88a70334286850703d6114c251c2f109e6117629c85370a161434287850707260de41b890bf0e8220dc48982490d161e0c16883230ca613fc9e64453819a15dc2e241cf8eca3172092d5390e8103360928539099214dc11781eb07260e5c1bd837906e220dc86e90bf0a4a49ec4d18249019a1b8c274905d209604bc394845d004e114c916865a819b13cc0e783c5019a10a2092c52503d616044d1857709ca139c1cb85390a6e08bc1c9837b06f20dc4237894b24f6073c2518515024a0ad427f8779126a1ff2092c4e509ce0e5c0bc9217024a1072251c22f0b02139c2bb81eb072611bc1bd837909ca252c93d81cf13460e5c2648797083a081414f41cf8b0e1d2485390e31f16446c39881ce88df1394264853709b2149c12443d987b200ca14fc5bf1106128c61f422f83d6103441b934a83d708bc14f846f03d6)) (q (ReplayFast.packedGroup 6 0xe0019138818f0254aa183a2814742fc39b40958f1a0022019c223043a4262004c179001200cc1cc8393046e0254400818b1fea059c05184e1005e0084013892f0b85028e8258ff502ce00b408781cd0689025600480fb00660e4c051800900660e4c1378742806700240bc8033012a472c87e839701fe0cd40e480c71206032c42b92290382454c8b4929f0e8649ec22c894b01aa0a740e840d58eca1dac48488ed0bda236a065c0c7012a00241cb82a302f2032c8b4883724f61d0c46889168197002404a83970a05031e04a800901fe0e5c8a980a3a53e02f204ac033001205e41cf80950fea031c1bd80a3019623dc28792e30559032e0bc873303a217b420e8837096e164432285bd2456050a051c39f06f6031c42b803302f202543ce87f506c6002446082751276028c47b80cd011d028e15181790b061ccc0e885ed0be210740b88f950206460c7f0804b0616248c32d8bb5179a2aa411391b1034a0b2c05180ee818f00cc0bc80950fea0e7c00485c306f6031c28788f70e6607442f6841d106e1ecc87a40c782f21e74021832301ba1ff204ac39f001203ec2ce4033801200cc01fc0ff055500ce825800902f20e7c019809504ea00fc46180c705e220dc04784d9127640fa063c1792096062429288b7249100fe8258095073e00fc00481790e7e031c8b784130db20adc37c85c103961ff2063d04b02f21eac09784e1021e0cdc26b86f905361ff204ac39f001200cc82581790b8a170c28580951186062445b8524812b170c2e2904b073e142c00481790e7e025415b86db0ffa121406381ca812b170c2e284c920960e7c01f850b0a1a00241b186f50f5604bc41b802f0042009c94083270fc6010c324828303a100fe1bd839e806709b44894017a06240140c38e7c801305e424380950012005c1ca803f12b200cc065833f25c61cb4915929d0eae0dec15092490d16215c0bc84290f3a107437281730ffa035406b807b040600ac01489230c76226457c8ca511de117c14086c3168a2cfc46a8b34819700cc243800902f2025400b839512b200fc15080cb083a20dc2db41e7a67e1e3c1a240cb84d61e7437281330196045c47b85ed0702307a08bc9612955032e94e841301aa1ff2019c487001205e404a8017072a25643ce85c50b860a8402183410066032c07b87fc819700fc065841d0dca07aa019c959054222dc3ce804308c600fc214841d0dca05cc0f5809b006623dc39785ed1246267417d90f4806723e428384e50cbe0b4423880510065010e2f1869d0eca1d8c467838117d1005e0048095090e05e4400951b04d64b8c396804300ce05e440080f30202472c2e280d322d2128c80d824b0d31002604a848720963fd4017802d0042009c267810f002e0e5408b807904d64b8c39681cd065a171441b850b25ea00240654117812a005c1ca8ff5021e133c016802f02ce412c2438179022e215c0e6839b068a4ed4040821304661f7c41b85b7078a0cdc80d86710b82150c1f1817308ce238c37185f325f21cbc80541cd867e4b8c39683490659045e04a8017072a3fd42678027004200bc82585c306f620dc2858009022e0e6c2b18bfe822f170c2e2817920361ff424585230e5a1f8a00bc0951fea043c010816720960e848e590fd068a4b8c396832d002e126a04ac1790a32025403d807900ee079c1ce81cd0746040407987e11192215c101901b02e620dc14a94fd0382118c3938325253a143c08b87df053a405c1428b09093a2d1214ec7310e66414214ac7e1053a16f49a092ef05290a760998857041e05e42e0872509920b64a7b82ef0fbe22e4a3f88f30f421b0c3d883812045073628c8487012a079c03381790b8a170c1d1810101e60a7410184a319121b4c8fc83dd0d5e4ecc32f84930846109c2648533039a53ca14ed01b049605cc81187312085092e80d848303d6178c04d829d0cbe092c23183d883cf025403b807900f605e4825812f099e043c0f3917904060e8c08080f3066e07049a08295055f164c37283b0852b05e40b9894b0f061cbc81541e7812a01dc28c839d106e0d8c09784cf004e00b4017807903ce412c033848702f217142e1850b0a1a080c3ef83a3020203cc193820d052e1f8c14183df03a20e1c87b85ed21f5025628c848702f224dc20083a3239643f419a81c9037e051c41b84c110661f8442b81c10cea406c09989290072252c8118877202e3e6439f804b061e22c436b8953012a0abc13f8295129a23ca4a9d0231f320c3c025901710ae0704464820f11e60a144a6c0a9216922c62e08725099222c487a494b82e624ec399873121f520ce2608179120645a433b901b02e61884399903086d70dac1b38aba880305e42e285c30746472c87e8335039220dc260883309161324286894b0a4619d4811872d20361002419c83302f219d480d878302e61cbc399902a9297143429186750e5a406c2f14929a03624a20c4c17903a21ccc0c4904c8a33121c28c493785560e8a0c4ce7d0312401228cc37b01a6472c1d244838db6120c80d81ea890f05e428c9153090e252c49b8395129a09ac39387570d26253e15087fc929b16744a54937926e0e8a4a5c39d001e0e8219bc725066e53da494c173123724a4399891a8a3324dc4a58487074620dc3c081790b8a170c28c87fc92970dec1d0493d9556) (q (ReplayFast.packedGroup 6 0x80464b417b82f60e841548abb0ebe2af21d0c54d17f50aa60bc856b014a39fa046c7811346023405e417b82f60aa40f3c56b03cd0aa61548b7b18de0e8463242a98d7e1d7c3cf8c4882f705ec56694ed159505ee2b5817b15b62a6c58184c50e2622320bdc3890ebe05ec56c427582f20aa41d18ac916022b5c55c856b04e90e8e1d18b6517ee30942b580a503aa403c73f81ed005202ea1d1c17304820ec422283a119b20e8c65043b197522e148a583a387121a021d0c24103aa0b0c3178444855332f460b8c5315c62e3414a8cb284db14a404787a902e604cc1368c1715c62e34a998cb284db0aa41368ac908362b5a154cc0d08362fda136c73b048244d4404880710161f543b6826d188e31841548b7684db090444380a51942097c5c2425d8afa1d0434585f70a6a14a412e9215011e299452c817314ee131430a870723c21ea45158a1d0b361bda12ec53504ba15f43a0868f0e8a0d8c41b85f70a8209b41d081730d7e47841bc8a2d070e203453343a184da0e6e2be87410d6e1d142fb91e10ebe15fc4f08a7714560e4e1c49508870f15f426581f3235a41749c0426d8a6a09742be87410d1e1d141b188370a822a14520806506f2282c13691ad099607cc82e820c84db28bc52e826d14d2131420b88b284bb097452e871315090dbe25e868f099615749d2810d221e107a1b6cf371e920684763426b8cd216fa128c74704a209aa14bcc7d052e168463e436187123072189c71506250d6e35286ad13c10d5e5b3837d15750d2630b86c90ef9079e14986dd03cd0d063af8a3c84031e7c1008ae506fa2e3a14dc47d272a0a6a14bc5a9052d0cb6827873320510006000853c864f00041b043258002251a18ac00108a90986000826085e30004a4c427b800209ea139c00104e50bbe000931c8133000404c42ed8002466a16cc001240d0b4600084e2859700049b541ad800206b2160c001235d0ae6000870485470e9c1e742a1907a14c2095c38102550a7e1b6911e853b13841cd82ed22f10a6e47b87330fe902c6000948f26f602c214bc5a718e10a561c48252812b031c44190fa8013002404a90ec85071bf429090f484eb0e240bd426f85820f0a136c26d14ba166c534426d8b42169c52940c98e9620fa03cc0bd26f601e4064426b8e8e1e5c4728f9c83fb105424f81fc84bb1c3c38c8a5a8193523c05d80bd052e00a4064425183461e5a0a1d48f028612d2125c6bf0d962932122c26f26f5050e0a1936d028902d607980b4841701fc10540b580aa02d2108c381086108362be86a8841702044364203843e10fa100c3890e3907c61b78244800300040f841eb89721da2000c20b0afa000437c86930c3a1a3431191530eba080461492d703da07ac10186291619082e34687430afa01dc30e861f0cda4f9c1b892931b05080e72187511c2d07ae6db87511b55079e1b4825c83af01b403384c08317062c81b41cda3421664191872b29e1062e7418187201504b603b83a0820b2c0c6378c3311aa32fa060c38b070a2ec2058c94f07450236251901a80f71214247407786f2000e06081050316000c8ff915b0422023403d806700ee02c407c826b0259070697880bd26f61f5a0c5c18b020a000c0e08165025e0b5c0e5c37106b507060c5904b020a000c06091ff24161ff426886ee836f210c032418b8316472c0828003018247fc90591c122b63a8c1ce418b820a000c1b888008313240481041718e663c4a082c1050e021a6c8e98002820b000c06081050aa64cb40b890fd2396062444f91230cee17142e18315036e08348e0818b03ae03fc1ba82bc836f538c901872d1ea64c2a0c4c1892741062e060839c82e304142a9932d1f06030400181710316227c89185c50b860e7c8c293d3046e4a7c3a18aff099216dc1a880d729560f74492418b84a2062697282d7154d05c606083a0820b03043a240ef86464ebc10540c186e2000a051c6e101810256004873321a10026398872f219d000e004878d0006002482e93a520d64a4c2ab807f008720dc0514003812a4a4c0218003072e1d12021c009008618fc0048043020a154c07741059002154c49840438006002402191711345010e004878d0012000c1bd83930aa6155c72a88bf008616e4082893b011e13ba082c39304ea48ac3d592ba808700242a98e550086000c004855307260dec85f8e550aae156408282b90c6605c40c5818901220374220817483171b0c1c4829e83130d5c23f41718dea07ac12486df0c9d041608184ef106e267a06bc07f01020d12001c0950012154c00180d701df45349f6935281af000c1bd89328007002400180d7230a1e3206bc0090f1a002406b85b90006154c1178857020a472c87e951b26822264135872701dd041600180090aa6155c06b85bb0b7205c4082811709dd041642b833f06821c9c9158f531de205d408285e9290105c611781e70f1e0f5499f8727069203be5ad88a481af025400180090aa6035c1ca874481af000c8c280090aa639541df90bf00860cfc06b86e50dc20ae491a864e81af010c0b981eb224e4dd4336864f127a1fc2063c72f0e664362001c0950012000c1d194d70aa64fb2001c3a30012031c06b85570aa641ac87e90bf0c660f1427790fd268206dc00140d78012155c2a983a3018e12c427740d583223cfa065c40b09e9) (ReplayFast.packedGroup 6 0x1e340ca85c503161324066885922721d0435a86af017e01dc13d81430a1a148c336872d0cca072c87e8459072a0aac8db835083971494242867d0f3103360ca8745019a01dc0b991331505065639289ac8317072c164921300ca000c0a1876303290626264890c830f0c94195418384e20cb20a1c00b06b1031e25a827b06d9030680490350306061c7a48e8104f6030200bc01b06f2031c00b9536818f006c96b868b2a1e0cdc891817906f220dc8a9803521fa472c0fe84590cee031c18881e8818f472c1cc951b10ae406c07990af041e2d14058c2850b25005e00d950f270a0cdc891817906f200d40e880b11002139c00b87330e5e06240c5829d0cd902c619b912302f220dc8a980b08183183c25a401ba246000c19b81d102f200d441b92a5003603040a190fd2396094413888912a6e40f433a8395018d09464488725253a13241f082ec83fb445497787250595050e41b8035066e05e400181d1069209440fe838702860a6a1c3c891253a235a0fec1fd0a2a473a1a4c003066e05e413d8250866f43741898a6f03a20c4c0059512862701dc21942938ad60a4a188c03f07390c0e089911485e70bcc168402d9fea08cc01693b885fb0fe40ad8774854b103c3bf428d8872063c253947b02450a2e0c792df299d09f6228951084eb0c0c76c426f811a15f42da83af0c1a182437d934502ca12cc097802f008509b60de81bb010509764c88979123212bc5144243826e0c4a0fec2cb238906c6001800a82f708ac0bd41af80a64a0a093c4c9066d006e59991231646002c8a9803515162c541b48241226a2024405882d0eda049c00d8b44824f15942c493850006437200dd1e5166e554494e8b3d00362cea006cc47001a312c3af8c48801b049c8918c4917da00345dc8381003a17dc9c38abf188a311c40c8b6c801b28cc8918bed024e4854620895d060e0d2c915808916da2cbc61a83670019049e6238c490eca310a01ac34b0006470a006c59f08321b3c062844304860e1414584af1012202c8bb80e90fba20d43d684c7051a222c0d781b1042e0fb40a5827c8017215c00680350016536c531400b806a104c100800d253a292c53e800b04ba12bc53681b30b66249a01ac00d0016295c01a8a4b0dae1ea450d88372aa2454c51d8a6313be105c262859b29de0d5201ac00d14fa29fc01a8a6314ae1d9453685f714ea165c20c84c50e26002c2be93850a9e28142c3885a806b29f490a876514d9003600591230c2e003401a8255048207f43888127143a0d2c8e187a92456281c1a785830d161aec36b82010e120b0c526826d14b209bc8df8a6484df0f2430b873d098a106444a9305271a20c4342867884db1ea436b8a4d24560804a698a6504ea1ab43aa412783fa002c01a8241001a185c39e86bd0d4e049c94e8413040209b450887b70eaa4a9c50a87d90af244dc20a8a0e84db104c100929d0c2e0104a69826d0eca1d5452f426d948e0974522412783fa198c01a800d001609b4137834b0f5248ac36b820113fa0a940938a49217e15f43b28a4684df28443b28687142d09b601a86a70d7a07f40058241001a185c39e826d14261d344389137082a20dc507426d88ce470c3d4868b237a46fc2e041fd801600d4120800d0c2e1cf40b98a1f0d4e470c3d485830dae293c0fe8a5b0b4609b20fec7a90dae293c915820129a61d545334035806a003400591530e7a273c8e187a92456160c36b937d13aa07f44eb80410b72276c12e89d883fb168c41b89d2801b1c7c006826f04024a94209858322a627844f189d70cc620dc4e982fd03fa275217ec6870eca276a137c00d001609bc8a989e284df07d4364871f006a191c4388879100a1dbc3fb8310806b454c4f0400d8e3e185c005873d0482003410086c903ea0dfc41b82fd0d5a00d413783490d12105c20a8a652aa229321a4c76f0fee48f4188426f83ea09ba01ac37f048205cc152803507ae0d8c8b48a7885fb07d451e8a3f04df191c3ed8810801b002c9528413001a09bc17e883714650bf617e894913da28f451f8a310cc615c217ec837147a28fc3b28a3684df09bc1a4921505f90d2641b8a3485fb45c42dd8a3d147e28dc25b8749011e14aca6f426f94a645c4519400d88264a9400582410e7a003413782fd0fce002c39e92a5082609bc17e842f069229942bb85bb07ca293425b874f070219821a4c73d254a104c13782fd0b06168c1a485bb0fa10d263b28a4e85fb160c5378a5514be168c2dd8a4684df4a942c18413242a27b45298a650b462912006c6ad0482185c006826f0ade20241aa426f8d8e1af4526868714dd003620b84130c2e1cf4006817314b61af45ac400da54a160c20987d30ace1314453400ba24628a48918a2b145a002c50687a90d1646f4006400ba246454c4e88a2b145a198c0058a2523be15f49c285f706c627ec513833104dd002e891800a84eb20dc51e425da2a608043b289e30d4e0974136c837147d09763f7841704861cec3b6834910ae29fa100c9cb0f7d073619d81cc82f721a417e408d8a6a15f42fb88370e8a0d8c3a086a10d6e09748f083790a821a3c1c3868b04da09d40bc808d02f608045738c1b197e32dc2a38b90840314d42be85f7106e1d141b187410d421adc12e91e106f2150434783870d1609b413a8179011a05ec35f875f1832))))) (q (q (q (ReplayFast.packedGroup 6 0x30246068667155e30142178a2302f215ac0529055023a39fa063cb29018e075c59140c79652031c0e585af035e2caa0e5c1f1163a16d40e58b2a83e32c842c181f1163e2ca423384190b924e7c42e887510ae28a445085f71649031e0f88b1f018e07f42cd8b2083fb031c0f88b1f22c6169458e40c7a1ba080459481790afa02348ef80c7072a0cb20f8c1cb16561c940f888af164507c60eb8b28819b16e40bc80cc83af1d9459341cb965206be3af8b26818f18e42ba811f018d05fe3b2814282fb1d945424177811a3c620bac90b032904b616391d705e20c7417f4121867653fc191872d23ad047625180bc8233199c2bd408382c6020a00fc01f04d9045600f828881e3007ca9040c5803e0e32059c01f016502c600f82fa8107007c269406d803e52ba035c01f06ed01a600f852e80cf007c23d4057803e046202ac01f0a35014e00f922680a3007c27f4025803e1372011c01f09a90086041801f80d2019c02b8021003e0144029806d004606fc0788025097e10940584025804a03c40908069041e019c01181bf00aa01ac06282bd0259031601280f104d60484368806900ce008c0df805700a2014c0e587fd21be24d406282bf084a1184237817d0bce26144ba89990b5a250a078c0230651031602a8553126902de06685c2804b01a40338023037e01440298021003e0e42011c055004624d42ab8553011a00940368042816305dc3fe402380a207f402a85f90bfa009403680c5016e0154010801f02ee008c08a85c88047007c010817701e202dc02a85ff00ce01a422d89711306008c09080b125c1008e033805500d2116c2ff81b312a212bc488922b00460e044a040f180d200840789387025d03c607884f7016e01542e4801f004205dc2ff85f90bfa4d148b7874501630144029839701620abc48e40f180aa00942fe806d0bf203162658042816f01542ff805100ae0d448de4055816e01541d5806900ce014402981bf03ae12d48928934816f015424c91bc80ab015c02980c50a3e01a4033806d00aa06fc25f80b701e2176c4c240f18b4a163c4ba40b780ce01b402a84bf00d2083c0df805700a6031428f8251036a261412e897480ab03c40368067097604740d7825d12b6007c10780b7018a0154010805100a605fc13a8fa51db23f0c7358175050e029448788ff0d2e07c213ac0c500ae01440d28f1c84bb031402b805100a6442c13a84fd1e2e06940bf41af823a01b403380f10976015c02980c50a3e01444af8971131609d424f8f1b034a3c3a08ec05700a6031428f811d242a06ba078c05700a6031428f912501e206be0d7859b0b4a25ca0d7c9710b3e260a078c05300a2007c010912502ee3e9477581a52081031641b820f00d2019c02b8021003e014405b8285052606fc303860309220a6c0bb80c5035e03c43c284e90875031600f8021053605dc0288057052601a403381bf0c0e12440d986d1254a1bb412e8535011e031214dc29300d2019c0df860329120a4c0348067037e007c010847902e90a4e0298051096a24d414984e706dd0a4e149820f003e014c02884b5126a019c05b857311f50a4e0298051096a24d4034806d05350a16034805100a601b44b58285096a24d4149829b8a861184194429380a601444b58285096a24d42b9820f00a601444b58285096a24d400f8067016e0dbc47d428592ce01a403381bf0c061d7c4b78125011d03164c5891d018a25f208ec11d130216944c6425180ae014c83f8fb3211a0c0493140b180aa014402980b082ff015c02990f11fd613f487c417d922a24743b28920818b031402b80510ac1008e02082850da2008400f8023004a014c035806d0cea05f44bd890f12f225c44bf922b0cc6407c49f417d80d61b44036867500d2019c02b805100a609440bf82931fca3c240d390391e1e16bc0be42938c860a4a0bfc0410da2008400f80531232261c91592a5128a16bc09b817f1f390a4e788846b21ed09ae393826a8243048434b82d8850b16d41d5425180ae0154028825084d70b3c77142519dfa42ec23590bc841f002c47888f50ebe23aa0d7c535035d07f602987fc832b1dac3a085770ed606548de81d0832b07f40bc8b8f1412172c2c5800303fa2d9c0ca904117560e149528b0a83fb478c03241cb918a24141a64195871216548204189802e297a08ac0cd129203342fb80cd16f2065413d857d011a21641da811f0b6616c42c1878d03121c3439687290cda47840e5891f23be4fb49c3891306c607f41078115186631bc1498b02822b19b41b08114841f1d7c23b820f18ca0aa4022420f8cce4154828856b0e662dec3188acc83fb07f43af8c1b196e2e441db8ae683fb306465f916115c90456821903f0ad604520e5c66d02e6178c04681ca82e305c446141cba0861cbc81e4195819a47840668949019a15f404685b316f206542fb827b07661cb40c44195819a2de408f85b3032a1d7c517857d27da27949c385f714160edc53d4195945a15f42fb874122a64e1453c89e3076e1daa066c0cd0317002c093c14307821442066c0cd0b02062c3c68003024e06541be81050f9205ca082c7650ec604120cac127000609cc06685810aca062c2c1878d03a213cc174875f17ae308c658825b10c248f41aa81950d050326064826a832b0df4001412780061fb409340cd8e8a) (ReplayFast.packedGroup 6 0x2c4706872f0cd5052608d8df702160c7418b82d0823700c470183f51bea04b46de83070c36185c089881b0f9607ec0ff821704fe0a1c6e78d1901ea11d46b8410b825a36f40188e03060e186c30b8de1043207ec3e38815021605246fb410b860e37840968dbd0432186c30b81fb0f8e00c470187cd11020544706810b1a6e1eec0ab811b1b4d055e30d861505c6076a085c0311c063784183861b0c2e04b46de821903f61f3444081511c1a042c0ae81571bee04bc205859905e608d431a94b082af0c1c30d8617025a36f40fd87c7102a00c470181498c32185431e412d863e0c84096815d05721324178412d86323784190831f0062380c1838d3723aa04b43fd887d029237dc0a88e0d2686099c6d341518c2e185439a822707fa19aa0a4c03106320c7c1908d371bc2380c30c861507ea0eec40d880f0f821e6c1018da70cf6524415c84cb02f235c2096cd371bc2380c30c86150f261eec40a82031b4e46ac15c812d0c7a37da096c4df2291044e30c86150775017e11580248067144c6fd804f00ba052c1f894c0806300c46c68df51ae251c40d18e088063058c0188273025900c602f8d37060e017430d861502a238340358dcf0226203c0a48df709b600c41778da70066378417181db255e461a089c1511c1a017c69b86150f361f0c6b885ab0a12044c6fb803105de369c1018de08227044c9b48dfb0b5613dc30c861702920fac417415182ae05646fb81491026207c0a84159860e186c30b84db05de378411381fb1b7a0c7c19082b882af017c69b86150f8e1f343c987bb102a209c0a48df709b60bbc6f082031b4e00c47068151829616ac6b8414b8c32185c27b85131bf60fc41e74031881201ac2278789046a00c40e3806d04f23f6a0a4c6190c2a0eec1de88d307d210bc6ff860708b1017e02f81491bc2058c10c814a80bf412c0b183070c36185c02f87c503f6052e6de8321064d017e0a482db1bc20c1c8f8805d80ba36340a8815902ae052c69b8e031bc2355402f8149862e0c7404c405f80ba36340a58d5502a234dc08581591c06017c30c86170c2a25949db84f709d237eca548df680bb017c02e86190c2a056c6b883031aaa05240a68d371bc207f43e1880f029e0eec70184e91bed056e02e861b0c2e185418381c11c0605540a7815b1a6e35546f083191b7a07ec3e387bb20960b6c17c81f083830c1c02e861b0c2e07046aa8149029a34dc6f082051b7a07ec3e387bb1ae207f630d86152a8621fc0fe4205838235540a68de1029234dc0a3831b064d07f616d81f183b6369a0e0c1c103af044c6b841c1860e017c02e81470c36186430b912b26d2468c27b8dfb079e20943e581fb1b7a0c6418f8de10132054c69b4187830e050c001807725664a6c34e41af844617920d6d0331cfe06347a34187802e050a0bfc72b05a60ae209fc13f02fe2a148ef884282ff04fc8ef817e82ef002c1e0413f827615f409f814300160a3a09fc17f0afa04ee09d84150d82002c1b8837b06f242fc09e87e9082a1b04352875f0e7a27945058a7b04821854a15889a827b28b44f18195150a29e439e82410dd22024a86413b949e002c3af8a50823b063c99441179e520b7c79240d7870a10642cf87550de21b9c37586f3284502fe99d872b224e0814904885f058204fa00ac015289901e62e388c70ae9015603c915700a901e68f081b680ab01540328717017e478403c912326ea05cc44f8371253e035c87393ab06ea07b43b081c10286316457582211725035e0b980650d8a04cc8f085d10ea622b443a932f25b102fe03291e102e6227c5a740798b421654656405586e201e406b8055047208ac08b4055913e01e406b84c90e520ae416b824706e2015494f91e1224604748ee86b7017e13b487a8283030e0f742e240bf8e5202fc09d85230f5604f208ec07909921ca415c82d5113e035c1b880550a6e14e496e80510412045ea9a92b681af01e4264872905720b5c123837100aa227c3a1868b073a1ca426480d712563fd495b8653045a0f6ca5588b880f30dcc1b891e1253e1d0c348868b00aa227c08e8079154e1bf43818117073a0e7c15a82b72a8604ec278820b268104ee05f93791e3d045e38186fd022e24ac3b884f1017e194a03cc371113e4eac3a1868b00aa04ec03c86fd22b104ee44f83712756478494f87430d161a4408e80552a86456437e870305ba02fc2788403268104761b8835c80f30b7430586551256101412483a480ab480c39580550359011e0bb857d02ee04ec08e842f008e4a94005807710ae4a4c8b485030cda01e2023c13b008e4a9409d807722d207c40d7407989ee48ac36c875b00f215f400b80770a5641442738271100105de09d922b217e45bc95293ed00164e1442b87450df6000c514866d06c648540bb811f03e2075c2b58ab118260bdc1758b6083e319743318c2483af05e482a413b823a04ec60192a50b0616d42dd81d118321314516800305b60d5c3c58172827707c4233813b03ae0744516882b22ba1ebc55d41f188ce04ec0eb81d1023a20c42c68a29112210cc03b8a2c827704749158bb50e42485460c8137035e13142cd83c90a0a211c41a813b02e5075e6018c19023a074417a81afa46e28a208ec413181e04740d78c0683970c4c86e41af8eca303208ed2ab242a15f400e85f7181e)) (q (ReplayFast.packedGroup 6 0x84c0268d3707ee0fac0128e0d1bf61f1c08a89eb0f7637840ab8da680b3014c01f8dfe80a7008c30c861511a5013601186190c2a013440b8e0c809b008c30c8615077610440b4861b0c2a01841f983eb1bfe37ec02b8dcf007e363401281010f8e00844f587bb1b4e076c0ec82db04aa095c0538cf8807f00146aa8199033a35c468c85551c1100f60188d8c8067186430b846b079900c600280311aa9008e0028d5500463634018c19b1be9008e40d87cb004600960028d550c2e0fd41f983f707d6380c6ff8e0d1bf605b408082a5022a27ac6de8de1042a369a011c80f0f36205441c8813103e00f40028d550096186c30c8617004634dc08493290ece02146b8802519f2021c050809f1a3253840798467079a37ec1e5848d1c1237fc25385cb0baa072470140258046203c3cd80051aaa34dc01e804b08ca35c440a884d00ba183ca6b8d19004a05ac6f082e31b4e09a46e7822301be018a012cd712a2210bc3078d19076a186430a84490b96009470185fd0c0e38246ff80e10771009622485cb000a355402e85290a5a13ec70485f909e9008e011810d1ae1008e0b2881b0f82203c09780231c0635c40128cf9007a00146aa804b00ba18648c080311bfe14fc00f821300e5009616d861b0c2a03e4a6b951104aa07746d381e303c214ec0594023807a00947028165102a213441c880f000a355402e812f0066382401885cb0bfe14b492f8dff09fa10d439787331bf6173c7068de11b9e10140114033902a21340028d5500ba13ec2eb852c804b203c0028d552752009427d8e090bf200c60028d5500960174155803f01b2373c0318223043a378417c8da6804b2054426805d0a5a172c19e85ed1bfd001601880251b1a00c4002805f1c0500160198031000a37dc02e83f502262054426852d09ee014a019c031137234dc0028df70c2e01346ff803300b2380c1fa85d902263824409880f103e1e6c3008d71020e481444984f7054637ea02cc031055a016a026c0310bde177470182ad1c1100166b88031137234dc01c80051b9e01646ff80ed00ba0c0c86d9465240a36346f08e0309ee17bc11183f90162214c42887c110c607dc911815702a237ec0268da71c1a36f40e2865080b30164701803100bf51946b8405b8bbe382202cc0051b9e101c02c805b00ea02e40b08de10446363401889b91a6e00cc074805d00be34640418dfb009e0fbc03e865909f2172c03d8e088107017c68c848d012235c202fc0051b9e101c02c805b00ea02e40b08de10446363401880e900ba01240eb814509ee01f46fd83a91f5a017a03ec6190c2e0fbc0f54075807200dc69b8cf902ba03f4010405b80fa02e202cc031004b0c0c6b840058c36185c01284070206016c6f080591b1a057c28e805711c2084c7068dbd000a380c0a8887b0f8a07ec1848df4800b00147ef40598062014c012805b1bc2101c0028e030be20162002c10302c6020c02b88e1042608c47068dbd000a369a02dc23700e90166012840701d613dc02c80b107fa016c70640b180ba14b202dc32f1a6e02c4012861b0c2a0fbc6fd805b2622369a02dc3a90c6e18d47ed844704c101662948025080e03ac05884f700ba214c425884f0f82218c40f87b502a2383402c805b0371016669b80b10366009430c861702160f3c02c80e31bf6055c67c83a91156369a075c4f7020601740ae80f100ae00844708de11c1a084c1188dbd1b4e0014701873507fa0a840a840b1804a040c20380331a6e057407880571bc213a47068e0302a21ac413240338302061467c8d71059a3812012c0f51bc200946c6803301ee13dc07580b11a6e06040c28cf91ae2381407d845681d736346ff8e030bde0fe4075810b9c06363402e852d109e1ed425440f78062014e0eb8144806700946c680f51bc237fc018805d0c3618640b184090066383411c895500a6346407d804919f200dc04380f7112e05044b281071a6e200400a40f78a1e017e0d08e088067058c075803100ba186c30c822707f6017c6d3823100421de407d8d1919f2012401b935f010e00cc3b381070281017e1138031007600cc44b8d70804b03d46f0803101ee380c204806b004a017c70685f5046236f46d391cf000b00ec30b8615029600cc002882481ef03fc0af80f51bc237fc02e861b0c2e0fe407b88e1004236f41098239046201347068da702a200ec43d888110c6018c3e2824f01c207e467c8d1904fe512207bc3f902be00c430c861708160ffc7068dfb02a221ec40f838281eb058405cc031216635c2058c9b9006304b46de810b02c237d408d8df70062084c10d82171c1a373c02980ff01ea02e46c64031829234dc01c811b1bee042c0b0812d1b7a01340188e03060e017430d86190c2e07ec3e687c50f96209c058823301ee373c03a8dff07f24d7c3ba8cf901b203844518d191bf64c0423383cc80eb101c081807481ef042c0588233060e186c30b812d1b7a07ec3e281491a6e00e408d8df71bea01340188e0300ba1e1c6ff84070a3a01d46c680f70173067c68c40b1860e186c30b812d1b7a07ec3e387bb023637dc08581610062380c30a8da70c96095405883f907fa37fc70680570476373c05c825719f102c6183861b0c2e04b46de81fb0c2a042c0a487cd11021f2c69b8039023637dc0b0804d0062380c02e877501b2) (ReplayFast.packedGroup 6 0xa409781210dca178a014c27b1f4600a40a7904d0bfa06a48294029821e00bc0258037005202a41fc83ed20aa41348238fc501310046233860709020044826402981ca172c025803720ce029474581a90062412200fc0130076001c80a80f302ca0aac13d8fa3009639fc01b8397073200cc819872300720c8c0a68219003e009ca7d80cf00a20acc1f484b310de519c0739048803f08641cb90330b96059409782db06661fec3dd8c27201e08c400f83e90a7e4134399921c800f03cc0b2827b000e0e5c14880cf0052009c42081cd025d001e07982ab04f63e8c73f8007209a17f482981a9207d001e01b827b1f4603cc0b282ab203a039401e90490b96012c0a783f9007e1dfc3ac8405208a411c21b83a7000d00fe824901d20aa156c11280a9095609fc23392ec807b172c02585ff0c0e0a94829904d20aa053c27d88e880230044823403b802609ec22e40398d663fa418690d680670e64813402381e60aac2af928703e500860798165085604bc01382d72592033a009c03d1e8e39fc0c69033007210a40798397072a407443b903f0042004c82a84110195004e21480f31cfe3d1c01c803d031a40cc1cb901d072a21dc81f802107d202040098fa302a6039401b86e10e62161493f827f0502013c80a80b5208d00860a9822301ca0084011900f04ce095c3fc87ff0f8a1f9412c82b1202a1b8401d4023845208d480a905505021b843988584802740fc025801303521e12009cf47085239fc0c69033072a21dc0a98397203a03940098039006e008c2fe904900664132009c03d002610a201ecf471cfe063481980390852051c0af816b1f4621dc0258109007a04e43d1803f072e06bc80e403f807e10a40b6904d07f20fbc82483e7208d00fe0dd8428807b10a40b6904d02be3e8c03f84f709f613f482985d3208d00ee3bf9054807300e477480db007900e608f809d031a40cc21480f3072a00e443b903f037e0c2c0af8fa28073047c04e8307085200e4826803b031a40cc1cb8395203a21dc81f80e50e660c2c1c7803f1f464bbc02089c68073172c08f809d031a40cc21480390c0e17f48248785072e0e54073901d10ee40fc3728153044606a47d192ef0a2611a4823403d860e047c04e84291dd200f4024904d0bfa1e140d5903e8093047c04e8307007a3ba40248429007600fe0aa85cb023e02740c69033085200e41cb8395037a06ec80e8877207e088c39988fd0612515c82a90150eb2411201ecee90852472c87e903f091206ac977851d20a6061c28790490bda413201dc4f7060e04dc9778fa28067088c17e8733254500c62ff9052804b08bc85f81ec804712142ff90fd091d0056302835e800b008c6fb8031007e36340028cf904fa35c2002c0531c0600f469b80251c0a00c401f8d8d020201340028d55021200ec025805d0c36186430b818f023a00543c88085010e207c68c848d00660342012c031004a00fc6c680231bee101c2268458804b172c0298e03009a00c40028d5500ba00fc6c685ff1c12069c68c8d71004a02442468dfa80a7014c01880591a3200146aa84851c1206a46fa4059806200146aa81a71c1217ec01f82771b19014e018803f02de363201ec0231bee13a47018031007a008c6fb84eb1c0a014c67c8d71009a00c420380051aaa017430d86170c2a04040b2954303a6008416d8e090426173402c8da703b61ee43e187c510aa14b41fe8e0d022a1d646f082151b790166109804d007600146aa804b00ba08d411982311c1a37846e780e511f9014e0118df7006211442f58d70804b0fbc33f8024807700c40118df7007200ec01b8d371b4e33e40f2803d807e3632018c03d006235c2019c46707a637ea018c0311c0605b40298cf9006614d422440538062380c0118df709ca38140028d5509d234dc084816d081237fc025805d0c36185c073818f0516048c68c879101e64e843e2802104fe084c0fc944f1b7a0fec3ac8e0c806700c470180231bee13a469b8039081237fc0028d5500960174036860f2a22112c1098d1901c2014c6fd83ed298200ca029c84915321b4ca5b8494806337fc0118df7000a355429480311b1a016402d8109026a34dc6b884eb00a6381202dc5290062363402c8dff07f200146aa804b0c3618640268d7100b6346407085ed0162212c42887671046030c04384a719f210bca88405b9bfe00c46c6804d1ae2016c69b805d0c1e538467c846700be381403085d51c124a4c2a9805480c337fc0188d8d009a35c402e805b1a6e183c67c94e108ce14a402c80051aaa012c07383f90c361864296851710421f3c425405f81ce0fe42f0828c80b7008c6fb805b09d6381202dc52900b235c4029c5e102ca0fe402e954305b6014c2964059804637dc01c803b006e34dc6d38cf909d603e46b89543021a5444045886500d2077c062404d800a35540268d19034a37d2029c5e107f2008c6fb80051aaa012c02e884b109a214440f924d104600946fd83ff00a6019c4518cf901b203fc07984392446373c68c84ad054e02aa029c8530f8221540028d550096017430d86150426018c0ed80ed1b4e08c46e7404d800a355427d8e09004637dc0028d5509ee13f4a2f8dfa804b186430b84fd079d008e30c86150046009431e8e02804b008c30c86150776014c6ff840d00b236340b681010042))) (q (q (ReplayFast.packedGroup 6 0x15ac0038ee90f320684825807910d6000c3c0804b0175009e012842f004d012e4668612804f4e140bc81b503661d04345804d011a012c309860d10d6412c02794bb090a009ca97812e809f06cc0378798809b0624a8281d0804b10bc012856d0ad61d141b88043009a013c0c48cb0809f10bc3a0868b011a012c02780250ada1d141b88043009a1a841b1856b270a42fc029804515ca2b9c5588a930e16199c3d4873d05862a848f787151012201c11e926b09862fd4316405386e205e41b180a500a62e2c0ca8b910cce3a0c42b866c80a702940bc8053196e304c137873d048200dc640880919d61b049e34053814a014460c8c1b0cce011c5ca80c680a3090401b880304bd013e21780250ada1d141b88043009a1d04345856b270a42fc65e8c1715c632cc5c687a904a60e045e54043866e0234021404d809a1d141b88025270a42fc2b5952b0ad6013c028875f196501462b5875f182e54245c6404f87121d7c60b404d8e8a0dc4012856b0ada10bc9c290bf03a20654046804318322b9414a8cb480874e1485f878d113a46b40214025804a013402780a50012001c9c290bf00a2014c0808ee9203a1b8482a938910be19b480782a50c8240540e180ac80af17fc001405380a2002480e86e52091014600480070e824ef481f8ee9110a4072027c04d085e4e14aa190bf0e8a0dc40bc906b21ba132c9c08076809b484c8039385217e009404e842f02f241ac02183390e8a437458b85fb00ed010e1e2807f0812417446c4025885e00940218e9126a6401a021c34725e201343c69385068e4bc40218eb9009e01448d695430aae0832028d385068e4bc40218eb9009e0234304404f800621cc19b804d82f239fa021d2f1270a42fc08080432396546c15581ef1d5639640268e9e808706ec97886071d7e0024753804301463b0a021d385217e4e2420781151d3e00bc755804d1cb100962179385217e009402892f100123a9c37086e51d863ae4207885f06be181c266802fa70a04bc01784cf00850136027835f0c0e0132028ce910f0247ac3729084809f05ac0b68eab009b3afc39982e303290096909842f270a42fc55c8b65184a07543a287410d1e013460b91ad084212f4265949d00ee4e04012954320b501362a281791cfe4bc4803404b862a02f407c8612807f16cc066402d85f200b201dc37d01a500de1b29108805300a41ce40338e7610b2014c39f00130e5c1a1803b001206c4a9b400980520d0c025834300760e5c8b480ff073206fc8e581c90556057c42f803f06461d0c94f8503006646ac06e8207048a191401b8337028607443f881790d72002201bc0370006125c026883b032901363b28621001100de01b85108097012c9068bd2807703fc1a18399072e0aac01d404b908604a201fd3ab29c603ba01dc8cb007500f60e8810502e500a607f8343055600a201bc037028500ee8b4837d03d100e6032802b80aa1d8419b4029868643f4014839722d20922014c0ff0686072401c82b3056a00a41cb8399012a45a413181e9005500e61a191cb006500a601e804900720c1c1cb839900520e0401f8fcd06064bbc905803a807f04c40d288e705223c0a014c2b3056a0e5c1cc804d007200a41c7803f05ca0acc183839707320e048b4806500764bbc93d88df061e069484b82911df500fe1c78397068600fc0258b970702471c5b1403f9752471c49c4039807200f61c7806480730e641cb8039005200f41708343007e45bc37e82ff032a0e045b1876516c900fe1cc8397007200a401e82e105660ad401f804daa1e07a201fc38f07022da201ec039060e0e5c01e830325de482c1c0803a807b0e5c01c82b30052054c18583070732239c04b8291007a3b4c01f8fb9043e3e6ca6b8e63015e1ffc3ca87310e663f8c0358fdc80971d940ca4039861600a418383970732012c170803911ba21a4473404b860e0e64024829f0ce60192024c3810716031a01dc34308261a742f187650ec630ca014c02900730d0c07f8334806f210c0be402980760c1c1cc8037007a00fc1cb803900523ca408b8f31032a01ac3988f3480530c1c1cc8037009a00a201dc307073200dc01e803f007600a41cb80390a52013c02580491236065402681168093012402b404f80760d0c2f68142809b0c2c0d28f3d17c63b2a025cf6f06163cba024c34300fe050c1c783812452215c4674029872e0e647b6803d007e00a40ca87310e663e1c0358f80807f21a415993b280770e641cb8037060e00fc01d83991eda0d0c07f81c91f021ccc00181d10bae3e1201fc399072e00e401b8307068603fc01f8f29007a07248b48f3123561ccc79282df032900fe1cc8037060e0d0c185803d000606a47ba403d872e0e6401dc17b060a0acca8787bc80733dac7bc830b1e5500de23680371ec60c34796403786160c247934033a2a63a8a018d1690cd900ae0ca80298a4e0aea011c0d5206500860d681910326035200fc621069d004e1b58194802340d481681a91f35001e30780130076001c00f80f302ca0aac011827b207e0084008802b004e024c097812100524bb414c86d50db2178c01890490bfe181c8b390530a3e0a5a018c6e5203900a6343809b0191004600f901d002600ec0039015207e0a0413d8fa3061e008410b8e7f01ca03cc0b282ab29f6119c34380112092) (ReplayFast.packedGroup 6 0x560118a7a802700340058a82801f4e1c006800b024d0036006802f001e002c668800f00160cdc6588065184600348a981e715dd004619b8179016d003e005800f00362702007c00d000e15dc032800b04aa0034217801e8017019400792d70d1600cc35080130016005c0068007006a454c00a8005002215ac20b858b0a96216c4228765026611cc56b40118ad6105c008858b06d2152c02380c710ba08fc45e8070801f004c0058017001a001c01a9153002a15142178065000605e400780a50b1600b49788e80801f00142c5802d001e1d94814813306622a5a00ac00b001a001c01a80150026005c2bb80050eca2f2a00ac00d000e15f400b80050eca005400e8037112200ec952802922a6003459f8ae306fe219c018403b8076001201bc029001a001c2be801d00060b6c01b80168077199c65c4037800a1d94018c3c72a0100a600680070afa0074032800518221d9460b401d801a15dc003401b8eca001200ac015270a15dca87800519664e1c3b28caa802b003400a800b0026003403280350006006c952801d22a615dc5d78b1315420e140cb401d8026000c9528891003600748b4915306c615dc0068065000a00a451480c7156207d4024824d182d00a61e38a9315c2114c544401d8026006c00680650aee454c60983c70089004e009800c802b001c0054013805e002a006c0650026007441b800b005200345f990bf006a2eb435785f7237e2fc40018bef02f24a942c5804920810036014800500620dec01d8b73008a00dc40387f3007a1d0434587a9006600540068381048500f60148031007600d42bb857d002a313c0bc8c57000600fa01dc3630d5e42fc2fb91bf006a000c00d817911224a9401d803d007f0e042c59040807b314402684a1166100ee5dd8b110b160e1482040358afa00d2018d169000a477c62b876518c100a6002950f26fe31849c3876518ad0076009883718ca17dc018401380ca004c00e8bfb1292233c611401d800a20dc00e8bf7270e1d945f8401d906e001400e921517de00a4044885700822fdc5f58a29001a199c2b84029906e007490a8bef0e76001438386150a922eb438a804110ae1a1c0068a2917d6131499888a0803b002c41b8b5f000a00d40018549175a22449528049066228a41e880c68027019401d883700161cf400287070c2a00741a592d7270a1a2c2b29387039600cc006801700520b143b28c53098a004a00ec0050e0e185401f9215003a2ddc5b786a3007a2d548ef857d00960d8c108800c809716cc092403da42a2dbc9158089160e035c5b5401d807e485400580050e0e18541b3801d007a16cc00691bd0d161ea4025953304222b02025ca9f004604ca01ed1c311224a9401e403f80161894002803500062244952803f22a600f201fc04b16aa2c1c4968b74807b00f454f813302322c4201ec38106620b0c1738ac9158e4c64543403b800a20dc636803b16f6008c8a98acc80774e1c018c83718da073c002402d836a527a014c7651781008e161889b04820d949c840138e4241f49204005906e001401d802303a1001601d81cb00aa00ec0e89153007a00140ca8003002600a4952802d1576004460c402d858619bc1a9880b0eda1e9c88e87ef15c900a60bc8551036a402497890411d02029455d83891605001601d81d1007a454c96b81730d161a84002803f06d222d401e9153000a00ec0e8817325ae1a2c350803f06d22b9420b950f0062185425283790ada00d455482c50066023c56c888f0dfe2174430882d247a10f444483b50c56189c548916f0052215c45d866d005a05e4808403f894a2aec60c80a524ee20a44548763111e30cc6078033807e47da002c17306f200f401d81d122a60014082803500a22aec60c80470066031a028c17303a204142b6805115ca2aa41628053253a55340958ad880a705cc0e884a5096e05e4817405183a223541e38bcc807b00ec0e8915318aa2fe4565856906d2090401e8035178644d4405876d24824b04006929d187900ee8a985cb23c24e1c8ef857d011a17dc0ca836300a6010c003803b02f22fe463183b703aa014408f818f201e241c2664053a3be05cc2fb857d270e47848a9800b147e04ec54291630d7e299c20b813c80774fb40038aca806329e41b48367008a0df40ca402382ee05ca00fc01f0c99008642181730ec213ca00fc8cf020a1c6a00acbd9002a20dc5df401597b61d945e8802f143100462c5825b0f4a3f3a007c16b0012003c0bc801121b9003e00781bd002a00e40b94015801e06f40db4011801e06f4001400f80b206fa004c009001e0e5400491e70c2100260048395068a477c8e54009872a002400f801123be0e5400a833f007645a40f7951b0006128c816900d206a406c3a88c2e802b477c01a4011872a007c00a80570022008a00fc395067e002401d8053072a47fc004801f00423fd408891df0f1a1d0c1af8003006a125c0bf80310eee1a52010c39500b60054010405b872a47fc8b4801f0012406c251877280b30e548ef4053872a03cc3b94011a0960042027c3ad09e901365b78bbb06623152025c1750d5500be2be8006804f281c0058a0b0ebe0652012c7610285006640e87eb25aa1cc400c4007a7da001c3a24001a70a000401784070cad001e1b88025036a10bc0219385004a06cc2178179004e)) (q (ReplayFast.packedGroup 4 0x42be808d0c2620dc8ef800b270e17dc0078395005e004400b4013906e0054564401187122fda000c9490afa17dc0468001009e13ba000c08d0afa1d0435b9387122600442ff80008013004c0dd81790012001481181790e6640f200bc0952712005c39990a4802f426c9c48094800f15f49c280170bee001402a800b27da004c0038837189e2dbc560839317dd005e41b85730b961d141b88042802b001c00740018c2642fc00980050b9620dc8f080010086059c42f817902e10046046857d0c1218340b280008007005c002800b0ec20054008800d183e0034009833702f232b400583890006168482040178072001200ac00b000a00ac005874b0041004600a827306760de4009800b0e96001400b869f02f200440c180c0802b072c009400f801e002c1a0800480270014005802500160e6c002400f800a002c01285f7002600540c5915300161d2c09f80050496293453b8a2b06b6278420a91df06c6003c2bf40178a02002a00ac37100aa483c0c54013800a002c012800b000a47849c391df237a458c013915306c61a843af874b14ee278453283b31456105c00786cd0d8a080405f8a7c801f090416186150e7200643bd400d800a1d7c005c00d0016003c35791bd024d003e032800d001628bc002800f004e004c00a915313c9) (q (ReplayFast.packedGroup 1 0x17dc0028055001e00bc004838917e500169c388370016001c2a2800500aa003c3af800d005e2dda006c57d237a1adc006801303aa00340b991bd0d6e) (ReplayFast.packedGroup 0 0x3000215f40468613106e002c9c380070a8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32566 : (runProg 6 (evenMask 217) (s32566,get4 s32566 0) p32566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h64 h78 h79 h95 h96 h106 h120 h124 h126
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u126 (R u121 (R u106 Z2978 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32566 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R (R Z7298 u13 13) u95 95),(R u1 Z5 1)⟩,⟨Z948,(R Z4792 u78 78),Z948,Z948⟩,⟨(R u68 Z1851 68),(R Z5538 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2491,Z6546,Z2491,Z2491⟩⟩,⟨⟨(R u68 Z173 68),Z3799,Z7472,(R u68 Z173 68)⟩,⟨Z1134,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1134,Z1134⟩,⟨Z2010,Z5726,Z2010,Z2010⟩,⟨(R u53 Z2728 53),(R Z6776 u13 13),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4158,Z7805,(R u68 Z378 68)⟩,⟨(R Z1338 u122 122),(R Z5189 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2210,Z6006,Z2210,Z2210⟩,⟨(R u121 Z2943 121),Z6979,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z663,Z4552,Z663,Z663⟩,⟨(R u15 Z1565 15),(R Z5369 u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6282 u13 13),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3373,(R Z7140 u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7343 u13 13),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z4812 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z5569 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6618,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z237,Z3861,Z7525,Z237⟩,⟨(R Z1181 u95 95),Z5094,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2035,(R Z5803 u120 120),Z2035,Z2035⟩,⟨Z2753,Z6803,Z2753,Z2753⟩⟩,⟨⟨Z461,(R Z4244 u124 124),Z7849,Z461⟩,⟨Z1387,Z5227,Z1387,Z1387⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨(R u57 Z3015 57),Z7034,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4664 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5408 u120 120),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u15 Z2417 15),Z6350,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3425,(R Z7183 u13 13),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R (R Z7367 u13 13) u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4848 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1948,Z5672,Z1948,Z1948⟩,⟨Z2613,Z6694,Z2613,Z2613⟩⟩,⟨⟨(R u15 Z289 15),(R Z3982 u78 78),(R Z7658 u95 95),(R u15 Z289 15)⟩,⟨(R u57 Z1239 57),Z5130,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u120 120),Z5838,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2809 53),Z6878,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z543,Z4336,Z543,Z543⟩,⟨(R u96 Z1426 96),Z5291,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2281 106),Z6146,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R (R Z7059 u13 13) u95 95),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z811,(R Z4719 u120 120),Z811,Z811⟩,⟨(R u106 Z1749 106),(R Z5450 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2449 u79 79),Z6418,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3495,Z7223,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,Z7430,(R u4 Z157 4)⟩,⟨Z1103,(R Z4877 u78 78),Z1103,Z1103⟩,⟨Z1974,(R Z5694 u120 120),Z1974,Z1974⟩,⟨Z2670,Z6749,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z341 4),(R Z4028 u78 78),Z7716,(R u4 Z341 4)⟩,⟨Z1300,Z5167,Z1300,Z1300⟩,⟨(R u106 Z2169 106),(R Z5867 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u64 Z2877 64),(R (R Z6923 u13 13) u95 95),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4482,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5332,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2346 u125 125),Z6218,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u64 Z3270 64),Z7096,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z895,(R (R Z4764 u78 78) u120 120),Z895,Z895⟩,⟨Z1814,(R Z5500 u124 124),Z1814,Z1814⟩,⟨Z2465,Z6493,Z2465,Z2465⟩,⟨Z3546,Z7254,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R Z7304 u13 13),(R u1 Z9 1)⟩,⟨Z964,(R (R Z4796 u78 78) u124 124),Z964,Z964⟩,⟨(R u68 Z1859 68),Z5553,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2501 u128 128),Z6557,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3805,Z7477,(R u65 Z202 65)⟩,⟨Z1151,Z5065,Z1151,Z1151⟩,⟨Z2018,(R Z5735 u124 124),Z2018,Z2018⟩,⟨(R u53 Z2736 53),Z6783,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4186,Z7821,(R u1 Z389 1)⟩,⟨Z1346,(R Z5204 u120 120),Z1346,Z1346⟩,⟨Z2219,Z6022,Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R Z7002 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z667,(R Z4606 u120 120),Z667,Z667⟩,⟨(R u15 Z1569 15),Z5390,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2404,Z6302,Z2404,Z2404⟩,⟨Z3382,Z7159,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,(R Z7350 u13 13),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z4821 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z5577 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2576,Z6638,Z2576,Z2576⟩⟩,⟨⟨Z250,Z3881,Z7555,Z250⟩,⟨(R Z1203 u32 32),(R Z5099 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2053,(R Z5813 u120 120),Z2053,Z2053⟩,⟨(R u53 Z2759 53),Z6827,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u106 Z470 106),Z4270,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1391,(R Z5232 u124 124),Z1391,Z1391⟩,⟨Z2242,Z6102,Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7042,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4678 u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1689 65),(R Z5414 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2421 15),Z6362,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3458,Z7190,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3722,(R Z7384 u13 13),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4853 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,(R Z5677 u124 124),Z1954,Z1954⟩,⟨Z2639,Z6725,Z2639,Z2639⟩⟩,⟨⟨Z310,(R Z3988 u78 78),Z7685,Z310⟩,⟨(R u121 Z1268 121),(R Z5134 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5843 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2819 53),Z6886,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4354 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1448,Z5297,Z1448,Z1448⟩,⟨(R Z2318 u13 13),Z6162,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u126 (R (R Z3209 u122 122) u125 125) 126),(R Z7065 u13 13),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4728 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5477 u120 120),Z1782,Z1782⟩,⟨(R Z2453 u79 79),Z6434,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3501,Z7235,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,Z7440,(R u68 Z161 68)⟩,⟨Z1114,(R Z4882 u78 78),Z1114,Z1114⟩,⟨Z1982,(R Z5699 u124 124),Z1982,Z1982⟩,⟨Z2681,Z6760,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4035 u78 78) u120 120),Z7730,(R u4 Z351 4)⟩,⟨Z1311,Z5172,Z1311,Z1311⟩,⟨(R u106 Z2177 106),Z5962,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2917 57),(R Z6928 u13 13),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4502 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1508,Z5339,Z1508,Z1508⟩,⟨Z2352,(R Z6238 u13 13),Z2352,Z2352⟩,⟨Z3323,Z7116,Z3323,Z3323⟩⟩,⟨⟨Z913,(R Z4769 u78 78),Z913,Z913⟩,⟨Z1818,(R Z5507 u124 124),Z1818,Z1818⟩,⟨Z2469,Z6506,Z2469,Z2469⟩,⟨Z3563,(R Z7261 u95 95),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z7318 u13 13),(R u1 Z16 1)⟩,⟨Z969,(R Z4802 u78 78),Z969,Z969⟩,⟨(R u68 Z1864 68),Z5559,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2505 u128 128),(R Z6570 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3823,Z7483,(R u65 Z212 65)⟩,⟨Z1161,(R Z5070 u124 124),Z1161,Z1161⟩,⟨Z2025,(R (R Z5747 u120 120) u124 124),Z2025,Z2025⟩,⟨(R u117 Z2741 117),Z6789,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,Z7833,(R u65 Z422 65)⟩,⟨Z1363,Z5210,Z1363,Z1363⟩,⟨Z2223,Z6042,Z2223,Z2223⟩,⟨(R u57 Z3001 57),(R Z7007 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z671,Z4632,Z671,Z671⟩,⟨(R u15 Z1573 15),Z5396,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2409,(R Z6314 u95 95),Z2409,Z2409⟩,⟨Z3412,Z7167,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3682,(R Z7357 u13 13),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4838 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1925,(R Z5583 u120 120),Z1925,Z1925⟩,⟨Z2585,Z6654,Z2585,Z2585⟩⟩,⟨⟨Z258,Z3886,Z7584,Z258⟩,⟨(R Z1208 u32 32),Z5107,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2060,Z5822,Z2060,Z2060⟩,⟨(R u117 Z2785 117),Z6845,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,Z4286,Z493,Z493⟩,⟨Z1398,Z5250,Z1398,Z1398⟩,⟨Z2267,Z6118,Z2267,Z2267⟩,⟨(R u64 Z3070 64),Z7048,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),Z4690,(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨(R u65 Z1700 65),Z5424,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,Z6378,Z2432,Z2432⟩,⟨Z3469,Z7198,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R Z7390 u13 13),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4858 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,Z5682,Z1963,Z1963⟩,⟨Z2649,Z6737,Z2649,Z2649⟩⟩,⟨⟨(R Z329 u79 79),(R Z4008 u78 78),Z7695,(R Z329 u79 79)⟩,⟨(R u121 Z1276 121),(R Z5144 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),(R Z5849 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2843 117),Z6905,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4388,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1471 u13 13),(R Z5309 u120 120),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2322,Z6182,Z2322,Z2322⟩,⟨(R u64 Z3221 64),Z7072,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z864,(R Z4754 u78 78),Z864,Z864⟩,⟨Z1790,Z5488,Z1790,Z1790⟩,⟨(R u64 Z2457 64),(R Z6458 u95 95),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3528,Z7242,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,(R Z7456 u95 95),(R u68 Z165 68)⟩,⟨Z1119,(R (R Z4886 u78 78) u124 124),Z1119,Z1119⟩,⟨Z1998,Z5717,Z1998,Z1998⟩,⟨(R Z2715 u120 120),(R Z6766 u13 13),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4040 u78 78) u124 124),(R Z7779 u95 95),(R u68 Z361 68)⟩,⟨Z1320,Z5178,Z1320,Z1320⟩,⟨(R (R u106 Z2186 106) u122 122),Z5974,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2926 57),Z6939,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z644,Z4520,Z644,Z644⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5356,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2376,(R Z6253 u13 13),Z2376,Z2376⟩,⟨Z3341,Z7123,Z3341,Z3341⟩⟩,⟨⟨Z917,(R Z4777 u78 78),Z917,Z917⟩,⟨(R u4 Z1828 4),Z5525,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 Z2473 64),Z6522,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3574,Z7280,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R Z7334 u13 13) u95 95),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z4807 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),(R Z5563 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6602,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3839,Z7512,(R u65 Z219 65)⟩,⟨(R Z1177 u95 95),(R Z5085 u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2029,Z5795,Z2029,Z2029⟩,⟨(R u117 Z2747 117),Z6796,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4236,Z7838,(R u65 Z430 65)⟩,⟨Z1375,(R Z5219 u124 124),Z1375,Z1375⟩,⟨Z2233,Z6061,Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z7020,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4656,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1649 96),Z5403,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2413,Z6330,Z2413,Z2413⟩,⟨Z3418,(R Z7177 u13 13),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,(R (R Z7363 u13 13) u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4843 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,Z5657,Z1939,Z1939⟩,⟨(R Z2607 u122 122),Z6674,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z277,Z3954,Z7595,Z277⟩,⟨(R u96 Z1219 96),(R Z5111 u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2078,(R Z5828 u120 120),Z2078,Z2078⟩,⟨(R u117 Z2789 117),Z6870,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z517,(R Z4302 u124 124),Z517,Z517⟩,⟨(R Z1420 u32 32),(R Z5264 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2272 106),Z6130,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7055 u13 13),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4710 u120 120) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1735,Z5445,Z1735,Z1735⟩,⟨Z2439,Z6394,Z2439,Z2439⟩,⟨Z3488,Z7205,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3735,(R Z7402 u95 95),(R u4 Z153 4)⟩,⟨Z1093,(R (R Z4872 u78 78) u120 120),Z1093,Z1093⟩,⟨Z1969,(R Z5689 u120 120),Z1969,Z1969⟩,⟨Z2666,Z6744,Z2666,Z2666⟩⟩,⟨⟨Z334,(R Z4022 u78 78),(R Z7703 u95 95),Z334⟩,⟨Z1282,(R Z5162 u124 124),Z1282,Z1282⟩,⟨(R u121 Z2128 121),(R Z5859 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2847 117),Z6914,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4410 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5323 u120 120),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2336,Z6202,Z2336,Z2336⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7079,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z887,(R Z4760 u78 78),Z887,Z887⟩,⟨Z1802,(R Z5495 u120 120),Z1802,Z1802⟩,⟨Z2461,Z6474,Z2461,Z2461⟩,⟨Z3538,Z7250,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3792,Z7462,(R u68 Z169 68)⟩,⟨Z1126,(R (R Z4891 u78 78) u124 124),Z1126,Z1126⟩,⟨Z2004,(R Z5721 u120 120),Z2004,Z2004⟩,⟨(R u53 Z2722 53),(R (R Z6770 u13 13) u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4126,(R Z7788 u95 95),(R u68 Z371 68)⟩,⟨Z1328,(R Z5183 u120 120),Z1328,Z1328⟩,⟨Z2194,Z5989,Z2194,Z2194⟩,⟨(R u121 Z2936 121),Z6944,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4536,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5360 u124 124),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2382 126),(R Z6266 u13 13),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,(R Z7128 u95 95),Z3355,Z3355⟩⟩,⟨⟨Z940,(R (R Z4781 u78 78) u124 124),Z940,Z940⟩,⟨(R u4 Z1836 4),(R Z5529 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2484,Z6538,Z2484,Z2484⟩,⟨Z3581,(R Z7294 u13 13),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R Z7301 u13 13),(R u1 Z6 1)⟩,⟨Z952,(R Z4793 u78 78),Z952,Z952⟩,⟨(R u68 Z1853 68),(R Z5539 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2493,Z6549,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z174 68),Z3800,Z7474,(R u68 Z174 68)⟩,⟨Z1135,(R (R Z4900 u78 78) u120 120),Z1135,Z1135⟩,⟨Z2011,Z5731,Z2011,Z2011⟩,⟨(R u53 Z2729 53),(R Z6777 u13 13),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4166,Z7812,(R u68 Z379 68)⟩,⟨(R Z1339 u122 122),(R Z5191 u124 124),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2212,Z6010,Z2212,Z2212⟩,⟨(R u121 Z2944 121),Z6982,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z664,Z4592,Z664,Z664⟩,⟨Z1566,(R Z5370 u124 124),Z1566,Z1566⟩,⟨Z2401,(R Z6286 u13 13),Z2401,Z2401⟩,⟨Z3375,(R Z7141 u95 95),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R (R Z7344 u13 13) u95 95),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z4817 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z5571,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6622,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z242,Z3866,Z7526,Z242⟩,⟨Z1182,Z5095,Z1182,Z1182⟩,⟨Z2038,(R Z5804 u124 124),Z2038,Z2038⟩,⟨(R u53 Z2754 53),(R Z6809 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z462 u42 42),Z4250,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1388 u95 95),Z5228,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2239,Z6086,Z2239,Z2239⟩,⟨(R u121 Z3036 121),Z7038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4670,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5409 u124 124),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2418,Z6354,Z2418,Z2418⟩,⟨Z3427,(R Z7184 u13 13),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,(R (R Z7368 u13 13) u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4850 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1949,Z5673,Z1949,Z1949⟩,⟨Z2623,Z6702,Z2623,Z2623⟩⟩,⟨⟨(R u15 Z296 15),(R Z3984 u78 78),Z7674,(R u15 Z296 15)⟩,⟨(R u57 Z1242 57),Z5131,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,(R Z5839 u120 120),Z2083,Z2083⟩,⟨(R u53 Z2810 53),Z6879,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4344,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 Z1431 96),Z5293,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2293 u124 124),Z6150,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R Z7062 u13 13),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4720 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1755 106),(R Z5451 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2450 u79 79),Z6422,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3496,Z7224,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,Z7431,(R u4 Z158 4)⟩,⟨Z1105,(R Z4878 u78 78),Z1105,Z1105⟩,⟨Z1975,(R Z5695 u124 124),Z1975,Z1975⟩,⟨Z2671,Z6754,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z345 4),(R Z4031 u78 78),Z7720,(R u4 Z345 4)⟩,⟨Z1302,(R Z5168 u120 120),Z1302,Z1302⟩,⟨(R u106 Z2171 106),(R (R Z5870 u120 120) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2878,(R Z6925 u13 13),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z581 68),Z4490,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,Z5333,Z1500,Z1500⟩,⟨(R Z2347 u125 125),Z6222,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u64 Z3272 64),(R Z7098 u95 95),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z901,(R (R Z4765 u78 78) u124 124),Z901,Z901⟩,⟨Z1815,Z5502,Z1815,Z1815⟩,⟨(R u64 Z2466 64),Z6494,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3547,Z7255,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R Z7305 u13 13),(R u1 Z12 1)⟩,⟨Z966,(R Z4798 u78 78),Z966,Z966⟩,⟨(R u68 Z1860 68),Z5554,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2502,Z6558,Z2502,Z2502⟩⟩,⟨⟨(R u65 Z206 65),Z3806,Z7479,(R u65 Z206 65)⟩,⟨Z1153,Z5066,Z1153,Z1153⟩,⟨Z2021,Z5737,Z2021,Z2021⟩,⟨(R u117 Z2737 117),(R Z6784 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4190,Z7824,(R u65 Z415 65)⟩,⟨Z1347,(R Z5205 u124 124),Z1347,Z1347⟩,⟨Z2220,Z6030,Z2220,Z2220⟩,⟨(R u57 Z2955 57),(R Z7003 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z668,(R Z4608 u120 120),Z668,Z668⟩,⟨(R u15 Z1570 15),Z5391,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2405 15),Z6306,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3384,Z7160,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R Z7351 u13 13),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R Z4822 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z5578 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2580,Z6642,Z2580,Z2580⟩⟩,⟨⟨Z251,Z3882,Z7578,Z251⟩,⟨Z1205,Z5101,Z1205,Z1205⟩,⟨Z2055,Z5817,Z2055,Z2055⟩,⟨(R u53 Z2760 53),Z6835,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u106 Z476 106),Z4272,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1392 u95 95),Z5234,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2248,(R Z6106 u13 13),Z2248,Z2248⟩,⟨(R u121 Z3040 121),Z7043,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4681 u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1692 65),(R Z5416 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,(R Z6366 u95 95),Z2428,Z2428⟩,⟨Z3462,Z7191,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R Z7386 u13 13),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4854 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z5679,Z1957,Z1957⟩,⟨Z2645,(R Z6732 u13 13),Z2645,Z2645⟩⟩,⟨⟨Z317,(R Z3994 u78 78),(R Z7688 u95 95),Z317⟩,⟨(R u121 Z1270 121),(R Z5135 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5844 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2820 53),Z6890,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4356 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1458,(R Z5299 u120 120),Z1458,Z1458⟩,⟨(R Z2319 u13 13),(R Z6170 u13 13),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3211,(R Z7066 u13 13),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R Z4751 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5484 u120 120),Z1787,Z1787⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨Z3505,Z7236,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,Z7449,(R u68 Z162 68)⟩,⟨Z1115,(R Z4883 u78 78),Z1115,Z1115⟩,⟨Z1984,(R (R Z5702 u120 120) u124 124),Z1984,Z1984⟩,⟨Z2690,Z6761,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4036 u78 78) u120 120),(R Z7738 u95 95),(R u4 Z352 4)⟩,⟨Z1313,(R Z5174 u120 120),Z1313,Z1313⟩,⟨(R u106 Z2180 106),(R Z5965 u13 13),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2920 57),(R Z6929 u13 13),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4504 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1517,Z5352,Z1517,Z1517⟩,⟨Z2357,(R Z6242 u13 13),Z2357,Z2357⟩,⟨Z3331,Z7118,Z3331,Z3331⟩⟩,⟨⟨Z914,(R Z4770 u78 78),Z914,Z914⟩,⟨(R u4 Z1822 4),Z5521,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 Z2470 64),Z6510,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3566,(R Z7262 u95 95),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R (R Z7323 u13 13) u95 95),(R u1 Z17 1)⟩,⟨Z970,(R Z4804 u78 78),Z970,Z970⟩,⟨Z1871,Z5560,Z1871,Z1871⟩,⟨(R Z2506 u128 128),(R Z6578 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3830,Z7484,(R u65 Z213 65)⟩,⟨Z1165,Z5080,Z1165,Z1165⟩,⟨Z2026,(R Z5749 u120 120),Z2026,Z2026⟩,⟨(R u117 Z2742 117),Z6790,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4222,Z7834,(R u65 Z424 65)⟩,⟨Z1364,Z5214,Z1364,Z1364⟩,⟨Z2224,Z6046,Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z7016,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z672,(R Z4634 u120 120),Z672,Z672⟩,⟨(R u96 Z1643 96),(R Z5399 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2410 15),Z6318,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3413,Z7168,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R Z7358 u13 13),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4840 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1929,(R Z5585 u124 124),Z1929,Z1929⟩,⟨Z2598,Z6658,Z2598,Z2598⟩⟩,⟨⟨Z264,(R Z3895 u78 78),Z7585,Z264⟩,⟨(R u96 Z1210 96),Z5108,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2061,(R Z5824 u120 120),Z2061,Z2061⟩,⟨(R u117 Z2786 117),(R Z6852 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4290,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1415 u32 32),Z5251,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2268 u42 42),Z6122,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u64 Z3071 64),Z7049,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨Z1706,(R Z5427 u120 120),Z1706,Z1706⟩,⟨Z2433,Z6382,Z2433,Z2433⟩,⟨Z3470,Z7199,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3730,(R Z7392 u13 13),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4868 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1965,(R Z5683 u120 120),Z1965,Z1965⟩,⟨Z2660,Z6738,Z2660,Z2660⟩⟩,⟨⟨Z330,(R Z4014 u78 78),(R Z7699 u95 95),Z330⟩,⟨(R u121 Z1277 121),Z5158,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R Z5851 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2844 117),Z6907,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4390,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1472 u13 13),(R Z5311 u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2325,Z6190,Z2325,Z2325⟩,⟨Z3237,(R Z7073 u95 95),Z3237,Z3237⟩⟩,⟨⟨Z877,(R Z4756 u78 78),Z877,Z877⟩,⟨Z1791,(R Z5490 u120 120),Z1791,Z1791⟩,⟨Z2458,Z6462,Z2458,Z2458⟩,⟨Z3530,Z7244,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,(R Z7457 u95 95),(R u68 Z166 68)⟩,⟨Z1123,(R Z4888 u78 78),Z1123,Z1123⟩,⟨Z2001,Z5718,Z2001,Z2001⟩,⟨(R Z2716 u124 124),(R Z6767 u13 13),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4046 u78 78),(R Z7782 u95 95),(R u68 Z365 68)⟩,⟨Z1322,(R Z5179 u120 120),Z1322,Z1322⟩,⟨(R (R u106 Z2187 106) u122 122),Z5978,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2927 57),Z6940,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z645,Z4524,Z645,Z645⟩,⟨(R u126 Z1533 126),Z5357,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2377 126),(R Z6254 u13 13),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z7124,Z3351,Z3351⟩⟩,⟨⟨Z924,(R Z4778 u78 78),Z924,Z924⟩,⟨(R u4 Z1831 4),Z5526,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 Z2474 64),Z6526,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3575,Z7281,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7337 u13 13),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z4808 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),Z5565,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6606,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z225,Z3840,(R Z7513 u95 95),Z225⟩,⟨Z1178,Z5087,Z1178,Z1178⟩,⟨Z2030,(R Z5798 u120 120),Z2030,Z2030⟩,⟨(R u117 Z2748 117),Z6798,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4238 u120 120),Z7840,(R u65 Z431 65)⟩,⟨Z1376,Z5221,Z1376,Z1376⟩,⟨Z2234,Z6070,Z2234,Z2234⟩,⟨(R u57 Z3012 57),Z7024,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4658 u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5404 u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u15 Z2414 15),Z6334,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3420,(R Z7178 u13 13),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R (R Z7364 u13 13) u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4844 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,(R Z5659 u120 120),Z1942,Z1942⟩,⟨(R Z2608 u122 122),Z6678,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3958 u120 120),(R Z7598 u95 95),(R Z279 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5112 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2079 u120 120),(R (R Z5832 u120 120) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2806,Z6871,Z2806,Z2806⟩⟩,⟨⟨Z535,Z4310,Z535,Z535⟩,⟨(R u96 Z1421 96),Z5278,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2273,(R Z6134 u95 95),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7056 u13 13),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4712 u120 120) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1736 u42 42),Z5446,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2441,Z6402,Z2441,Z2441⟩,⟨Z3489,Z7217,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3737,Z7407,(R u4 Z154 4)⟩,⟨Z1098,(R (R Z4873 u78 78) u124 124),Z1098,Z1098⟩,⟨Z1971,(R Z5690 u124 124),Z1971,Z1971⟩,⟨Z2667,Z6745,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z335 4),(R Z4023 u78 78),Z7712,(R u4 Z335 4)⟩,⟨Z1288,Z5164,Z1288,Z1288⟩,⟨(R u106 Z2164 106),(R Z5861 u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2848 117),(R Z6917 u13 13),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4472,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5324 u124 124),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2342 u125 125),Z6206,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7080,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z888,(R Z4761 u78 78),Z888,Z888⟩,⟨Z1805,(R Z5496 u124 124),Z1805,Z1805⟩,⟨(R u64 Z2462 64),Z6478,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3539,Z7251,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3793,Z7464,(R u68 Z170 68)⟩,⟨Z1127,(R Z4893 u78 78),Z1127,Z1127⟩,⟨Z2007,(R Z5722 u124 124),Z2007,Z2007⟩,⟨(R u53 Z2723 53),(R Z6773 u13 13),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4134,(R Z7789 u95 95),(R u68 Z372 68)⟩,⟨Z1331,(R Z5184 u124 124),Z1331,Z1331⟩,⟨Z2196,Z5990,Z2196,Z2196⟩,⟨(R u121 Z2937 121),Z6948,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4538 u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5362,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u106 Z2385 106),(R Z6270 u13 13),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3357,Z7131,Z3357,Z3357⟩⟩,⟨⟨Z941,(R Z4785 u78 78),Z941,Z941⟩,⟨(R u4 Z1837 4),Z5531,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2485,Z6541,Z2485,Z2485⟩,⟨Z3582,(R Z7295 u13 13),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7302 u13 13),(R u1 Z7 1)⟩,⟨Z954,(R Z4794 u78 78),Z954,Z954⟩,⟨(R u68 Z1854 68),Z5551,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2495,Z6553,Z2495,Z2495⟩⟩,⟨⟨Z175,Z3801,Z7475,Z175⟩,⟨Z1137,(R (R Z4902 u78 78) u124 124),Z1137,Z1137⟩,⟨Z2012,Z5732,Z2012,Z2012⟩,⟨(R u53 Z2732 53),Z6781,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z384,(R Z4174 u120 120),Z7818,Z384⟩,⟨(R Z1340 u122 122),Z5193,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2215,Z6014,Z2215,Z2215⟩,⟨(R (R (R u121 Z2945 121) u122 122) u125 125),Z6985,(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨Z665,Z4596,Z665,Z665⟩,⟨(R u15 Z1567 15),(R Z5386 u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2402,Z6294,Z2402,Z2402⟩,⟨Z3376,(R Z7142 u95 95),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7348 u13 13),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z4819 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),(R Z5573 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2560,Z6630,Z2560,Z2560⟩⟩,⟨⟨Z248,Z3868,(R Z7534 u95 95),Z248⟩,⟨Z1186,Z5096,Z1186,Z1186⟩,⟨Z2044,(R Z5808 u124 124),Z2044,Z2044⟩,⟨(R u53 Z2756 53),Z6823,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4258,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1389 u95 95),Z5229,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2240,Z6090,Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z7039,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4672,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5411,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u15 Z2419 15),Z6358,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3451,(R Z7185 u13 13),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R Z7373 u13 13),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4851 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1950,Z5674,Z1950,Z1950⟩,⟨Z2634,(R Z6715 u13 13),Z2634,Z2634⟩⟩,⟨⟨(R u15 Z301 15),(R Z3986 u78 78),Z7675,(R u15 Z301 15)⟩,⟨(R u57 Z1248 57),Z5132,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z5840 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2817 53),Z6884,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4352,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1444 u124 124),(R Z5294 u120 120),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2295,Z6154,Z2295,Z2295⟩,⟨(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R Z7063 u13 13),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4726 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5453,Z1761,Z1761⟩,⟨(R Z2451 u79 79),Z6426,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3498,Z7228,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3763,Z7432,(R u68 Z159 68)⟩,⟨Z1108,(R (R Z4879 u78 78) u120 120),Z1108,Z1108⟩,⟨Z1976,Z5697,Z1976,Z1976⟩,⟨Z2675,(R Z6755 u95 95),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z346 4),(R Z4032 u78 78),Z7721,(R u4 Z346 4)⟩,⟨Z1305,(R Z5169 u124 124),Z1305,Z1305⟩,⟨(R u106 Z2173 106),Z5954,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u64 Z2879 64),(R Z6926 u13 13),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4498 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1505,(R Z5336 u120 120),Z1505,Z1505⟩,⟨Z2348,Z6226,Z2348,Z2348⟩,⟨(R u64 Z3281 64),Z7112,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z903,(R Z4767 u78 78),Z903,Z903⟩,⟨Z1816,(R (R Z5503 u120 120) u124 124),Z1816,Z1816⟩,⟨Z2467,(R Z6498 u95 95),Z2467,Z2467⟩,⟨Z3548,(R Z7258 u95 95),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z7310 u13 13),(R u1 Z13 1)⟩,⟨Z967,(R Z4799 u78 78),Z967,Z967⟩,⟨(R u68 Z1862 68),(R Z5555 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2503 u128 128),Z6561,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3808,Z7480,(R u65 Z207 65)⟩,⟨Z1155,Z5067,Z1155,Z1155⟩,⟨Z2023,(R Z5739 u120 120),Z2023,Z2023⟩,⟨(R u117 Z2738 117),Z6785,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4206,Z7825,(R u65 Z418 65)⟩,⟨Z1349,Z5207,Z1349,Z1349⟩,⟨Z2221,Z6034,Z2221,Z2221⟩,⟨Z2999,(R Z7005 u95 95),Z2999,Z2999⟩⟩,⟨⟨Z669,Z4620,Z669,Z669⟩,⟨Z1571,(R Z5393 u120 120),Z1571,Z1571⟩,⟨Z2406,Z6309,Z2406,Z2406⟩,⟨Z3385,Z7161,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R (R Z7353 u13 13) u95 95),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R Z4823 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1919,Z5580,Z1919,Z1919⟩,⟨Z2581,Z6646,Z2581,Z2581⟩⟩,⟨⟨Z253,Z3884,Z7582,Z253⟩,⟨(R Z1206 u32 32),Z5103,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2056,(R Z5819 u120 120),Z2056,Z2056⟩,⟨(R u53 Z2763 53),(R Z6839 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u106 Z482 106),Z4278,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1393 u95 95),Z5247,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2264 u42 42),Z6110,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3041 121),(R Z7044 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R Z4682 u124 124),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R u65 Z1694 65),Z5419,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z6370,Z2429,Z2429⟩,⟨Z3465,Z7192,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,(R Z7388 u13 13),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4855 u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z5680,Z1961,Z1961⟩,⟨Z2647,Z6733,Z2647,Z2647⟩⟩,⟨⟨Z323,(R Z4002 u78 78),Z7691,Z323⟩,⟨(R u121 Z1271 121),Z5137,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5846,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2821 53),Z6895,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4358 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,(R Z5303 u120 120),Z1469,Z1469⟩,⟨(R Z2320 u13 13),Z6174,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u64 Z3219 64),Z7070,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4752 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5485 u124 124),Z1788,Z1788⟩,⟨Z2455,Z6450,Z2455,Z2455⟩,⟨Z3506,Z7238,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3782,(R Z7453 u95 95),(R u68 Z163 68)⟩,⟨Z1116,(R Z4884 u78 78),Z1116,Z1116⟩,⟨Z1986,(R Z5704 u120 120),Z1986,Z1986⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6764 u13 13),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4038 u78 78) u124 124),Z7761,(R u4 Z353 4)⟩,⟨Z1317,(R Z5175 u124 124),Z1317,Z1317⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z5966 u13 13),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2921 57),(R Z6930 u13 13),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4510,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1527 96),Z5354,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2363,(R Z6246 u13 13),Z2363,Z2363⟩,⟨Z3337,(R Z7119 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z915,(R Z4772 u78 78),Z915,Z915⟩,⟨(R u4 Z1825 4),Z5523,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2471 64),Z6514,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3568,(R Z7263 u95 95),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7328 u13 13),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4805 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z5561,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6582 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3835,Z7486,(R u65 Z214 65)⟩,⟨Z1167,Z5081,Z1167,Z1167⟩,⟨Z2027,Z5789,Z2027,Z2027⟩,⟨(R u117 Z2744 117),Z6791,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4228,Z7835,(R u65 Z427 65)⟩,⟨Z1367,Z5215,Z1367,Z1367⟩,⟨Z2225,Z6050,Z2225,Z2225⟩,⟨(R u57 Z3003 57),Z7017,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z674 u13 13),(R Z4638 u124 124),(R Z674 u13 13),(R Z674 u13 13)⟩,⟨(R u96 Z1644 96),(R Z5400 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2411 15),Z6322,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3415,(R Z7173 u13 13),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7359 u13 13),Z35⟩,⟨(R u68 Z1012 68),(R Z4841 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,Z5654,Z1935,Z1935⟩,⟨Z2602,Z6662,Z2602,Z2602⟩⟩,⟨⟨(R Z275 u78 78),Z3930,Z7586,(R Z275 u78 78)⟩,⟨(R u96 Z1213 96),Z5109,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2071,(R Z5825 u124 124),Z2071,Z2071⟩,⟨(R u126 (R u117 Z2787 117) 126),(R Z6853 u95 95),(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨(R u15 Z506 15),Z4294,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1418,(R Z5254 u120 120),Z1418,Z1418⟩,⟨(R u106 Z2269 106),Z6126,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3072,Z7051,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z762 15),(R Z4697 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,(R Z5428 u124 124),Z1712,Z1712⟩,⟨Z2435,Z6386,Z2435,Z2435⟩,⟨Z3471,Z7200,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R Z7393 u13 13),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R Z4869 u78 78),Z1076,Z1076⟩,⟨Z1966,(R Z5684 u124 124),Z1966,Z1966⟩,⟨Z2661,(R Z6739 u95 95),Z2661,Z2661⟩⟩,⟨⟨(R Z332 u79 79),(R Z4016 u78 78),(R Z7700 u95 95),(R Z332 u79 79)⟩,⟨(R u121 Z1279 121),Z5159,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z5856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2845 117),Z6911,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4398,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1473 u13 13),Z5315,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2330,Z6193,Z2330,Z2330⟩,⟨(R (R Z3258 u125 125) u128 128),Z7076,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z882,(R Z4757 u78 78),Z882,Z882⟩,⟨Z1796,(R Z5491 u124 124),Z1796,Z1796⟩,⟨Z2459,Z6466,Z2459,Z2459⟩,⟨Z3531,(R Z7248 u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,(R Z7458 u95 95),(R u68 Z167 68)⟩,⟨Z1124,(R Z4889 u78 78),Z1124,Z1124⟩,⟨Z2002,Z5719,Z2002,Z2002⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6768 u13 13),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4048 u78 78),(R Z7784 u95 95),(R u68 Z366 68)⟩,⟨Z1325,(R Z5180 u124 124),Z1325,Z1325⟩,⟨(R (R u106 Z2188 106) u122 122),Z5982,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z2928 57),Z6942,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4528,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u126 Z1535 126),Z5358,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u106 Z2379 106),(R (R Z6258 u13 13) u95 95),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3352,Z7125,Z3352,Z3352⟩⟩,⟨⟨Z935,(R Z4779 u78 78),Z935,Z935⟩,⟨(R u4 Z1833 4),Z5527,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2481,(R Z6533 u95 95),Z2481,Z2481⟩,⟨Z3577,Z7285,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7339 u13 13),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R Z4809 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z5567,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6610,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3854,Z7516,Z228⟩,⟨(R Z1179 u95 95),Z5088,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2032,(R Z5799 u124 124),Z2032,Z2032⟩,⟨(R u117 Z2751 117),Z6800,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,(R Z4240 u120 120),Z7844,Z436⟩,⟨Z1377,Z5224,Z1377,Z1377⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,⟨(R u57 Z3013 57),Z7028,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4660 u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5405 u124 124),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2415,Z6338,Z2415,Z2415⟩,⟨Z3422,(R (R Z7179 u13 13) u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3692,(R (R Z7365 u13 13) u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R (R Z4845 u78 78) u120 120),Z1018,Z1018⟩,⟨Z1945,(R Z5660 u124 124),Z1945,Z1945⟩,⟨(R Z2610 u122 122),Z6682,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3978 u78 78),(R Z7599 u95 95),(R Z280 u78 78)⟩,⟨(R Z1231 u120 120),Z5114,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2080 u120 120),(R Z5834 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2807 53),Z6872,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z540 u79 79),Z4312,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1422,Z5285,Z1422,Z1422⟩,⟨Z2275,Z6138,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7057 u13 13),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4717 u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1737 u42 42),Z5447,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2444,Z6409,Z2444,Z2444⟩,⟨Z3491,Z7220,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3738,Z7408,(R u4 Z155 4)⟩,⟨Z1100,(R Z4875 u78 78),Z1100,Z1100⟩,⟨Z1972,Z5692,Z1972,Z1972⟩,⟨Z2668,Z6746,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z339 4),(R Z4026 u78 78),Z7713,(R u4 Z339 4)⟩,⟨Z1290,Z5165,Z1290,Z1290⟩,⟨(R u106 Z2166 106),(R (R Z5863 u120 120) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u64 Z2868 64),(R Z6919 u13 13),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4477,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5326,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2344 u125 125),Z6210,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3263 u95 95) u125 125),(R Z7086 u95 95),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z889,(R Z4762 u78 78),Z889,Z889⟩,⟨Z1808,Z5498,Z1808,Z1808⟩,⟨Z2463,Z6482,Z2463,Z2463⟩,⟨Z3540,Z7252,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3794,Z7469,(R u68 Z171 68)⟩,⟨Z1128,(R (R Z4894 u78 78) u120 120),Z1128,Z1128⟩,⟨Z2008,Z5724,Z2008,Z2008⟩,⟨(R u53 Z2724 53),(R Z6774 u13 13),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4142,(R Z7791 u95 95),(R u68 Z373 68)⟩,⟨(R Z1336 u122 122),Z5186,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2198,Z5998,Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R Z6962 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4540 u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 Z1544 126),Z5366,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6274 u13 13),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3359,Z7132,Z3359,Z3359⟩⟩,⟨⟨Z942,(R Z4788 u78 78),Z942,Z942⟩,⟨(R u4 Z1838 4),Z5535,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2487,Z6542,Z2487,Z2487⟩,⟨Z3583,(R Z7296 u13 13),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R Z7303 u13 13),(R u1 Z8 1)⟩,⟨Z961,(R (R Z4795 u78 78) u120 120),Z961,Z961⟩,⟨(R u68 Z1857 68),Z5552,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2498,Z6554,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z176 1),Z3803,Z7476,(R u1 Z176 1)⟩,⟨Z1146,Z5061,Z1146,Z1146⟩,⟨Z2013,(R Z5734 u120 120),Z2013,Z2013⟩,⟨(R u53 Z2735 53),Z6782,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,(R Z4178 u124 124),Z7820,Z387⟩,⟨Z1341,Z5196,Z1341,Z1341⟩,⟨Z2216,Z6018,Z2216,Z2216⟩,⟨(R u57 Z2948 57),Z6989,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z666,Z4604,Z666,Z666⟩,⟨Z1568,(R Z5387 u124 124),Z1568,Z1568⟩,⟨Z2403,Z6298,Z2403,Z2403⟩,⟨Z3378,(R Z7143 u95 95),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7349 u13 13),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4820 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z5576,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2574,Z6634,Z2574,Z2574⟩⟩,⟨⟨Z249,Z3875,Z7554,Z249⟩,⟨Z1195,(R Z5098 u120 120),Z1195,Z1195⟩,⟨Z2052,(R (R Z5811 u120 120) u124 124),Z2052,Z2052⟩,⟨(R u53 Z2757 53),Z6825,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z466 u42 42),Z4266,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1390 u95 95),(R Z5231 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨(R u121 Z3038 121),Z7040,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4676,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u1 Z1663 1),(R (R Z5412 u120 120) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2420 15),Z6361,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3456,(R Z7186 u13 13),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R Z7379 u13 13),Z88⟩,⟨(R u117 Z1058 117),(R Z4852 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,(R Z5676 u120 120),Z1951,Z1951⟩,⟨Z2635,Z6716,Z2635,Z2635⟩⟩,⟨⟨Z304,(R Z3987 u78 78),Z7683,Z304⟩,⟨(R u121 Z1265 121),Z5133,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2102 57),Z5842,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2818 53),(R Z6885 u13 13),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,(R Z4353 u120 120),Z546,Z546⟩,⟨Z1447,(R Z5295 u124 124),Z1447,Z1447⟩,⟨Z2316,Z6158,Z2316,Z2316⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7064 u13 13),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4727 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5460 u120 120),Z1765,Z1765⟩,⟨(R Z2452 u79 79),Z6430,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3500,Z7232,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,Z7437,(R u68 Z160 68)⟩,⟨Z1113,(R (R Z4880 u78 78) u124 124),Z1113,Z1113⟩,⟨Z1977,(R Z5698 u120 120),Z1977,Z1977⟩,⟨Z2677,Z6758,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4034 u78 78) u120 120),Z7724,(R u4 Z347 4)⟩,⟨Z1310,Z5171,Z1310,Z1310⟩,⟨(R u106 Z2175 106),Z5958,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2916 57),(R Z6927 u13 13),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4500 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1506,(R Z5337 u124 124),Z1506,Z1506⟩,⟨Z2350,(R Z6234 u13 13),Z2350,Z2350⟩,⟨Z3317,Z7114,Z3317,Z3317⟩⟩,⟨⟨Z911,(R Z4768 u78 78),Z911,Z911⟩,⟨Z1817,(R Z5505 u120 120),Z1817,Z1817⟩,⟨(R u64 Z2468 64),Z6502,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3550,(R Z7259 u95 95),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7316 u13 13),(R u1 Z15 1)⟩,⟨Z968,(R Z4801 u78 78),Z968,Z968⟩,⟨(R u68 Z1863 68),(R Z5556 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2504 u128 128),Z6562,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3809,Z7481,(R u65 Z208 65)⟩,⟨Z1158,(R Z5069 u120 120),Z1158,Z1158⟩,⟨Z2024,Z5746,Z2024,Z2024⟩,⟨(R u117 Z2740 117),Z6787,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4212,Z7830,(R u65 Z421 65)⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨Z2222,(R Z6038 u13 13),Z2222,Z2222⟩,⟨(R u57 Z3000 57),(R Z7006 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z670,Z4626,Z670,Z670⟩,⟨(R u15 Z1572 15),(R Z5394 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2408 15),Z6310,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3393,Z7165,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7356 u13 13),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4825 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R (R Z5581 u120 120) u124 124),Z1924,Z1924⟩,⟨Z2582,Z6647,Z2582,Z2582⟩⟩,⟨⟨Z254,Z3885,Z7583,Z254⟩,⟨(R Z1207 u32 32),Z5106,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,(R Z5820 u124 124),Z2058,Z2058⟩,⟨(R u126 (R u117 Z2784 117) 126),Z6844,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4282,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,Z5249,Z1394,Z1394⟩,⟨(R Z2266 u42 42),Z6114,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u64 Z3069 64),Z7047,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R Z4683 u124 124),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨(R u65 Z1698 65),Z5423,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2430,Z6374,Z2430,Z2430⟩,⟨Z3467,Z7196,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R Z7389 u13 13),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4856 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1962,Z5681,Z1962,Z1962⟩,⟨Z2648,Z6736,Z2648,Z2648⟩⟩,⟨⟨(R Z328 u79 79),(R Z4006 u78 78),Z7692,(R Z328 u79 79)⟩,⟨(R u121 Z1274 121),Z5142,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5847 u120 120) u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2822 53),(R Z6901 u13 13),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4374,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1470 u13 13),(R (R Z5307 u120 120) u124 124),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2321 u13 13),Z6178,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u64 Z3220 64),Z7071,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4753 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z5487,Z1789,Z1789⟩,⟨Z2456,Z6453,Z2456,Z2456⟩,⟨Z3527,Z7241,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,(R Z7455 u95 95),(R u68 Z164 68)⟩,⟨Z1118,(R (R Z4885 u78 78) u120 120),Z1118,Z1118⟩,⟨Z1995,(R Z5706 u124 124),Z1995,Z1995⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6765 u13 13),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z358,(R (R Z4039 u78 78) u124 124),(R Z7776 u95 95),Z358⟩,⟨Z1319,Z5177,Z1319,Z1319⟩,⟨(R (R u106 Z2185 106) u122 122),Z5970,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z2922 57),Z6934,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4512,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1528 96),Z5355,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u106 Z2375 106),(R Z6250 u13 13),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3339,Z7122,Z3339,Z3339⟩⟩,⟨⟨Z916,(R Z4773 u78 78),Z916,Z916⟩,⟨(R u4 Z1827 4),Z5524,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2472,Z6518,Z2472,Z2472⟩,⟨Z3570,Z7275,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7332 u13 13),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4806 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),(R Z5562 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6594 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3837,Z7490,(R u65 Z218 65)⟩,⟨(R Z1176 u95 95),(R Z5084 u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2028,(R Z5793 u124 124),Z2028,Z2028⟩,⟨(R u117 Z2745 117),Z6794,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4230,Z7837,(R u65 Z428 65)⟩,⟨Z1370,(R Z5218 u120 120),Z1370,Z1370⟩,⟨Z2228,Z6054,Z2228,Z2228⟩,⟨(R u57 Z3010 57),Z7019,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z676 u13 13),Z4646,(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R u96 Z1646 96),Z5402,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2412,Z6326,Z2412,Z2412⟩,⟨Z3417,(R Z7176 u13 13),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,(R Z7360 u13 13),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4842 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z5656,Z1937,Z1937⟩,⟨Z2605,Z6666,Z2605,Z2605⟩⟩,⟨⟨(R Z276 u78 78),Z3950,(R Z7588 u95 95),(R Z276 u78 78)⟩,⟨(R u96 Z1216 96),Z5110,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2077 u120 120),Z5827,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u117 Z2788 117) 126),Z6860,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4298 u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1419 u32 32),Z5261,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2270 106),Z6129,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3076,(R Z7053 u13 13),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z765 15),(R Z4699 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1734 u42 42),Z5430,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2438,Z6390,Z2438,Z2438⟩,⟨Z3475,Z7204,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R Z7395 u13 13),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z4871 u78 78),Z1088,Z1088⟩,⟨Z1968,Z5687,Z1968,Z1968⟩,⟨Z2665,Z6742,Z2665,Z2665⟩⟩,⟨⟨(R Z333 u79 79),(R Z4018 u78 78),(R Z7701 u95 95),(R Z333 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5161 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R (R Z5857 u120 120) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2846 117),Z6913,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4406 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,Z5319,Z1479,Z1479⟩,⟨Z2334,Z6194,Z2334,Z2334⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7078,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z885,(R Z4759 u78 78),Z885,Z885⟩,⟨Z1797,Z5493,Z1797,Z1797⟩,⟨(R u64 Z2460 64),Z6470,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3533,Z7249,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3791,(R Z7459 u95 95),(R u68 Z168 68)⟩,⟨Z1125,(R (R Z4890 u78 78) u120 120),Z1125,Z1125⟩,⟨Z2003,Z5720,Z2003,Z2003⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6769 u13 13),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4122,(R Z7785 u95 95),(R u68 Z367 68)⟩,⟨Z1326,Z5182,Z1326,Z1326⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R u57 Z2929 57),Z6943,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4530,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1537 96),(R Z5359 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6262 u13 13),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3353,Z7126,Z3353,Z3353⟩⟩,⟨⟨Z938,(R (R Z4780 u78 78) u120 120),Z938,Z938⟩,⟨(R u4 Z1834 4),(R Z5528 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2482,Z6537,Z2482,Z2482⟩,⟨Z3579,Z7290,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7341 u13 13),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R Z4810 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),(R Z5568 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6614,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z230,Z3860,(R Z7522 u95 95),Z230⟩,⟨(R Z1180 u95 95),Z5090,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2033,Z5801,Z2033,Z2033⟩,⟨(R (R u117 Z2752 117) u125 125),Z6802,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z440,(R Z4242 u124 124),Z7846,Z440⟩,⟨Z1381,Z5226,Z1381,Z1381⟩,⟨Z2237,Z6078,Z2237,Z2237⟩,⟨(R u57 Z3014 57),Z7029,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4662 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5407,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u15 Z2416 15),Z6342,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3424,(R Z7182 u13 13),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3694,(R (R Z7366 u13 13) u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4846 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1946,Z5662,Z1946,Z1946⟩,⟨(R Z2611 u122 122),Z6690,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z281,(R Z3980 u78 78),Z7630,Z281⟩,⟨Z1235,Z5129,Z1235,Z1235⟩,⟨(R Z2081 u120 120),(R Z5836 u124 124),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2808 53),Z6874,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4328,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1425 96),(R Z5288 u120 120),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u106 Z2279 106),Z6142,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u126 Z3204 126),(R Z7058 u13 13),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4718 u120 120),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u106 Z1743 106),Z5448,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2448,(R Z6414 u95 95),Z2448,Z2448⟩,⟨Z3493,Z7221,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3739,Z7428,(R u4 Z156 4)⟩,⟨Z1101,(R Z4876 u78 78),Z1101,Z1101⟩,⟨Z1973,Z5693,Z1973,Z1973⟩,⟨Z2669,(R Z6748 u13 13),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z340 4),(R Z4027 u78 78),Z7715,(R u4 Z340 4)⟩,⟨Z1299,Z5166,Z1299,Z1299⟩,⟨(R u106 Z2167 106),(R Z5865 u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u64 Z2876 64),(R Z6920 u13 13),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4480,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1498 u125 125),Z5328,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),Z6214,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u64 Z3269 64),Z7089,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z892,(R Z4763 u78 78),Z892,Z892⟩,⟨Z1813,(R Z5499 u120 120),Z1813,Z1813⟩,⟨(R u64 Z2464 64),Z6486,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3543,Z7253,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3797,Z7471,(R u68 Z172 68)⟩,⟨Z1129,(R (R Z4895 u78 78) u124 124),Z1129,Z1129⟩,⟨Z2009,Z5725,Z2009,Z2009⟩,⟨(R u53 Z2725 53),(R Z6775 u13 13),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4148,(R Z7794 u95 95),(R u68 Z377 68)⟩,⟨(R Z1337 u122 122),(R (R Z5187 u120 120) u124 124),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2207,Z6002,Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R Z6973 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4544 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1564,Z5368,Z1564,Z1564⟩,⟨(R u126 Z2388 126),(R Z6278 u13 13),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z7133,Z3372,Z3372⟩⟩,⟨⟨Z943,(R Z4791 u78 78),Z943,Z943⟩,⟨(R u68 Z1848 68),Z5537,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2489,Z6545,Z2489,Z2489⟩,⟨Z3585,(R Z7297 u13 13),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32566 ok32566)
