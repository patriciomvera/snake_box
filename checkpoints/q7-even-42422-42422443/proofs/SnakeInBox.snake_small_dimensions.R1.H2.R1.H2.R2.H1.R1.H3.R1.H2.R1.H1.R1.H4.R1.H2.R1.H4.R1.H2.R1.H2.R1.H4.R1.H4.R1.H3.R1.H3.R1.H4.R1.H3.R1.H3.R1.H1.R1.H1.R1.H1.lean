import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31667 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3547567) (lf 720660608948895770) (lf 90119)) (node (lf 125905692598437) (lf 15301640238) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943860034904068) (lf 8855464092651374805076) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909411) (lf 7231970430594467725324) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 3178857) (lf 855771897110446112) (lf 1138699)) (node (lf 103915728511117) (lf 8855464075059188760628) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756131049668) (lf 124804099964942) (lf 129756131049668) (lf 129756131049668)) (node (lf 7583965233) (lf 6789149494732342476814) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403111059) (lf 12483354682) (lf 972874282441506864) (lf 10403111059)) (node (lf 101716973740181) (lf 954865383637680186) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 124805576261668) (lf 1761367) (lf 1761367)) (node (lf 8121147497) (lf 6493974571253223391252) (lf 8121147497) (lf 8121147497))) (node (node (lf 10805797005) (lf 810742494416715820) (lf 891820485338775620) (lf 10805797005)) (node (lf 94905178124558541550665770) (lf 17046683768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070935) (lf 124809468772446) (lf 14967070935) (lf 14967070935)) (node (lf 3195149) (lf 7231844335302459260950) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3490125) (lf 7010609509406131847194) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1035945568885194798) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687948871) (lf 9372026971011221946454) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958059) (lf 972854492306014220) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 3424627) (lf 747687705076613156) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 9371783759039157452854) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523155985) (lf 1022435872601735188) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023669) (lf 828740402130911246) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 14630838362) (lf 855785090444673080) (lf 117110136316053)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 846777891659677752) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 792714903646765076) (lf 2072701) (lf 2072701))) (node (node (lf 2214813711) (lf 116559775957036) (lf 2214813711) (lf 2214813711)) (node (lf 33539064504365) (lf 8855419052257054507084) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 6493920523659648335884) (lf 1892579) (lf 1892579)) (node (lf 3522847) (lf 7231916392896497319958) (lf 3522847) (lf 3522847)))) (node (node (node (lf 188423) (lf 3490133) (lf 84668570009626) (lf 188423)) (node (lf 12416524455) (lf 102266661453876) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 1135033558257041510) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 6936651389728249266190) (lf 7315497005) (lf 7315497005))) (node (node (lf 79174434898054) (lf 3408255) (lf 999889283538616356) (lf 79174434898054)) (node (lf 1080961228892078224) (lf 100063611830326) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14295916739) (lf 124804636934166) (lf 14295916739) (lf 14295916739)) (node (lf 8121131109) (lf 8191210130727875624974) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 16912539772) (lf 999900279326097464) (lf 3825410071)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 124807186874428) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 846758100785922068) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375530511) (lf 1080958476085739564) (lf 6375530511) (lf 6375530511)) (node (lf 4228341815) (lf 1135019264605880396) (lf 4228341815) (lf 4228341815)) (node (lf 65427989127207) (lf 675616915288408076) (lf 65427989127207) (lf 65427989127207)) (node (lf 3375405) (lf 846759198686937110) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 792721500716531744) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 8855355988668131672116) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 1022398488803180558) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 8191048001141289992206) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 117656804573230) (lf 855775194840023078) (lf 11879456911)) (node (lf 12282388643) (lf 117660227125306) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 1022418281220735008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 5682272796012252938260) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 1026938371845161046) (lf 972880879779774524) (lf 14563942553)) (node (lf 11511308765289750265880) (lf 14630715482) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51133398294605) (lf 124807723843652) (lf 51133398294605) (lf 51133398294605)) (node (lf 3162371) (lf 999880487445692436) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 100060793061422) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1144034160575987790) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 8191093036038052151308) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522871) (lf 891795194960723990) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 6789194537325686030362) (lf 286731)) (node (lf 8412490009117514285188) (lf 16912449582) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182403) (lf 1080980466855444564) (lf 125908377182403) (lf 125908377182403)) (node (lf 811083) (lf 846753702739410956) (lf 811083) (lf 811083))) (node (node (lf 5033271307) (lf 3309929) (lf 882793494874718240) (lf 5033271307)) (node (lf 130304812884133) (lf 1035926878395613236) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 1022401787740766228) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990128) (lf 747675609643401230) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 1080966174076698682) (lf 96764003319856) (lf 14161240211)) (node (lf 134702591025301) (lf 9371909862027747311674) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 846767996055027750) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032761) (lf 720657311219318804) (lf 8121032761) (lf 8121032761))) (node (node (lf 12684845197) (lf 98967589650476) (lf 999906875724759108) (lf 12684845197)) (node (lf 94905178124557991190806554) (lf 112158239735884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139652943790294) (lf 6051171644292049518604) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178773) (lf 720658410730946582) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3457359) (lf 8191201130125690634266) (lf 1597587)) (node (lf 2751782949) (lf 1035947767908483118) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1035947769116541018) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 5903624714399380570126) (lf 1663147) (lf 1663147))) (node (node (lf 9887797121270329483268) (lf 3375481) (lf 6936804524210208047140) (lf 9887797121270329483268)) (node (lf 1450033) (lf 117659958689846) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1022401787874983958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 828740403741523982) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 15436144742) (lf 7969876246530466807864) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 138552156323916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 124806918438968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389500989) (lf 6936804515414115024916) (lf 8389500989) (lf 8389500989))) (node (node (lf 4228128791) (lf 126455380754476) (lf 4228128791) (lf 4228128791)) (node (lf 1423171021246464044) (lf 8486529206778466173004) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 59930430971941) (lf 666609716838957068) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326241) (lf 8191147084731138834454) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3473751) (lf 999883785980575770) (lf 1237127)) (node (lf 1400875) (lf 9371783757939645825076) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1144052852273938552) (lf 7047159881) (lf 7047159881)) (node (lf 16175177901) (lf 675618014800035854) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140973581) (lf 3539327) (lf 6789194543922755797030) (lf 1140973581)) (node (lf 1466419) (lf 963870383869182006) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1022413882771505178) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 7969876223440722624526) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893717) (lf 963882479503720524) (lf 8191210156016643063868) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 138552693194836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52233044189211) (lf 124807186972732) (lf 52233044189211) (lf 52233044189211)) (node (lf 140203773386943) (lf 7969849205141493235732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10551960982613844508686) (lf 981879284820557868) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8523341883) (lf 1080980466318344270) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 7231817308207136849932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440943) (lf 846759200297549846) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646727) (lf 3342685) (lf 828750297735561248) (lf 1646727)) (node (lf 33538393350181) (lf 1080962874132250676) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140421) (lf 1022407284896333838) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735119) (lf 6936696425724523053070) (lf 8523735119) (lf 8523735119))) (node (node (lf 792721505079378060) (lf 12080021509) (lf 6936804530807277813808) (lf 792721505079378060)) (node (lf 6863008549520194945170) (lf 131953878499386) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400518164) (lf 1022424878290599968) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 6936651393026784149524) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107127819) (lf 1035947770123173978) (lf 999902478349353020) (lf 6107127819)) (node (lf 833265998702641304) (lf 131956697071716) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1567303803656110156) (lf 1022435875957178438) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3293443) (lf 6789095455934860443670) (lf 3293443) (lf 3293443))) (node (node (lf 55528357437477) (lf 100063611633710) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 1135033558256894030) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 7969786150348663422988) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 999881586957221910) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 792718203792261146) (lf 1138821)) (node (lf 1368103) (lf 117653516173358) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 9372081013107238862932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958125) (lf 882782498147827724) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 3441003) (lf 87967104892960) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 9372080995515052818484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 61029271347279) (lf 1022413882368851988) (lf 61029271347279) (lf 61029271347279)) (node (lf 958547) (lf 792711605111881742) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 13690830855) (lf 7969840217733447778360) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 9298239979323086733370) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 124805710676006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1024123) (lf 7231862348601457147924) (lf 1024123) (lf 1024123))) (node (node (lf 12684796045) (lf 100067101294636) (lf 999907975236386886) (lf 12684796045)) (node (lf 105015911276699) (lf 8855392030659290234956) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899937440) (lf 7305550241306580729868) (lf 14899937440) (lf 14899937440)) (node (lf 3293461) (lf 738672809240461334) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3244369) (lf 855768597770256410) (lf 172037)) (node (lf 3288670245) (lf 1080990361923141678) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575462789254) (lf 1135026961187274842) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389533805) (lf 666610815545278478) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 3375485) (lf 828752498369429540) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 131953610063926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 828744801452490774) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 846754801445732366) (lf 2056419) (lf 2056419))) (node (node (lf 819738705199775878) (lf 16107233392) (lf 891813887463702584) (lf 819738705199775878)) (node (lf 105015777091751) (lf 14630469710) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 138001058168888) (lf 66526426882133) (lf 66526426882133)) (node (lf 1139548161054703804) (lf 7969822183543728963604) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6375858209) (lf 139649520484396) (lf 6375858209) (lf 6375858209)) (node (lf 12685107373) (lf 9371972922318135263308) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076771388835266596) (lf 6051207673089068548108) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 7231952421693516349462) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335879) (lf 3211609) (lf 738678305187987488) (lf 335879)) (node (lf 3959808043) (lf 117659824472116) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 1022401787203895308) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 5903651735997144842254) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 11543814188) (lf 7010591501604692099110) (lf 2214731789)) (node (lf 3691405347) (lf 9298140897932261146678) (lf 3691405347) (lf 3691405347)) (node (lf 1744981) (lf 1022424877887946778) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 8191246159524894654478) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 1144026463994478597) (lf 8191237177614407335996) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 126458199326806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 124807187071036) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148555359906676926) (lf 882786896194338836) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 158331889188880) (lf 9372080991117006307372) (lf 158331889188880) (lf 158331889188880)) (node (lf 8523341871) (lf 1080981565829988430) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720846502) (lf 6493974566855176880140) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309873) (lf 7969849206241004863510) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3391845) (lf 7010609512704666730528) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 8043735278220454035508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458639373) (lf 1022420479036063758) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 7969714093854136991758) (lf 17114734831) (lf 17114734831))) (node (node (lf 5570207763) (lf 98965106835508) (lf 846773492338098224) (lf 5570207763)) (node (lf 33538930286629) (lf 918836586618650682) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311307415701) (lf 124805307924512) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 675621314140225556) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 1080990363332509798) (lf 104459779309630) (lf 12550627475)) (node (lf 101717040758936) (lf 131956831289446) (lf 101717040758936) (lf 101717040758936)) (node (lf 6376087639) (lf 124809065988176) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 693636811356061718) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 981886979388424238) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 138546787582030) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 7010591487311040937996) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440955) (lf 82470352158742) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 7969822186842263846938) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 138546787237934) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172896167501956) (lf 8855464093750886432854) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941675) (lf 891789698207891468) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 3285391) (lf 87967910297632) (lf 13624270987)) (node (lf 34637904994343) (lf 7896044233139708969014) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 855765299705135124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811091) (lf 792711606722494478) (lf 811091) (lf 811091))) (node (node (lf 12147925139) (lf 14228168788) (lf 7231979461982978293816) (lf 12147925139)) (node (lf 34638441930791) (lf 13690847308) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881991) (lf 1022424879364341808) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072827) (lf 747678908983590932) (lf 2072827) (lf 2072827))) (node (node (lf 103364831690892) (lf 7822257251347178405932) (lf 6980075600) (lf 103364831690892)) (node (lf 9224227824150619963546) (lf 8855401037858544992332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 639588119879991308) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 747680006884605974) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3375445) (lf 7969876230037792391194) (lf 1220741)) (node (lf 7046832169) (lf 1144052852273938478) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 9298194966416557129828) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 6051207674188580175886) (lf 7315693645) (lf 7315693645))) (node (node (lf 3154255887) (lf 3473789) (lf 855774096133701668) (lf 3154255887)) (node (lf 132503030833321) (lf 8486421108292781178934) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586627) (lf 1022424877619511318) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 7305766415188206534670) (lf 1728691) (lf 1728691))) (node (node (lf 963870385950048390) (lf 1106040) (lf 101162049732664) (lf 963870385950048390)) (node (lf 135802102669463) (lf 983118) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900403601495359512) (lf 1022424880169648188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 7231970434992514236436) (lf 2089087) (lf 2089087))) (node (node (lf 4228079631) (lf 9371864818334892130348) (lf 4228079631) (lf 4228079631)) (node (lf 16980091053) (lf 9371981929517390020684) (lf 16980091053) (lf 16980091053)) (node (lf 1062975421309026468) (lf 6936651388628737638412) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211559) (lf 8191183113528157863958) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598033) (lf 3342681) (lf 7010510433512864399392) (lf 598033)) (node (lf 11611234467) (lf 131953475846196) (lf 11611234467) (lf 11611234467)) (node (lf 6107521035) (lf 882782499422896140) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 7010456380421731205134) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 102263641554990) (lf 828753597881057318) (lf 5436088337)) (node (lf 12550840499) (lf 9372080996614564446262) (lf 12550840499) (lf 12550840499)) (node (lf 64327672078421) (lf 124804905369626) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443547861) (lf 972855591012335630) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780629) (lf 126452897726542) (lf 972880879511273532) (lf 10805780629)) (node (lf 66524279136297) (lf 139652339056726) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126021967331868826) (lf 1022425980218163268) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523817073) (lf 81370035126292) (lf 8523817073) (lf 8523817073))) (node (node (lf 2885984291) (lf 1135006070465789998) (lf 2885984291) (lf 2885984291)) (node (lf 139650796044470) (lf 1035947767908483150) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500755045) (lf 720652912367501324) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408183) (lf 7305793441184017317910) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384601) (lf 3408231) (lf 846764697050382368) (lf 1384601)) (node (lf 103915460059301) (lf 9371900851529957670964) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 1022425976594284558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210993) (lf 6789140487533087719438) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659219) (lf 12214902838) (lf 882802290967740464) (lf 10134659219)) (node (lf 64324987297813) (lf 1026922976333381690) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070630109332) (lf 1022418281489170468) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783959) (lf 693635711844433940) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698373275) (lf 131949449314311) (lf 999903577189875774) (lf 14698373275)) (node (lf 33539064487979) (lf 16107110512) (lf 33539064487979) (lf 33539064487979)) (node (lf 69825364418639) (lf 15234564176) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260681) (lf 6493974572352735019030) (lf 3260681) (lf 3260681))) (node (node (lf 99517413499043) (lf 639022) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 963886876543598676) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 828739303424589836) (lf 893027) (lf 893027)) (node (lf 3244349) (lf 6936696432321592819738) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 8191075029336124031002) (lf 155655)) (node (lf 125906229469349) (lf 15435874350) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907571876035) (lf 1026937271326900308) (lf 125907571876035) (lf 125907571876035)) (node (lf 1007727) (lf 7969840193544191967244) (lf 1007727) (lf 1007727))) (node (node (lf 1006739467) (lf 3211625) (lf 7305793446681575456800) (lf 1006739467)) (node (lf 130304812916909) (lf 1026919679140855860) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713499443340) (lf 1022439170734014478) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175186156) (lf 7010510423617259749390) (lf 16175186156) (lf 16175186156))) (node (node (lf 12013723795) (lf 918836587625283642) (lf 96763197915184) (lf 12013723795)) (node (lf 99517816152213) (lf 8855401027962940342330) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587159) (lf 124805576359972) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295481) (lf 6789122476433113088020) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12684894363) (lf 11543101484) (lf 972885277557784644) (lf 12684894363)) (node (lf 94905178124558541550665754) (lf 139654889193596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587355) (lf 5460875833932270125068) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 720658409120333846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3359055) (lf 7305757414586021543962) (lf 1335435)) (node (lf 1035927981128999046) (lf 1080981565829988398) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 98530627489893313900199942) (lf 1144031961552978006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859787) (lf 999876089399181324) (lf 1859787) (lf 1859787))) (node (node (lf 9887652990688889487364) (lf 3473779) (lf 6789194542823244169252) (lf 9887652990688889487364)) (node (lf 91277957943850287122169870) (lf 112162400469046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 124804502618132) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056437) (lf 7969822180245194080270) (lf 2056437) (lf 2056437))) (node (node (lf 14295670933) (lf 15301910628) (lf 8191210153817619808312) (lf 14295670933)) (node (lf 65425170161703) (lf 126457528238156) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631447) (lf 1022420481854636088) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566557) (lf 7969786154746709934100) (lf 8389566557) (lf 8389566557))) (node (node (lf 4228128795) (lf 117659287601196) (lf 4228128795) (lf 4228128795)) (node (lf 68723570860085) (lf 981896877006602316) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 6789068428839538032652) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 792716003158392854) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3359063) (lf 999883785980477466) (lf 319495)) (node (lf 11879653541) (lf 837768491972378676) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 9372081023002843512934) (lf 7047028805) (lf 7047028805)) (node (lf 16175177957) (lf 7010438366023221690382) (lf 16175177957) (lf 16175177957))) (node (node (lf 9664848006) (lf 3441023) (lf 90166933454884) (lf 9664848006)) (node (lf 131953275011216) (lf 1135007169977630774) (lf 131953275011216) (lf 131953275011216)) (node (lf 14295916691) (lf 1022405086678351898) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 855762001505796110) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972893719) (lf 17046741118) (lf 855787288662622268) (lf 5972893719)) (node (lf 135802505322647) (lf 125358553464916) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368537) (lf 972880880249536572) (lf 14564368537) (lf 14564368537)) (node (lf 140204310388959) (lf 7231979442191768993812) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375858199) (lf 7896161321232462676012) (lf 6375858199) (lf 6375858199)) (node (lf 69823216705591) (lf 1144026463994839116) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 675616916093714444) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440941) (lf 7969840199041750106134) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187975) (lf 3490139) (lf 792721502327144480) (lf 1187975)) (node (lf 1417261) (lf 9371864822732938641460) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 1022399588314824718) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 693632414920163342) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 126452897726510) (lf 882796791798988838) (lf 10805715085)) (node (lf 12282388627) (lf 119859250413626) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 846764697520144416) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523817079) (lf 5903633724897170210836) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 1080981567239487574) (lf 8191327249606954909756) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 138553095848026) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718605909) (lf 1022439174357893188) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195139) (lf 81370840530964) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 963870381587218478) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1080989262411497550) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 738667311682322444) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211577) (lf 8191246163922941165590) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 7010555466210603302938) (lf 548875)) (node (lf 8412526037914533249156) (lf 17046683694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 9298239993616737894484) (lf 117111747322053) (lf 117111747322053)) (node (lf 811051) (lf 855760901188861964) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 3342697) (lf 891800692518862880) (lf 1812062219)) (node (lf 130303739076749) (lf 9298194940028278063156) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131000460) (lf 1022405086275698708) (lf 129756131000460) (lf 129756131000460)) (node (lf 16175186096) (lf 8191102044336818536462) (lf 16175186096) (lf 16175186096))) (node (node (lf 7748434236364146507923) (lf 102263642062906) (lf 999895881279586352) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 8855419042361449857082) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 1022424878693253158) (lf 52232641372183) (lf 52232641372183)) (node (lf 8120901689) (lf 6493992585651732906004) (lf 8120901689) (lf 8120901689))) (node (node (lf 10805747853) (lf 7527082324569524437036) (lf 107759119597636) (lf 10805747853)) (node (lf 105016045559987) (lf 1135019264605536332) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967054497) (lf 6493893502061884063756) (lf 14967054497) (lf 14967054497)) (node (lf 3195157) (lf 6789140491931134230550) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3490127) (lf 846761399320805402) (lf 1597603)) (node (lf 3288670247) (lf 1080983764853276718) (lf 3288670247) (lf 3288670247)) (node (lf 963880284776317062) (lf 9298194960918998990938) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023323630321834) (lf 6493920524759159963662) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11610988683) (lf 3449251) (lf 7010591500505180471332) (lf 11610988683)) (node (lf 62125695688749) (lf 119858981978166) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226540187664) (lf 1022405086409916438) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023651) (lf 7010609502809062080526) (lf 2023651) (lf 2023651))) (node (node (lf 5838921751) (lf 16107044869) (lf 882806688208945208) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 139651667968076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 1022435875017654328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389369917) (lf 7010591491709087449108) (lf 8389369917) (lf 8389369917))) (node (node (lf 6375612439) (lf 131952938975276) (lf 6375612439) (lf 6375612439)) (node (lf 1423205656064065580) (lf 8855464088253328293964) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 57731139018789) (lf 8191020978444014092300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359011) (lf 792716004769005590) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1368199) (lf 3490135) (lf 84669375414298) (lf 1368199)) (node (lf 3154485291) (lf 112162266251316) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 138001326563388) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 675618015605342222) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 3211649) (lf 792724799251415078) (lf 2214731791)) (node (lf 3691421747) (lf 9298122883533751631926) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1022418280818081818) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 882783598464761870) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825475609) (lf 1035940073541779532) (lf 882808886426894396) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 139652204838996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 999902478013808700) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1148555360443678942) (lf 855765299235373076) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960982613844475918) (lf 8855464070661142249516) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4228309039) (lf 116556286296142) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563297027211302) (lf 693631313797922828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 7231979443291280621590) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3318163) (lf 828750298540867616) (lf 1187973)) (node (lf 26941055082509) (lf 1135006070466002996) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1022413881966198798) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 7010483402019495477262) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 12080685108) (lf 7231952435987167510576) (lf 1204243)) (node (lf 1482805) (lf 12483231802) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1022425977802244128) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800679) (lf 7010438369321756573716) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107389979) (lf 1080983766262743130) (lf 7969876249829001691198) (lf 6107389979)) (node (lf 101717040857256) (lf 15301804132) (lf 101717040857256) (lf 101717040857256)) (node (lf 1826911) (lf 124807858061382) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 6936669408524805292054) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 1135007169977434158) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 131949449314382) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 792710506405560332) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326265) (lf 82470352060438) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 6936804518712649908250) (lf 1204357)) (node (lf 56628540203047) (lf 119852807864366) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 8855419057754612645974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 7969876222341210996748) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 3457387) (lf 87967910199328) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 102266795671606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784527) (lf 1022418280415428628) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 7969786151448175050766) (lf 974947) (lf 974947))) (node (node (lf 10182981044251920580612) (lf 1089614) (lf 846777891189915704) (lf 10182981044251920580612)) (node (lf 9002857884217955877012) (lf 9372026955618059157562) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1022418282294476848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 738671708118220820) (lf 1040507) (lf 1040507))) (node (node (lf 846764701211852940) (lf 102266124582956) (lf 108858631225414) (lf 846764701211852940)) (node (lf 105015911211163) (lf 954875279242330188) (lf 105015911211163) (lf 105015911211163)) (node (lf 1818784) (lf 639588118269378572) (lf 1818784) (lf 1818784)) (node (lf 3326229) (lf 6789149499130388987926) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3260753) (lf 8191210137324945391642) (lf 303109)) (node (lf 3825541157) (lf 1135033558256893998) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575395639430) (lf 9372081016405773746266) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194637) (lf 666610816350584846) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758734477) (lf 3391869) (lf 7010609514903689986084) (lf 13758734477)) (node (lf 91882494582086001678942224) (lf 12214796342) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 846759199962005526) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 8191201123528620867598) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 983045) (lf 8191246182614638837816) (lf 963853893275631750)) (node (lf 105015777091735) (lf 15301640270) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 855787289937690684) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105000128700) (lf 828743701471100948) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1812127759) (lf 7822338316140471222316) (lf 1812127759) (lf 1812127759)) (node (lf 16980091067) (lf 8855473095452583051340) (lf 16980091067) (lf 16980091067)) (node (lf 134705543946405) (lf 6124994649384040972300) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260709) (lf 828744800177422358) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204805) (lf 3227993) (lf 738678305993293856) (lf 204805)) (node (lf 3154468875) (lf 119858847760436) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 1022405085738827788) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 6493947546356924235790) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 11543830572) (lf 7231952430489609371686) (lf 3288473613)) (node (lf 3691405331) (lf 9371981917422762115126) (lf 3691405331) (lf 3691405331)) (node (lf 51133264076883) (lf 1022425977399590938) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980549861) (lf 891790798524825614) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 1144026463994478599) (lf 882808888037507132) (lf 10805780631)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 1022424880303865918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9408965512754617893054) (lf 882786896999645204) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1319065) (lf 819754091852234798) (lf 1319065) (lf 1319065)) (node (lf 140200551866551) (lf 117655797940302) (lf 140200551866551) (lf 140200551866551)) (node (lf 1108012517094375590) (lf 6789122472035066576908) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375413) (lf 855766398747000854) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253521) (lf 3424613) (lf 7231970441589584003104) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 8412670159695316156468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 855762001170251790) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 720654011879129102) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 954862086109429812) (lf 846773493948710960) (lf 1812127763)) (node (lf 33538930286613) (lf 9298077849736501100602) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771093) (lf 1022439171941974048) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 675621314945531924) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 1080990363466727526) (lf 104460584615998) (lf 14698111123)) (node (lf 101716906541208) (lf 15436021862) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364451407) (lf 15234465872) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 693636812161368086) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044227608580) (lf 1080966172666970158) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042021443) (lf 139646433427534) (lf 55531042021443) (lf 55531042021443)) (node (lf 108807751456828358694338600) (lf 7231952416195958210572) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473723) (lf 999881587628425238) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 828747000005984282) (lf 1204359)) (node (lf 127005875298467) (lf 1080980466318344238) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 8855473100950141190230) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 972854491232206860) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 3482023) (lf 999887085186564128) (lf 11476885643)) (node (lf 26941189316623) (lf 8043618185729653817398) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 1022424877485293588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 6936804512115580141582) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 14227767303) (lf 7305766438277950718008) (lf 14295408787)) (node (lf 34638441930775) (lf 116561923440716) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653084887) (lf 1022425978875985968) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089211) (lf 6789194534027151147028) (lf 2089211) (lf 2089211))) (node (node (lf 103364428988556) (lf 7896044227642150830124) (lf 122052770775120) (lf 103364428988556)) (node (lf 9224218816401005428890) (lf 963882478497087564) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811075) (lf 5534689831825006821388) (lf 811075) (lf 811075)) (node (lf 3408159) (lf 747680007689912342) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1351813) (lf 3391829) (lf 882790195534528538) (lf 1351813)) (node (lf 7046897705) (lf 100067638165556) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 9298240002412830916708) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 6124994650483552600078) (lf 7315693613) (lf 7315693613))) (node (node (lf 5301739535) (lf 3506557) (lf 882795692287361060) (lf 5301739535)) (node (lf 132503030833297) (lf 918834387595395126) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 1022425977131155478) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 855761999895183374) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 16912449541) (lf 972878680756518968) (lf 1253401)) (node (lf 105015642841255) (lf 16912449614) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900403601361141784) (lf 891816086956720188) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8523735103) (lf 846758099175309332) (lf 8523735103) (lf 8523735103))) (node (node (lf 6375563279) (lf 963864884029276204) (lf 6375563279) (lf 6375563279)) (node (lf 1135011022429913260) (lf 1080976068808933452) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1099004218327990436) (lf 7010438364923710062604) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227943) (lf 828744801788035094) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335897) (lf 3359067) (lf 747685504442744864) (lf 335897)) (node (lf 12550774955) (lf 12080578612) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 1022424876948422668) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 7231817309306648477710) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 1089582) (lf 846767996390572070) (lf 5436219409)) (node (lf 12148170915) (lf 112162668904506) (lf 12148170915) (lf 12148170915)) (node (lf 51133264076821) (lf 1022407286104293408) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 999877188910809102) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 131950455947342) (lf 103360267681852) (lf 12416393365)) (node (lf 66524279136281) (lf 125358956118106) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331803290) (lf 107758783955012) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8389599345) (lf 999880487445594132) (lf 8389599345) (lf 8389599345))) (node (node (lf 3422855203) (lf 1144013269854748718) (lf 3422855203) (lf 3422855203)) (node (lf 17047216314) (lf 1080983764853276750) (lf 17047216314) (lf 17047216314)) (node (lf 57731273498697) (lf 720652913172807692) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424567) (lf 882787995705966614) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646745) (lf 3424615) (lf 855771895499833376) (lf 1646745)) (node (lf 95119232770189) (lf 8855401024664405458996) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 124804099866638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161873) (lf 738668409583337486) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403094675) (lf 12214919222) (lf 891809488611885104) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 1080966172667134010) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 846766896543399972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 693635712649740308) (lf 17114783927) (lf 17114783927))) (node (node (lf 120409073868939) (lf 1135039056419192944) (lf 891820483728162884) (lf 120409073868939)) (node (lf 33539064487963) (lf 138554572243056) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376054863) (lf 124809066020952) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 6789122477532624715798) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565667) (lf 14227767342) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 9298122900026426048596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007725) (lf 8191183108030599725068) (lf 1007725) (lf 1007725)) (node (lf 3277117) (lf 7010483408616565243930) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 720660609754202138) (lf 548871)) (node (lf 125906229502117) (lf 16107044910) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 8855473099850629562452) (lf 117111747289283) (lf 117111747289283)) (node (lf 909387) (lf 846753701934104588) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 3228009) (lf 882793493264105504) (lf 1812045835)) (node (lf 130304007577741) (lf 9371972909123995729972) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 124804100063246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990128) (lf 7305658328797149446158) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161207443) (lf 963872583899070522) (lf 999895880608383024) (lf 14161207443)) (node (lf 103916265447589) (lf 963872582892437562) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 124805576458276) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131065) (lf 720657309608706068) (lf 8121131065) (lf 8121131065))) (node (node (lf 10403094669) (lf 981879282806931500) (lf 999906875724660804) (lf 10403094669)) (node (lf 94905178124558541550600218) (lf 1035940071326990412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587351) (lf 5534662810227242549260) (lf 17114587351) (lf 17114587351)) (node (lf 3260685) (lf 720658409925640214) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3408207) (lf 846761397710192666) (lf 1597579)) (node (lf 1035927981061849222) (lf 117655797940270) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 9372081014206750490710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859755) (lf 5534689832924518449166) (lf 1859755) (lf 1859755))) (node (node (lf 9887797105876965343236) (lf 3506547) (lf 6936768495413189017636) (lf 9887797105876965343236)) (node (lf 91277957943850287122137102) (lf 12214452278) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418129) (lf 124804502716436) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007267) (lf 828740402936217614) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 15301927012) (lf 855785091249979448) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 131955086458956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 855785090914435128) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566525) (lf 792714904452071444) (lf 8389566525) (lf 8389566525))) (node (node (lf 6375612443) (lf 119858310889516) (lf 6375612443) (lf 6375612443)) (node (lf 68723570860077) (lf 9298140910026889052236) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859747) (lf 7231790286609372577804) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 7969786155846221561878) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3408215) (lf 84669375315994) (lf 581639)) (node (lf 12416524453) (lf 7822257255745224917044) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 1135039055815180400) (lf 5973352521) (lf 5973352521)) (node (lf 16980517101) (lf 7231799294908138962958) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597698182) (lf 3473791) (lf 999889283538714660) (lf 9597698182)) (node (lf 131953274978448) (lf 9298113876334496874550) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698602707) (lf 1022407285701640218) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 7305793436785970806798) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797333) (lf 17046757502) (lf 7969849227131725791292) (lf 2214797333)) (node (lf 135801968320663) (lf 131955623329876) (lf 135801968320663) (lf 135801968320663)) (node (lf 977398781112287384) (lf 1022435875286089788) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 140204310388927) (lf 7305766418486741418004) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375858191) (lf 8043744281021662281772) (lf 6375858191) (lf 6375858191)) (node (lf 4228341807) (lf 9372081008709192351820) (lf 4228341807) (lf 4228341807)) (node (lf 65427854647335) (lf 8191029985643268849676) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457325) (lf 846759199492243478) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253511) (lf 3539291) (lf 6936804522011184791584) (lf 1253511)) (node (lf 26941055131661) (lf 981883680853704756) (lf 26941055131661) (lf 26941055131661)) (node (lf 981896882577490058) (lf 1022401787338113038) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927759) (lf 6493974567954688507918) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 131950455947310) (lf 91266445082662) (lf 11879456909)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632852) (lf 1022420480244023328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 6493929535256949604372) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1080981567373705302) (lf 972880880585080892) (lf 1269787)) (node (lf 101717107974313) (lf 139652607492186) (lf 101717107974313) (lf 101717107974313)) (node (lf 68725718605901) (lf 124807723941956) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227907) (lf 5903651740395191353366) (lf 3227907) (lf 3227907))) (node (node (lf 8338730055520019054755) (lf 981884780365135918) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1135032458745249870) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 7231916387398939181068) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 891795196571336726) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 792718202181648410) (lf 286739)) (node (lf 8412526040113556504708) (lf 1080976068271767598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 9372026969911710318676) (lf 125908377215173) (lf 125908377215173)) (node (lf 614443) (lf 855760901994168332) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 3359083) (lf 8191246169420499304480) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1080962874669400116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 1022407285298987028) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175169712) (lf 6789194530728616263694) (lf 16175169712) (lf 16175169712))) (node (node (lf 1220629) (lf 13690830853) (lf 7010609525898806263864) (lf 1220629)) (node (lf 9002857885867424759972) (lf 9298140900131284402234) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 124805710479398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 6789140490831622602772) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12684894357) (lf 810742496161595436) (lf 108857825820742) (lf 12684894357)) (node (lf 105016045559963) (lf 8412670172889455689804) (lf 105016045559963) (lf 105016045559963)) (node (lf 1818840) (lf 6789041407241773760524) (lf 1818840) (lf 1818840)) (node (lf 3227925) (lf 6936714444521079078934) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7305766421785276301338) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 119854821228590) (lf 3825541159) (lf 3825541159)) (node (lf 1035937878814244998) (lf 1080983765390327898) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 7010429358823966933006) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 3187075) (lf 828752496758816804) (lf 13758472331)) (node (lf 62125695672361) (lf 125356540198966) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226405969936) (lf 1022407285433204758) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023635) (lf 7305757407988951777294) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546404981246148614) (lf 16107217008) (lf 882806689014251576) (lf 84023517546404981246148614)) (node (lf 105015777091763) (lf 14227767374) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798001593970114710) (lf 101161714286648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 7231952420594004721684) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228128783) (lf 11543707692) (lf 4228128783) (lf 4228128783)) (node (lf 103916399665325) (lf 1026932873280389196) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280644) (lf 666609717644263436) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 6936804516513626652694) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3539287) (lf 999883786651680794) (lf 1630343)) (node (lf 3959791659) (lf 12080234548) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 1022395190134030348) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 8191029986742780477454) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 3244417) (lf 792724800862027814) (lf 3288473615)) (node (lf 3959857203) (lf 9371909859828724056118) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 846761398985261082) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 8191237152325639897102) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972959257) (lf 112159112495180) (lf 7969876248729490063420) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 119861129461846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 1022439173821022268) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148555360443678910) (lf 8191210134026410508308) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551960982613441822734) (lf 8855473077860397006892) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 69823216672815) (lf 981902372551442510) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 693631314603229196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522863) (lf 7305766419586253045782) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253509) (lf 3514795) (lf 8191183119025716002848) (lf 1253509)) (node (lf 33538393350157) (lf 1144013269854961716) (lf 33538393350157) (lf 33538393350157)) (node (lf 59929625501773) (lf 1022418280012775438) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449731119) (lf 7231844330904412749838) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 12080021511) (lf 8191183127821809025072) (lf 1543675923)) (node (lf 33538930286643) (lf 138550948364346) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311307530389) (lf 124805307826208) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800663) (lf 7231799298206673846292) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707987) (lf 1135026961925505114) (lf 882809986743828542) (lf 50031738707987)) (node (lf 101717040857240) (lf 138553766936676) (lf 101717040857240) (lf 101717040857240)) (node (lf 52232909938767) (lf 1022439174492110918) (lf 52232909938767) (lf 52232909938767)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 12482723886) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 1135039055815114830) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 792710507210866700) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 972859989058846742) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 7010591495007622332442) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 131948912164910) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 9298140915524447191126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056429) (lf 8191237151226128269324) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 3506539) (lf 972865486616985632) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 7527109351664846848054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232104534087) (lf 846758100450377748) (lf 52232104534087) (lf 52232104534087)) (node (lf 974931) (lf 792711605917188110) (lf 974931) (lf 974931))) (node (node (lf 10182981059645083369476) (lf 1105998) (lf 8191201146618365050936) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 1144016568390189114) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110882003) (lf 846773493613166640) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007707) (lf 738671708923527188) (lf 1007707) (lf 1007707))) (node (node (lf 87971266199692) (lf 7527109346167288709164) (lf 999917870841004112) (lf 87971266199692)) (node (lf 9224227824150620029098) (lf 9298113888429124780108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1769632) (lf 639588119074684940) (lf 1769632) (lf 1769632)) (node (lf 3162391) (lf 7010510428015306260502) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3293521) (lf 855768598575562778) (lf 565253)) (node (lf 7046766629) (lf 1135039055815114798) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 8855473108646722584676) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 5682272792713718054926) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 846766895268331556) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 138550679928886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 1022420479572934678) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 846754802251038734) (lf 1859795) (lf 1859795))) (node (node (lf 7896026202252887867526) (lf 1089656) (lf 101161244426296) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 15435874382) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691760790363645214744) (lf 1022421581634715708) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139105000063164) (lf 828743702276407316) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 4228079639) (lf 8855355984270085161004) (lf 4228079639) (lf 4228079639)) (node (lf 12685058221) (lf 1035940072535146572) (lf 12685058221) (lf 12685058221)) (node (lf 1099008066820260036) (lf 6493929530858903093260) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309861) (lf 7969822184643240591382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3277145) (lf 738678306798600224) (lf 204817)) (node (lf 3959775267) (lf 125356405981236) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 846753702403866636) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 6789095451536813932558) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 1080958477495304236) (lf 828753596270444582) (lf 5435957261)) (node (lf 3959840787) (lf 9372026953419035902006) (lf 3959840787) (lf 3959840787)) (node (lf 51132995624981) (lf 124804905173018) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 78071500242958) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393367) (lf 117656804573262) (lf 7969885255928744820796) (lf 12416393367)) (node (lf 31339772813353) (lf 14362280022) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066907) (lf 104460249169982) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523849849) (lf 882786897804951572) (lf 8523849849) (lf 8523849849))) (node (node (lf 1319057) (lf 12080021550) (lf 1319057) (lf 1319057)) (node (lf 12819316918) (lf 1135024762163740750) (lf 12819316918) (lf 12819316918)) (node (lf 9076870067985174806694) (lf 7231844329804901122060) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 8191210135125922136086) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3457381) (lf 7305757417884556427296) (lf 1384593)) (node (lf 103915728511147) (lf 954862085102796852) (lf 103915728511147) (lf 103915728511147)) (node (lf 59929625468941) (lf 882783598934523918) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 8191075022739054264334) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 1144013269854748677) (lf 882802289357127728) (lf 5570224147)) (node (lf 31339638464533) (lf 9371864826031473524794) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070630109380) (lf 124805308022816) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986667575) (lf 5903651739295679725588) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 1135033558995271782) (lf 972881979291402302) (lf 12550627467)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 122052435230800) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 8191048005539336503318) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063587) (lf 102262634922030) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530505183301) (lf 1144052852273938510) (lf 55530505183301) (lf 55530505183301)) (node (lf 108807751488355205487591464) (lf 828739302619283468) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506491) (lf 6493974574551758274586) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 8191183115727181119514) (lf 1335431)) (node (lf 819747502366670982) (lf 116556286296110) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 47834058006599) (lf 9298194958719975735382) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056431) (lf 999876089399083020) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 3359091) (lf 6789149506826970382372) (lf 13624369291)) (node (lf 34637770711055) (lf 837769594302578742) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 1022425976996937748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 679987) (lf 7010591488410552565774) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 14228185172) (lf 855785089639366712) (lf 12147957909)) (node (lf 65425170178103) (lf 117661435084876) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610110881943) (lf 124806381568048) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 6936768486617095995412) (lf 2056411) (lf 2056411))) (node (node (lf 103364831641740) (lf 112161729380396) (lf 118754235875416) (lf 103364831641740)) (node (lf 9224227823600260169882) (lf 8412697194487219961932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811043) (lf 5903624713299868942348) (lf 811043) (lf 811043)) (node (lf 3473695) (lf 6789194535126662774806) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1613957) (lf 3424597) (lf 891797393983979546) (lf 1613957)) (node (lf 11342766245) (lf 819754093462863924) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 1135032458745413732) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 6493929531958414721038) (lf 8389501005) (lf 8389501005))) (node (node (lf 5301985295) (lf 3359103) (lf 882795693092667428) (lf 5301985295)) (node (lf 97318323159184) (lf 963870381587415094) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430150867) (lf 124804636737558) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 7969849201842958352398) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 16912523388) (lf 999900278654992440) (lf 1677910037)) (node (lf 105015642841239) (lf 17046683726) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 1022425979681292348) (lf 14564384981) (lf 14564384981)) (node (lf 8523604031) (lf 7969840197942238478356) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375858203) (lf 1026915279751987244) (lf 6375858203) (lf 6375858203)) (node (lf 1564735) (lf 9298239989218691383372) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 7231799293808627335180) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 7010609507207108591638) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3391835) (lf 747685506053357600) (lf 598041)) (node (lf 11611234443) (lf 138550545711156) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 124803965648908) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 693632413309550606) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 1105966) (lf 855775194034716710) (lf 9731956877)) (node (lf 12148170899) (lf 12482887738) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1022408385615937568) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443416757) (lf 78072305647630) (lf 16443416757) (lf 16443416757))) (node (node (lf 14563877013) (lf 138547525812302) (lf 999902477678149692) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 126458467762266) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 124807723745348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 211114689265776) (lf 81370840432660) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 87650737709102135901454371) (lf 12214255662) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17047216310) (lf 119854821228622) (lf 17047216310) (lf 17047216310)) (node (lf 57731273498665) (lf 7231862344203410636812) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473719) (lf 7969876227838769135638) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646761) (lf 3457383) (lf 855771896305139744) (lf 1646761)) (node (lf 103915728511141) (lf 9298122882434240004148) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 1022435872199081998) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 738668410388643854) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013707411) (lf 918834388602028086) (lf 8191246178216592326704) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 102262635085882) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 1022420480512458788) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 8191048004439824875540) (lf 16577781943) (lf 16577781943))) (node (node (lf 981886983751221386) (lf 138547525812344) (lf 891820484533469252) (lf 981886983751221386)) (node (lf 33539064422427) (lf 139654083887216) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523604055) (lf 124809066119256) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 6936696430122569564182) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436579) (lf 14362001454) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 981901275053113428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 828739304229896204) (lf 893003) (lf 893003)) (node (lf 3309885) (lf 7231844337501482516506) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 738675006653104154) (lf 155659)) (node (lf 6641602578041397330052) (lf 983086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 1035944470581657684) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 8191201122429109239820) (lf 909355) (lf 909355))) (node (node (lf 2885787659) (lf 3260777) (lf 882793494069411872) (lf 2885787659)) (node (lf 103915460010125) (lf 8855473082258443518004) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131049612) (lf 1022399588717477908) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507124990128) (lf 747675608838094862) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013756563) (lf 981886982408585274) (lf 96764003221552) (lf 12013756563)) (node (lf 101716973625493) (lf 9298122885732774887482) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 1022413883576811558) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032793) (lf 720657310414012436) (lf 8121032793) (lf 8121032793))) (node (node (lf 12684845205) (lf 1080958476085477420) (lf 107759119499332) (lf 12684845205)) (node (lf 94905178115550791936065562) (lf 1080976068271784012) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699612375) (lf 5903597691702104670220) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326221) (lf 8191075027137100775446) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3440975) (lf 846761398515499034) (lf 1335443)) (node (lf 1384489) (lf 1135024762163740718) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 8855473103149164445786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056395) (lf 5682263785514463297550) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 792723701350400036) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 116560447045686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396576851988690042896) (lf 137998642249748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007251) (lf 8191183109130111352846) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 15436128358) (lf 882806687403638840) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 13691191372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1022424879901212728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389501021) (lf 792714905257377812) (lf 8389501021) (lf 8389501021))) (node (node (lf 2214780943) (lf 125355869110316) (lf 2214780943) (lf 2214780943)) (node (lf 68723570810925) (lf 9371927886321861476428) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 666609716033650700) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 792716003963699222) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1171591) (lf 3424599) (lf 972862188082102298) (lf 1171591)) (node (lf 12416589993) (lf 8855274923874838855732) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 9372081028500401651824) (lf 7047094345) (lf 7047094345)) (node (lf 16175177933) (lf 7305586271203111387150) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 3506559) (lf 90166933553188) (lf 1187857)) (node (lf 1080961228892078224) (lf 8043744286519220420662) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134467) (lf 1022408385213284378) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 882783597659455502) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 112159246368844) (lf 855787289467928636) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 14228062292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 103360737542204) (lf 1794139) (lf 1794139)) (node (lf 140204310257855) (lf 855765298430066708) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10551960982613844508694) (lf 8855401020266358947884) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 69823216705583) (lf 1035944469373550670) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 675616916899020812) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 8191201127926667378710) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384583) (lf 3195229) (lf 7010591498306157215776) (lf 1384583)) (node (lf 24741897609229) (lf 1035926877187457076) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1022405085873045518) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 6789122473134578204686) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 9060679726) (lf 91266445180966) (lf 11879587985)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 1022421579755667488) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 6789077440436839301140) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107127827) (lf 1135024762902249558) (lf 103361073086524) (lf 6107127827)) (node (lf 101717107974297) (lf 126459138850916) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725718556749) (lf 124807857963078) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260675) (lf 6493947550754970746902) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 1035927976698888238) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1080990361923141710) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227529) (lf 792710505600253964) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 82469546754070) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 792718202986954778) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 112158239719470) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377247941) (lf 1135023662652391508) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133264657432618) (lf 7305793435686459179020) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 3391851) (lf 891800694129475616) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 9372026952319524274228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 1022408384810631188) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 7305703364793423233038) (lf 958563) (lf 958563))) (node (node (lf 46732801155093) (lf 13691297868) (lf 846777890384609336) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 9298194943326812946490) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1022435873809694758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 7010501419716539875348) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12684894349) (lf 8043591158634331406380) (lf 108858631127110) (lf 12684894349)) (node (lf 103916399648923) (lf 8486457149184428113996) (lf 103916399648923) (lf 103916399648923)) (node (lf 14899937440) (lf 7010402336126691033100) (lf 14899937440) (lf 14899937440)) (node (lf 3277077) (lf 738672808435154966) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3211601) (lf 855768596964950042) (lf 106501)) (node (lf 7046766631) (lf 1135026961187029038) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 9298239996915272777818) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 7231790287708884205582) (lf 7584194661) (lf 7584194661))) (node (node (lf 11611021453) (lf 3219847) (lf 828752497564123172) (lf 11611021453)) (node (lf 62125695672337) (lf 126456051843126) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1022413882503069718) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 846754800640425998) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 16107044871) (lf 891813886658396216) (lf 118209782145171)) (node (lf 101717107957911) (lf 14362001486) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 124806918635576) (lf 1777753) (lf 1777753)) (node (lf 139105000128748) (lf 828743700665794580) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6375612431) (lf 138550008840236) (lf 6375612431) (lf 6375612431)) (node (lf 12685107381) (lf 9298185946023162839116) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 5903633720499123699724) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 7010591492808599076886) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204807) (lf 3178841) (lf 6125057710773940551712) (lf 204807)) (node (lf 3154468899) (lf 116560312827956) (lf 3154468899) (lf 3154468899)) (node (lf 14564270277) (lf 1022399588180606988) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 675618016410648590) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 3277185) (lf 6936804525309719674918) (lf 5435957263)) (node (lf 3959873587) (lf 8486484158687564480566) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 1022420479841370138) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 891790797719519246) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 112159246712908) (lf 882808887232200764) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 125358687682646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 103361073143868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1148555360443547838) (lf 855765300040679444) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1318945) (lf 9298194935630231552044) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 1035945568885194830) (lf 8523341879) (lf 8523341879)) (node (lf 1108016365720846534) (lf 8191048000041778364428) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211569) (lf 855766397941694486) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384581) (lf 3375461) (lf 828750299346173984) (lf 1384581)) (node (lf 33538124849165) (lf 7896161325630509187124) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140365) (lf 846754801915494414) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 720654011073822734) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 12080701492) (lf 828759095439196208) (lf 1812111379)) (node (lf 33538661834773) (lf 139650460008506) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771141) (lf 1022435873407041568) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 675621313334919188) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738707979) (lf 1135032459483644004) (lf 891817185998585918) (lf 50031738707979)) (node (lf 833265998702641304) (lf 139653278580836) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364451415) (lf 124807858159686) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 7231817313704694988822) (lf 3547567) (lf 3547567))) (node (node (lf 88253503491431971867082756) (lf 102259816349742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 1144046255204073550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 6936804511016068513804) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 999881586957320214) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 828746999200677914) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 8053702702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 9371927891819419615318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941707) (lf 882782499758440460) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 3539307) (lf 999887084515459104) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 837769591484006454) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 1022420479438716948) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 8191147080333092323342) (lf 974899) (lf 974899))) (node (node (lf 10182981059645284720644) (lf 14227767301) (lf 846777891995222072) (lf 10182981059645284720644)) (node (lf 1499191) (lf 9372080998813587701818) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1022420481317765168) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 738671709728833556) (lf 1007675) (lf 1007675))) (node (node (lf 103364831690900) (lf 837764093925867564) (lf 122052099670096) (lf 103364831690900)) (node (lf 9224227824150620029082) (lf 9371900864724097204300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 8190993956846249820172) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 7305658333195195957270) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3342673) (lf 882790194729222170) (lf 1155205)) (node (lf 3825606697) (lf 138546787581998) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 1035953266674679908) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 5903633721598635327502) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 3441021) (lf 846766896073637924) (lf 1171471)) (node (lf 11216124826914660876304) (lf 139650191573046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839151171) (lf 855766399216762902) (lf 5839151171) (lf 5839151171)) (node (lf 1859763) (lf 7231979438893234110478) (lf 1859763) (lf 1859763))) (node (node (lf 963870386017198214) (lf 983047) (lf 999900278654894136) (lf 963870386017198214)) (node (lf 101717107859607) (lf 16107044942) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048106303450790821912) (lf 882808887701962812) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1139548161054703804) (lf 7010609506107596963860) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6375563287) (lf 918828890037256236) (lf 6375563287) (lf 6375563287)) (node (lf 16980091061) (lf 9298194953222417596492) (lf 16980091061) (lf 16980091061)) (node (lf 1099008066820260004) (lf 6789077436038792790028) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162407) (lf 828744800982728726) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335889) (lf 3293529) (lf 6789149504627947126816) (lf 335889)) (node (lf 3959775243) (lf 126455917625396) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 1022420478901846028) (lf 6107553867) (lf 6107553867)) (node (lf 9298240007367613317292) (lf 6936669404126758780942) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3288604689) (lf 1135001673023848492) (lf 828753597075750950) (lf 3288604689)) (node (lf 12282405043) (lf 1135007169977974838) (lf 12282405043) (lf 12282405043)) (node (lf 51133264076869) (lf 1022435873004388378) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549813) (lf 78072305549326) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 119855827861582) (lf 8191246184813662093372) (lf 14563877015)) (node (lf 66524279136309) (lf 138552827412566) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331868874) (lf 999903577525436478) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523849841) (lf 972858889278717972) (lf 8523849841) (lf 8523849841))) (node (node (lf 2617548835) (lf 1080962874132037678) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044470) (lf 1144031961552699470) (lf 139650796044470) (lf 139650796044470)) (node (lf 62129454243941) (lf 720652911562194956) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 855766399552307222) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646737) (lf 3506533) (lf 846764696245076000) (lf 1646737)) (node (lf 97318390292621) (lf 9298113875234985246772) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 1022424877082640398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856913489) (lf 720654012684435470) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422773267) (lf 1144013269854748679) (lf 882802290162434096) (lf 3422773267)) (node (lf 33538661720085) (lf 981886979388588090) (lf 33538661720085) (lf 33538661720085)) (node (lf 972894631594852500) (lf 1022408385884373028) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783975) (lf 7231817312605183361044) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111115) (lf 131949449314309) (lf 972881980096708670) (lf 14698111115)) (node (lf 34638710399003) (lf 139653412798566) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523604059) (lf 124809468690512) (lf 8523604059) (lf 8523604059)) (node (lf 3227913) (lf 693636812966674454) (lf 3227913) (lf 3227913))) (node (node (lf 125905424130211) (lf 13690830894) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042054213) (lf 8855401042256591503444) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751488355205353373736) (lf 7969822179145682452492) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522875) (lf 6789122479731647971354) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 828747000811290650) (lf 1597575)) (node (lf 1035920284480454790) (lf 981902372551442478) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834057990211) (lf 9298239994716249522262) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958091) (lf 76972793921548) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 747687703466000420) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 9297996782744185028662) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434573) (lf 124804502519828) (lf 62127843434573) (lf 62127843434573)) (node (lf 111830139851395718072385586) (lf 7305739393590442262542) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295441557) (lf 14630821978) (lf 7969849224932702535736) (lf 14295441557)) (node (lf 31339772698647) (lf 119860458373196) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 124806381764656) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 7305703368091958116372) (lf 2056379) (lf 2056379))) (node (node (lf 2214813719) (lf 11543363628) (lf 122052770775132) (lf 2214813719)) (node (lf 1548349) (lf 8486484170782192386124) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 6051198665889813790732) (lf 1876195) (lf 1876195)) (node (lf 3490079) (lf 7010555464011580047382) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122887) (lf 3473749) (lf 891797395594592282) (lf 122887)) (node (lf 11879653543) (lf 9371765743541136310324) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 9298240003512342544486) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 6789077437138304417806) (lf 8389500973) (lf 8389500973))) (node (node (lf 79174434898054) (lf 3383707) (lf 90166128148516) (lf 79174434898054)) (node (lf 131953275011240) (lf 981884780365332534) (lf 131953275011240) (lf 131953275011240)) (node (lf 14698586323) (lf 124804636835862) (lf 14698586323) (lf 14698586323)) (node (lf 8389599349) (lf 855762000700489742) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 16912449543) (lf 101162049830968) (lf 2214797335)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 103360737443900) (lf 14564384969) (lf 14564384969)) (node (lf 69826975227999) (lf 846758099980615700) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 4228046863) (lf 1035922479140945964) (lf 4228046863) (lf 4228046863)) (node (lf 34638576148527) (lf 9372026965513663807564) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 7305586270103599759372) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 7305757412386998288406) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598057) (lf 3440987) (lf 6789194540624220913696) (lf 598057)) (node (lf 12550758563) (lf 139650057355316) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 124803965845516) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 693632414114856974) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 9060335662) (lf 7969849215037097885734) (lf 10805715087)) (node (lf 12550856883) (lf 116560715481146) (lf 12550856883) (lf 12550856883)) (node (lf 51132995510293) (lf 1022413883174158368) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041811574325428) (lf 999877189581914126) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416458905) (lf 963886877550231636) (lf 103361072988220) (lf 12416458905)) (node (lf 94300641405253634983526424) (lf 131956025983066) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956382669815962) (lf 1022435875822960708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 211114689233008) (lf 972858889547218964) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 11208532131) (lf 918834384642424878) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044470) (lf 1135026961187029070) (lf 139650796044470) (lf 139650796044470)) (node (lf 66528037642343) (lf 738667310877016076) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 882787996511272982) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7379454317793767374980) (lf 3506535) (lf 8191210140623480274976) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 9298140896832749518900) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 78071970103310) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 738668411193950222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 12483338298) (lf 891809490222497840) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 1135009369000886330) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070629994644) (lf 1022424878559035428) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577650871) (lf 693635713455046676) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797013) (lf 1144052852273938439) (lf 8191246189211708604484) (lf 10805797013)) (node (lf 34638576115755) (lf 16912449656) (lf 34638576115755) (lf 34638576115755)) (node (lf 8523604047) (lf 15234564188) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 7010483406417541988374) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 14630469678) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 8486529211176512684116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 7010609501709550452748) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 720660608143589402) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p31667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c61952ef8cce1bac3a052eda33e43142d59188a5d7096c1d8818105253ff6226844f07dd3d1e5ba842116ad3d167168f47091e3d127c0c04900960d42736ce6d1f0206cc7fe52e9a0023e140d98e72a5cf166433386f304261722972c1470fcd4b8e36386370b2e1c4443787d3116216c417f84df0e591f6e09588ab0fb60c9a970c7d70f8b226c3e252df806e00f424552dd88ae46c28ddc25123754b6e13a862aa5b30f4c86952d7896a15bc2a64829913620a296ac58302f94b4e3378682a5a31c5c12883bf07014b3e01c803b05b20ebc189487585f621d444d87d6a59b0ed415e52cb90e622ac3e152c98c421a22963c7cb0fe547568ea869ea453199c379821324520a92962c2291a214ab69568060a587018495680a8a1a719c43a6509d807600f484e90d90b56434a960c66f0ba121ee43d88ab104d4afe16f8348a57b226c43a52bb87920f3c5494777914e1ddc03052b989564a469488060a56f21cc45588b6a56b055403f4795915a1e5294ec15f2539227e45a889f0d3d4a8e951899307462622951c3a5074e29023ccd2a30f314ace06b81d0a55f00d426e92af02264ac6428878b915e1e2a429c853114e4aaa957c4410a754ab63c08774a5571e940e849558a16125c4aa52a997060f1c50452a791561f6a952c6cf114322ac450869ea547229c3d2521f8de2143490f85c6a54320bc3c0c8af0f014a36950856f25194a8660a857917bd4a7e0b0929d81ce01fa94dc0af05254a661f884e0a52f1fbc3ec52958a761de6030877910a94a469488776a527214c948c8a71061187630e86828f63229c3d8528f82c601fa946c57317a94a2e12683a507094a261c292810aa513fe1a883490202055409944f789ee1a9c27f528787d60f8c27a51b7876246da942c2e705ca116a941c715059e05ac8e0854d25031fdc4008864a4ff1c6c37b86730e9949b637a926ca42b1c7490a4255849a09540f7527d8e324852423c8ab108d49ee436882aa4f320043fb52778fba21f644d887ca4371c5c1e1921aa4eb1c5c16783c1070149ce8e988b0904722fc41152218b324882938c0e1018149be31186b50ab949b6095832aa4d710842e34405880a00b2934c3b30e3e1cd2933c24706e5499629e8588a4c70b7c1ee526188ba12fc2ae52338e3e46a41cd91ab05ca0b9c91951cf8e3e1ccc39a86a9239d497e3bc8060a3531c7c314825f04c246a292ec7a50fcb229c3f2525b90ae1fa643587e8a4b312d428752578c8e1a0a449c8930c1d4956338874aa4a71ccc3538556a4631c7c35c82e505ce48c42af48b38e3e156435c839c8ed71dac45952518c92121a91fd23f108d493e35486b909f1492e32a924aa49b096c1d8924b81660a4a42dc8bf10b5492636a8732a48f0ecc38f91c2a48b19c43a85243817a3b6a920c10102710b0e26084c300590afe1618075057d48fe45588c28b9716642e5523d8df21d2a446c5a10b4a087a3b8c771111a183a447c60f0542223c45a87c6a477183c45888bf111948e611f82bc90c7218c8d691da8edb1db4431523781660a5291ac8b510b948ce231923188c200b222dc45f08b600b28e8d1d110b948be04e83ed021200b2916c5a30b4a00b240fc89b103d48ae32a91f08f9b12cc2b0854a8edf1dbc3e652298b92489e3e49225915621ea911c24b05560a821b6c36d0c1d488621085caa43f21f444d8848a4231d0490882a0a43b183c430889b1125486e1678380a43309441678388a42f055c09852158daa1cba23cc54b08f2216c45f881aa2171a0433d910aa427216c45f88b08f97226c3e552118f96226c462520f818a030c01080730265483607c8124843b012c10e47e786c201843f3877991321de2905c3e308590c5601d823d03be082a185c30b0d520c52904c04b047e0872903c4c50ab1481607f80fd0d75480e16c8394a40304c437f81329ce3052c0a78e708a371abc35c85268a2b145428d86baa3ff47fc82f823b20c547fe11b823920dd17362d085cd0c5547f60ef8208a3eb01348fa51fb8096096410f51f98b3e168c20951f7847e08f414751f3a3e6422421f9092a107420c84784372111420e21e8443210547d61f4842aa3e7111c2219084a34b4694218844b090147c638f825b0c55413e827905d04524152827c22f046a413a8f7c04b048201fa8f6c23706b947ae33e8681212547a62d0871b0dee1aea8f3c17f03060c4a8f2c18b031e0c4a3d7c8af0f5d478e11e804b03be08828f0c04b047e088a407c8ad101d1fb638887ed0fea1dc43b688b110c615342a786910bfa1cb28efc3c5017a07228eec7190c961b4c39851db8e261bbc1e78740a3b3475c39688b10ee21fb444e83810c161a7a8ebc5f90bfe1a7c1c091d5914222ac3f851d3917e1fb28e8c76b1181469e8d3855ea373165c367863b2371473e30c8394a39b0b6418945b58b3e16d28e5c6ff0d7547260f382a904e1471e38e845d0ab947160918196a387194439a51c182d60e228dfc407005946f646087ef916a1fba8ddc2cd070146e60f685b0a36f096c1cc51b582d609442a6869d071146ce30788c106db22d4447436b86da01e41b551b18e2a12cc2b1854aa35f1c540b58384917b22fc45e47378daa1cda8d6c76d118d46ae2ae86b9073546a62ae91a78996133401651a587d210ca8d1c6fb0ea546860398079058d) (ReplayFast.packedGroup 6 0x101609182db080a13f29adc6c1096a14c494453598ce61bdc22685cea6af05ac1c15355820248029a9c3fb101a01829a8c5310a194a261fc9288a69f02f4768534d82020554098534b84b60e6a9a4c3af07354d1e22b84b510f221fc91a927b1096154c24e81b30a254d1635086ad09f14d0e25a853123624d06286884710bd4cfe11787768fef0f243fb9310a67b0254062533b8eea1f4415a53398bb248de31c9236a513158494487cca66f230499ad2350f99484e909872ca66718fc396440f881e13d23cac12d0f2a1d9a998c6d90b694cbe04a9270a65b0254060532b8aae4ca630b872ea64f12fc2ab53258b5a4c8e2709321908221da98fc64d0db2103c2da531d8c9649f296cc45725b246c298dc82910c14c66328872ea61b12d42b284550a954bbe30f874aa5b32184414849aa5af090c10752c38c961b4c397529d89664a2e22b854aa5131384941c83d10bd49ae0808130856f1dd43e882b6a4a716042628556a46f0fe42d6522984a20e22911c827108e143290fc0e1018548661258872a4230f8c217520f86da21e23e6c4550f99476601792c2a3af1c5c94451c18e26484223cc71508f146d61e291b4a3771c448ec51ab849a4c3205fc047017d469e2cc921ea34b0f0494144ff9f0213fa45fc71d234d17ee2fd91d6916b166491448af8de249aa456c71d24a522ae02691a4914f1c7c8d548a58e2e4702451c71325dd227638d92d891371c5c8dd4899848e4a7244bc71325ad09560198254912b1c5c94548938cc2488a445c049241d221e32a9236910b0efc90c47cd8e2a1f321c2c717070916b62cb85ac822300c408845c78b32171a0f8c03303e107be01981ee87fb00d41fe43fb806a0fea1ffc03507fd029e01780a6814700bc05140a5805e0292054c02f015104b6020812c842f010c10b42158086085208bc031022d100601a840083e700cc0f942198086086208ac0310229044e0188112884b01142124427808a109a211c045084517262cc85c8907722d441d4871916a21c23d5c8bf0f55077645f81dc908722fc421400f9132003a404c89910111ece44c87b28f0b22643c2486d9132221a419c8991065205644c88148ecb229c3b24813914e2212403c8a7100d1eee45387ba8f1b229c3c64801914e204a3f0c8010fc11e8640087a0909721b4425484190da2102410c86d10411e7e436879e90e7226c44947d591561f5241ec8ab107921a645588728fff1ffc434480d8ffe2032444c7ff111521663ff8858906f1ffc41b48198ffe2062435c86b11111ff643587fc8fa321ac3e847bd90d61ef23dac86b0f691d8e457876290cf22bc4334805915e20123b0c8ad0ec11ede45687b68d3f229434f489191461a7a3d5c89d0d3d183e44b860e8efb2254307477b9122183a0eec7ab03b901863be80608eeb1dec03047738eea01823b3c77300c1003e3b3800e8ed31da400747658eca003a3b1c763001d4c5e1fc86390d9a11ec0508295262b079c2d847f78fee2004989c8c90e814c462bb83c902d60e0c34e8713070a183434b86070e82230442ec8b510ba154a1c0c71707010e2638b838887071c5c1c143878e2e0e1a396c7110e591d0638987408a9f1c542a745538e2a154a2a5c7150a95153638a854c8aa31c542a845af8b2e16ba2d8c5970b614bee02692faa5f3011c97c4ffd8b463ff290bc049242d434e38d90d2a4e3011c93852c18b424b02926c65524994b7e32392dea36f1c7c8db52458e36491292ac71b24a948f638d923ca4030124900530f847a087239bc7190e6d492638c9248a41b00e4906520b809a482a920c0492481470e38c91c2a40f1c7490352038e3e480a8fec23d23f9087e025821e8443012c110422580960892217c04d085d10ce0268432885b0134216442b809a10aa218c04d08611d3e38d874e8e9b1c6c3a647518e361d423a5c71b0e951d4e38d8752a3471c6c8d142238096088a104c03b0411156e38e855a8ab31c742ac439d8e3e0e722afc71d0abd155e38e85568abb1c742ae47338e321cca0f2c5a503c90fbe2d183ee818b011c06245d58b421752099c049026504d602481348273012409c4137809204da061c0470185030602380c0816b00dc05a412580720492098c049026116de2cf85b68b77167c2dd45d38b42174a2e8c5a10ba1173e2d085ce840f00ec103420f8076083a105c03b0415083601d820c882700f42094411807a104220bc03d082d105601e8414883300f420c43958e3e0e521cbc71f072d0e6638f839887371c7c1cd45b98b3e16e22dec59f0b791cd638c87348e631c64398472f8e321cba97bc71125ed4bc638892f0a4c31c74930526f8e3a49ba446c04b111947e601e91f8a61b0e943f6c16b0fda46ba3b0c761001d4c2e96382a6a61328141098b70a60b4c14983d3070cf6418474881a120194c1e808906303423a62982d1eb0cfa1a0476b81a1208902fe05f8097013218aa981c06102221e2c3ba50e58cfa4392980c67b1f45439634090e4a5ff2dec50482ab135d132621785a307d61aea263c4c7099200b204fc625013d4abe0a492ae813f188c04f922ca5fb00a4010846487db0fb42328021099d46b60ce8197011e02d2415c7130cd2126c3a091ad10554bee1f4842ca5f3026406052f78e2a1c5c58652f58afe15f45ea52f38c7607b413852f18e2a)) (q (ReplayFast.packedGroup 6 0x8bc6834519889a1462957c0ef255d541e43987f3070d541603a807306e5540e03d807d06e5301e2cf85a118122e3e60185d7180d2e365c98b8f0bb22e32546c5d716e52a265448a830bae2a32a80c8590a7553ae2cf85a529d553fe8e987d29997332c66282f5191153f62d58ce8a9f7058c1b954f9808a010465d4d2ba9f21c1c3848d2aa9f334bc3858d7ca9ef18342a853258c720fe499251f98b3e168c20a94db23f114662d085a30a3210ba159c29b056553d615c8684a9e7341465282f51a5d53c6030880d080153be6bc86811a3d53b610f834ca9d7091410554e9847e087aa73c6a50e5d4ed64329279070505ce0bb81730059496e36d93b48ef31de429a453786c2496c29b54e58c9e16d2a71c1570a3e04d2a70c44d0a89537e1f18414a41b054490654dd83be081aa6dc6d526315366172825f0729535e32684070b7905ee0bd93aaa93b1b04a4e54d581be4cb2a69c45d0ab548c635c9230917f18a412f8261117d534625a8552a3470f4c8d153ed87f252aa9dcc4bd27d91a36986856527711a2e34686110d1522be2cc88aea99f06fc73454cd82a604caa65c6b90aaa46a41ce54c98cf61262a63c6f90e9d53160aa8136a463157c2319230a987131429352338aaa48ca955c777255553063278292a89f096412e944ea97f160490354bd84860af2a5dc58126ed52e616e9205062552de16f8394a96b19c491e54b38e0e1382a58c58526e152be4398890a95b4af443054ab8b5a11dca54c82110ed529e2c1874aa94b1c6c37d94a385ae1aeaa50c24d0701527e2c08526a93b17942d6549b85ba04641875499852e0a4c0fc825d0059525e25f9392a62b0fc498a53b58c9e4ed2a4ac29d0429524e17a81eea923041408186baa91f008ca46c0df0181122e0ab851f0265120e24586170905522e172825f07355226088948786ba52163f48790a907008c0158413016a1b640fd864f0b6d520600080a48ecf00bc06a8766a8ff0344017804101da51f6a2a8772a8f718643148486a8f30c1c092547787c20fea3e8c6730ea50ace3ba87d10565500e03c9402a8e751cc08954758c22187c2435473901a1e4aa38c243052951be21e8776a8db01f4162434f8df61d3a1a3c34f0d5e0d1a1afc1d700aa015c3de87e90f6a085c1af85d903e151ae27584ef0d7551a643e8890a8770374a1d4107820e1aeaa33c0ed0225519604080a2a8c7078410554618222517e00380a2a8bb0ce419786baa8b71ec43c180a2a8b35014089545781de044aa2ac78b02251eb610b87b70f59514e3da8790a8a3193c315827b0b6d513e16e802ca89b0234a25c0dd0181512635b86ab0699511e12d934b07620b641728293052a5116121820aa8871b740919441861e0c4ca1fc24504111c6638f8719287b4a8c52e89af07422bb2a1dc08d016929d636686cf0d8229d2a1cc9ad074a2baaa1bd1d5113550d637486e7159550ce16791baa86303340659060a85f03640678e649e2300c401a80331e2120d64358834a85b056c1894d0f9ad2343c2e18d7ca857136c0895429866604daa13c77510d617daa12c6af0d7214a2a11c251054548462259210a843075c0f7541f84fe0822a0ec71f05be472aa0dc25b073150660a98136a82f037c061541587a2504e3358740a82306cc735540f8c320e6a9d7c2cb275d503611a925ea77f1b249df540b89624ef2999c6c92665502616f83d327e64fd2a03c39707321abc310874ca7a718e49e954058f0a1e3aa01c0730589500622a847aa7ff035425692a1014d4ff60808132a7f70b2c19353f984964e9a9fbc25b07620e529fac6fb07a61d329f9c62107394fc612891aea7df0f543a653ed8dba1aea8e0c66b23814fae0f686cf0b5d4fa616588a0a7cf1a5c3a053e58746226a9f1c6d70e611da63fe8768a7c30b8410f53df878a094445253dd8bfe1cb29edc0d101514f660b58386a7af07b417d49b58c7a26d29eac4b30a994f4e1fc85b0a7a3081418953ad87ba0ebc9d6538d82464e329e7c76b0e594f3612182c48edf115c336849c8c1f02f422982a70ede183a9e5c6db0b694f26304854aa7631b2c31f93b0a78f023401653c58cc64ebc46191daa78703640e853c18cd2476a9dfc63d0e594ef6095850f8a62143a9ddc53109c14ee631e9212a76f108428951a582a204c2431c16b234a15343038862a76b08142db53b38dde217c3b688a1118e18048ed49b58c7e26d293bd27706494ec61d3872ca75f166437988a0a75b0b641cb52198cda48629d5c26107314ea622b8455170d49d612683a524e94e9e05e866d05454e963fc878d022149660959258a74718a414953a1896a12cc5fb539f82561bd492c539d88ae02f4336849aa7370b3c1c1539982ae04da9cbc7a110c94e561208222a7271b7409184f8a7231b64209538f8a7a12f427c538d8dba0c3a9c5c15f06e14e2616c830ea6970ec49a54289851218aa9c3c15302614d462589350a70b081432785bca70711749b753818ca64dfe1dc8730a6fb12c4270529185b21aea254d29109514dee04b80c4a6f3096c901537788ba155a9bac50311414dce1f38410a6e31bdc339874aa6df19549b6c0b3090d4dae36888a0a47f48fc2875369a57a16b29b3c41b0a194d961fc86cd0962138441c88430a1a4d8e20d85cea6c305e4919535f83c2081a9aec3e30855) (ReplayFast.packedGroup 6 0x4cab0dc09d011e121ab0cd13b1e661374895561789661542459c8b30c52156a1c7c6b9071e157228dc51b242e14b22e5c66508424d1c2e55615804a133ab09c64f2c2309f42db51bf9096144a0fec1fd237d583e43e85caac1b084c19282a12c171f2c3ee560982aa04ca04bd33d018a025c1cd5607859e05ac25a9605a3aa4e6ab01c1e72c0318dc36385aeabff19240598887090e07e422d55fdabf605cc2ac855b099a118c01655fb899611842ab55f988ba02cc32a8488abef1174915542da85a0c32afac3eb2b7157ce0fc81e4abe30b649a55315816651ec2419315110d57be324825b051d57b6a45934b0411541e12886670e2e541aaf5d3f50c42576a93bc21324ee57a62ec92e6ab3319ac2bf80bd2b321d02a5dc4c52975579e16f839aabc71cd439986110d421d32aefc6390c7626ca456c7350c2e22b2a91c62f0bae548c2eb92e6a9430b341d094a0aa971b3c3f987f1257a1f542d7870905f52ffe2f28bfe8c1f19b430755498b32552aaa2c1452a8914de0a785368c4f189caef4309886e55220adc15b061152260a39488a8a3167ca2853478aea4d1a9a1c6e726854ef637a93bca7671c4c9d953c58e264f12264c04d099111e622a8478a36b1c5c8da425d876a097260bc6c9182d51fe09f947ea8171bd4a0548638aee218a3fbc5770fed4a263669288abc30b3caf155b98ce65782a9fc1472b7154d60a39534aa3f110ca9f40a7819e029a114c2292a3d53d632494f4abcb051408954938466524a0eec59d03b9573607295ccab93055cae453e3876e4f8aaacc1512ab150861149420a93b18bca4e4d238c26348aa3cc15b28f122be33288aea9bf190c969541f8486507aa18c0cf286150be06d942ea8530554a1449b58c6226d29e0c57f2781221638b8884913b1bec44e53858896537a3e8c6f70fa1187636d93848c2b185430e530f83be4c3a905c44b241547f601d91fcabc709341e18380abc31bdc2e755df820e02740be55dd834e06ac75355db87a652daad8c2dd2b61576622d928502e20e6aa96c1492a594e762ba939ca9af0ee439a425d8db6081444394d704ba096401682dd02320c4aaebc5730a9d57569408386aba747443a055d18dfa1752947c247251d573e209802501695736121827f058d572e1218206ab93148409a55c7913e1f6419255c58db216eaae1c07d00ee09fca0f95c1804602d29e5c20727960822adfc07d00ee0af2adec04b005a086c098542b81de0524a1555bb829e1dda1fdc6490d0d001601a88070eee00141fd55b985ea045aadbc6110c420a3aadac01f0825026e04e809b0c5556ce32786d90b6d56c616d802c9f933f242238fc0a52f18f422a856508ed0cae167832b252e0e02ad7c6f921a54a4638f9290ab5b1834303882910fa126433d85c6ab574d2c8f895a982ea05c4916537d81c202fa60bc56726f92f86229847697af2f845eb8575182d2f862bd857117c1569e322927c8547198415155a58b32196c3b855a38e661b5c52d55a187a202f4716559d82a6567409984cd0aad567e2d1859f08295666acc81c8ab3b054c29193fd0ab9566e26285870aad56663cf88c6ab2f10842ec91a6aab710fc1f0848d2ab5519e09e9466ab2b480429186baab271494099559182aa0ccc098558fa4be215429c558d8f0255b2ac5c6430b6d041e0848106ab1311bcac3c0830192029213dc27b0c55108e2468422ab0b00d421f925eab07113403f55818e0e14eaabfc0d9255555f640c8060aaf71c1c29c41938202064a14bc02101810a361468619052d55e60b0953aaa73109ca9c83feaa0354043c9557782c60dc2abac20729ca082aab9c1552ae3140409b5455a8aa2142ab7c0d508d60292ab6c0850149108e21c8422aad712fc2ae55698df61d32ab3c24106d155963218684aac752440995561867a0d0c35d555f889a10aaaaec7a303a1556e2858422aab303e40995557866a0cb435d5555897e1562a37c04528dd554e009801b00fd5546008801900fd553e21c848d094d51863c09460a3db051c17991ed290b521408b554d88e20292aa5c89f10f2172aaa4c04507c24d4a184c12506020c2435d4093828a515a048c091012618aaaa3c51d2a79551601881d10f461e943c595438eee000c08954dd847a5372aa0c341241151f6018947caa7f0f842e18424814f020c23580a6aa7b055c9fe553b806e038c03f5539900a2042a9bc3e7082d54d607782f5022154ce0ab851d026554c60158027082a01ec092552f81de052426d952d82264ac429a45238a460414099552b8202485aa94c22903ae07c29aec44b26b94dfe32986a526fd549e2848cc0aa4716bc438c87110f1545604a922c9a471894a914cf9aa2a33e469182f7192554960658c7aaa470a54a22829297ff177c5ff55218b86299aa89c5df16cd301e2d09513180e0fe45dd8bb58bae2ed2a89c5e50bb22ecc1fc8c04a58b042c9164d05aa26359421f8d7899ef33dc9628d04aa3f0bdca10551d81a2546e04280a2a88b167c2d29444aa33036c0668c7aaa2f0bdc5395515aa2a325c1788c8caa2b0bcc17a8cfca85b0daca16837099ef08d41178cf6aa27111c2218d5caa1b54343b9551181a2036462e550f8eee1dcc3c194618f165182a86c78b022d542e18394eaaa13023406042b38cfe0aca688cd071a3e08ac6884d078472))) (q (q (ReplayFast.packedGroup 6 0x13547a6575f883612629fcc2ab27f1117e056845f090d101e326845b080e00b2a60c25b298105460a88134aebb02f42bf8ec0880f101c240575b817a1dba9fdc35727f54cd692c8571266a2112bacc25b05795d1e3508528acdb5d1c3974871abd221c499c54b38d8652ca92cc6e90a6215c492c54f7859e1c540b5972d2cda53dab9dc2512e755d5e9398380a4eb0e9493a9273a4e61cb2baac66f2ac95d4eb96967eaea315c4b9844cd82724904266574f8faa0beab30c6c32cc15cee31e85992e755d3642293bcae9702f47555749807a00dc24457478d4e155aba2c6a121a553d612295b729e95d0e10987f1254e0c92ba0c3c32e455cde1e182cf0ae65cdab9fc57d28155c2622b9708a79322dc45888a110b64f22b9ed4910271583eb078848ae77084c30754f7a9ee0e22b9cc717049a59062299640ae6f12cc334874111825b441cf8734a6731b0c99c57358aee5cc2b99c2130b915cc61e082cf0e2e12cc0b5972d0aa65cbe306860923aa2292b96c3c1059e05acb2d572b8c5e0aac9f59729a5964bcab93c133068d53fe166824d03da0e1ca7f82feae4b0f242be96d111821d0299bc577266e5052b78c3b32de15c8e31d971eae432284941c85f0a95139627292830a955c7e16683a1294207b4aa554b387f252cc91b571d8c8a4f8ab8dc6d70e655c663228734ae2f0e1cb8ad1d310dd5c4e36b83b70e6559ae0b5871727be596c3f8966b0aa55c461548688adf719b42298770a6670e94b7d9332ae1f2184b50c4572d415c3631082928abf190c2da417782ee118c2af570b8c920a4ab84c42126855c1e8e993d8ae0b065c0ce808f02f9541e2cc9506a7e30f149f8570382f24d2ab80c1e10d7559c61709670adff05e4af8458787aa161ab7ec6450e5d5bee9398894a5df15642ad86ad25dd5be616796f7a81612c4b7ad6d1108948ee2cc866524755bce3f796b306d95bc639986a70d525bc2acdd59b0c3e5b4ab78c17907365bbe314855cacbf00ec01c8312911f16643338213111d4c5e40f92bd0b2e18e4b2f9316addb19c4b75c6450d055ba60b59030adcf091c9c556e58ae64a72b71d23527915b4638b87ef2da15b8637e92c08b0f1be42c3874ea8db01dca3656df8ad64dc2b6ec3af2bd55b6e32893e2adb30ef486956d78d4a1cc2b6ac17923515b4e2c3923cada35acc44f56cf9d7e3f4c0d3907cab570ed416c825b2b56221c0fc95d8ad9b05940cb56cb82d658d24e5c9cb0bb22732b64c25b2bb55b1e16b811d06ce0c3ab62c6730b9d5b0e2278418acd312ccb3456c1807a00ec2de45278df2149ab37c6c307f24c8cb3740bf81be02fa944c4b32511571e25995c6899b13348e3566189625982b5fc4b10a1d5af632396bb88ba121ab5cc5990cca115c43951c9a39216da007c00f0f1d5ade1ee93f6ad6b05549334ba78ace158c5d3569d859e1b24b4e56b38c161a6c1c0569d89625a72b58c56d25b94f562b193d4ac2f158cb0b534985b24d22b57c4470eed5ab6353855cad570fe45f056a981660afab53c45310e55a960d98edaad47108475c56a18cda21cab4fc7b10f06546ab4ec6f523755a6e025804d0ba95a663148290a8671ba4a1956978ac65a562ba929c9127084c4495693a542129ab48c3b126c15a3e0ef834cad1b077c10f45c98cb6177c37285c8ad170ebc9b0568987a64de2b43c64f0b715a160bc94bead0703bc08856818c9a16e2b3fc16b2c7546fe378859908ae15b421091bf0ef959f624f8be0a6434c842d8467787f21b342cb84550ac218cc95e881f10e648dc33b8476acf718ec2d65679876a02cca3d924aa95352a4a00567789c2210434f5675ab6e1a1ab39c4c50d7550062b09400ace30b8c01653bb89624eeab37c3f9293937ce6fa84691be558a631784b30d8611541fc9629293a059443b8821108211ec27380a1021a066aaead5d52c6959b63f885512cd718244505669acb658d2b33c8690ef559960599474abe70b6caf956638ce61bdc2e856618a621392b2fc24910e5597696393a6acb71c5c42f8865114249e430583888823113c2085659a27a06ec75256358ac258d2b0cc16b23ad4d1e2109347115d44a61da81d3023a58f2796d1291e5a586284dd09b1cee07047c455f384b257cab2bc6170c520a52b2ac16b08ae475ab29d44d03315856b0a817caca300ec01b828cac9f05f407d819c8a1f1b9c287564d805205f2b25c10702f94f4636d93d09bf344d42358df8a7d31ba49f455c78b32571ab24c07900e60af2b23c45308f5591607280b4ac8714c461256418c8221cab1fc247057957760fc8294ab230404ac843e587ca1192894d61909b6137c89450979ce63e140e090969e635774b1f4f2d9e5a135c798563fa0da3dec0e08e66abbb57747dc81af1c7d58f6059819ca6f30eb49bc563b896615d422b8552ac7315d43e6523180ea01cc1b848bf917e48c41cd41fd8db607f261dcc451876176461f4f498bca310223fc4df1e9111f623e847f0c55571e10995c6ac6b12ccb1a5637a57a207c98b563588aa1542b14c5612c5158ce3d5886eac631844b17c61f090158b61f28416ac57091c1b84415889e1052b14c6cd0c5e179425983f908aa16b4a568550ac4f067407291acac4b3ac483c81a71f8907f632685b503fa16dab11c3e5082158860ae8124ac3f090410f561d82ae) (ReplayFast.packedGroup 6 0x4e0c890856316c9097612b8357001e0b3c12e973118660f0437494bb184a12c40958bf5064e15ec3ef884b0a1d5cc612b91c325860ee4b02c3c1001e2dbc26a89b084bb097418b837507b2095c175836b09660d5c36186e9059e1c5c8e1839f078205ac6929604adf351d492b56f7801e2df2b7ac67d1a295b36b24868aad8b1f1c15355f98e565dfa9dec85f10ca228493c860b070d4dde2278544899b160c2664257a6ee095c1ba831724ea4ef452955c78ad65cc29dec31706ea4ddc34f82570d861ba4ba88a50a6ef095cbc644cda4aa1ab49bb4257899a095a98ac3c10d861ba4b7c44cdadb61b0c26886e9059e0dd418b84cd0ac61d6c39593150d3e49d4bc48b5f09620f0454396d10ad65d3298ac4cd0e561d6cb6d86c309a2003c37482cf2d8a2df41e094bb150e5e242b596f6899b5b6c1ba8317099a1a7cbc5927514ae2d8a93ac45d0b065e142ab4a578d861ba4ba8469f8b0a1be4bc144cdadb6003c5c1425d801e1b0c374974f17e9095e34f875b099a097412b84b10a021b0c26886e914b22a1c2c1977314a51a7e266825d04ae12c436186e9059e0dd418b8a5d23864c641cf86a12f0615ac1e096f527791336bc6825d84ae295c266875b0a6212c428086c30dd21a7c2b5858325324b7cae38921078249d49de969d134a21241cf872904ba4af498a8b5aab8f12c4bb95299aee62d7a34fc75b0d86134437482cf0e2e4dc45438b710b3249d4bb9869f13562d7c42092992bf113362668256950f164c2c681d32d99133654396db0a020f040958375062e2d8c26683d51fa5295e12b84b12b8e1b0c0078a5716ca4e0c93a89b0ab8f5b6c280800f06ea0c5c5438c33099a0f0409583d91fa52a1e2588a578d861ba4bb94257aea62944bc695c723864b0c1cf83b90df20b3ca5a858526e21d3c1de8a5710f21fbc1c092d104ad295e54389d52e66295a543ca8113ae57a4543578d801e297aba9d6db2ea65e22bc5d6db2f13003c5ab875b16b25b045a957758b261634b17929eaea75b6cae352758c7e49d2ae3d4bb0d861ba416787172f121be4a5a85850e9e4dc41de95c70e125dd43ad8b5f16e25d4c5025775859e1c5c5b18a0916ea5d4e2599468ab8f1b0c37482cf0e2e5d4c3ad8b5f16e2571c50257538d861ba416787172ea62d8c5048b7509665dd2bc4d4bb0d86003c3748b6509665dcabc3c58326ed5e16356978387aa1d3ab62cb650ac615845c196db16555b063389256a6cf1bdc9b896c50ad64d9a325c64b2d815e06037803b007201b41b8830aaeff02f475f577d8c2e1cc2bbdc7f1070d0e2612681b307115de652c89d505562622bbbc35713a95dd62ef9468aee70f04a7b52d1859e4b42bb8cb6f1e9a2caabb7cb6f0bca2df2a5ac58529695db61288380aea730bc25994f6ae9f12ccba957478b021314ba38730ae831b64a72573f8cd25902090c6dd09ea13e42058120ad4f13e427e854108254be631e96a6a2f3160425c4d578c3e12224c0c7170cd6094443944d58d820b3c1ab81ed29420e84ba787f084af09344c042558bd60952007c2570eaa003c1e186e9059e2d8c19288c10fde4f7c504400f8eaa095c1e1873906ea0c5c00781d507b213545a484bf1aae12fc18b85810b162d5ca0c9393025629741b583571f5d355e59d855725f25d7450444d58dd20f0c3aa8257001e2cec9e088c3108e15fc18b873906ea0f6416787170d865cfc5ab8581297e45e46ab817f09aa2282b66d62f0a89003e37483c30eaa095c59d93c111821fbc4618847254e003c167974116ae04acb9f832716920d5c52e8a0902465b344425741a97e05944428a08ae4b113c27e562f8c8e113caf0d62f24ad0486090807eaa970fc427e42578eb2003c1e191dd0e6a1ccc36b862d0c8a194c52c8b692e3e26aa07ac25714b9003e07a800ea73712f429e9392896f49e446487f50eda12d42b787410c0a154a192cb3b2ed62d8a07ac7552a960e7c07a95e104af0ed44d740f58eaa552c93c88c92e81003e3aa954b2e4a0e7c3748a5d06ae1b1459d893f12760f0c16780f5001e2d8a07ac93f12760f0c16793c1118623043ea92a70fde5b4417e82fb064e0c949cd921b01ea519c0eb816504ae1e24a5f8761096e2d5a25cc53d0b21003ebb588c311821f5495387ef2da20bf417d8327064a4e6c25d84b928ce075c0b7800eae6b4b0c397864516d1552e3ac97252e6a0ee417597250786552cad392c313425c8c5a15735ae6a5cde1db8a58ae6b569c1db8a4eae4b5c9436187550dd25cdcb9a8b62ae6f5c9436187550dd25cda9b4c8910e0e4da2b9bc39f07865cdc4609741a7822ceab9bc2cf0fde5b449cd84b102ca52fc5ab5725876e5c941dc954b8eb229641cf82cf13565784aa592c316d15c961db83b90c8a0e7c96186c30dd20b3cb92976f2bc25db436186e92e6e294cba08b5aaedf2694b9b899e8af315e45a65725a5860f0c1679725297e05941c1927911925dbc9e0899eaedf49e446482cf27825db6599954b14995c9696186c30dd20b3cbb695e12436268c30384b12e495db693c88c927822ccc526899f2a9707b431d954aaed719a42b98740a65315642ad86a726515da633485790e815d9e06d8772aec719acbb157658c2e187c34257638cd22862bb0c0fb2c4151a62cc946925cd59de43e92e69e9b165c1fc967689ab)) (q (ReplayFast.packedGroup 6 0x2bbc1d991dd16de250c4a281fd16ca491c924873516562d2c32285612c522df20fed6d5114d05ee0788aef03fa2d940bc8317275a0dac7a681fd16ca2cf40788aef141605e418b80bd07962a1c1ee8e9d04c202640bd838f073907f659e81fd1656114c31e871101e22bbc18b85650b5a0dac7a68a5f14160f2c54383dd02ea46dc69289b1243222e49d845ad83fa2cac59e80f115de0c5c2d682d908a618f43888a0b2d6e26c490c875b179a2df22d6c1fd1656159459e88610b5a12d42598b5927362d2a2d6c575251507f659e86bf0e2225144a180f115de1ba418b85ad136218fc3ad8b7d0c8e117c43a8b650fb645e41658a5f075e48c45b786db03fa5b34345962b293548c60788aef0e222cf42d689b10c7e1d6c5be83171286251443a8b65179a115c3238a0b049619b41b688792bd24b4c5bb5179979a115c91888908fb70c5c0788aef128625143ad8b7d10ea2d9459e84b509662d645a587db27360dac8bc5231a432282a5e6c5970b322f345b751798c8e117c543c31714160f7406280bd07963a7243ad36108ba05e41c791a907ba0e722d6c945128603c457783b104b6221c059831710ea07ecaec92510b5921d64a289430b5a02cc32a944702e20ec412d924b110e090caff94632d6d1f6e1a98f4d0c3b0ebc09186dd271116b63ad8b7c881f12d42b6928a85fb4ab4a8e40f1801e095c1ba86e9062e2d2c30e836b1e9a297c36288751706535c0788b6f05fa26c41dd824d2226103c9188b58881f1b6425e853d081e13e4595856516ca52fc0bf917885fb003c30e8a5f0d8a21d45c1875b16fa03c45b7864304ae2d2c36c94d71e9a0c5c1b5837507ae282c1df8a87221a2ddcb08975481e3003c30e8a5f0d8a21d45c186370b2e535c7a6831706d6095c5a582cf0e2e0dd437483d7141609441df889b0fb61fcc3f88b59257a1f549f4853d05fa03c488f87072a5a11042d651c98ada1a3230ec257001e2d2c16787170dd21b74091912917061d6c35f8b7d0c3a26c431f824d074a282c1df92d1150e1fcc5bb87c523922dbc9e887092865472632191c92ea950ce2cb87f30fe24af4450967b095e552a9e8c00f04ae2d2c8948b830c3a26c41d2824d27362d64374923187821f6e16787db0701187612b800f169644a45c186bf02461b744a28943040a0ed45b78637141618741a9870906160c3c0f381ff0d7216bc9c9886f0a8615048e9807f110a07540b291c48c3b003c12b8b4b128625148948b830eb62df450583bf062e08145b782cf0dd249dc30e8b768fb71f6c3f85129876e492230ec66f02461b741da861d07f648c4a19962b271601ec1da81230dba150c894819d09f213dc055948305851876185830f261e1abc9604205876a048c30e820527a21024a2755c781da51f2a7ac45510e5535e1d18a5ea8670ae4a7a53eb8dda5da29e9c6cd27a548de3669236a79318ec9f548a7876605e41cd86a92efa229a202c6a9080921d612b800f10ea191493e8b4a90eb095c00782cf16961cdc92492c3073e0edc5b78f4d14be5bdc2f2887513614da62ec85cf1885081632783b502461874102829527a2102405595b090eb18ec9f581ed10e94cae32386848e6f0ee43298736a5330514a3e440f897a14f42075275944e28cc2108a18950f1ba49688a870fe61c24b3b4a87859e5d0c9684a1f8b061f7c397966d0d42187ca5347df8b06184430b865ba94e1ab42ab45878b0a48f226ac5672d390c9e2b185671741095e1ba83170cb6161c12b8583143d095e32d84d504ae1c5c1ba831707aa49fc1938b1f13fe2cc493a973b16b9161e32d84d50eb6095c36186e9059e0c5c5928931125a159c31e858716a612c494c85832bfa009c09581391fde15ec59b45878e2e0dd42c386f90b0a2d7c3a593a9140a4dc4259865904a21f7c5b8465b89aa095c361800f0dd20b3c38b8b2b0ace2a1c5ac84b10a625dc432d83c12865196e007865a979b537c5bb4a8789aa003c12b8b2b0ace0dd418b8a8716ca13142c0817707b22cf41e08a0b018a5dfa543c4d5001e095c59585670d861ba416787170966143c5b78a0b077e50cc32dc3a3074a297c92d89b089ab0c9c26a8bcd0cb62d8c2c18375150d469e30f85568cb713541938b63062e0dd45e6858716ae14c4258858326e22dec5ba8b3b0bbe196c210857b234d4c562c08592979b003c5c184d5864e0974b898bcd25860dd418b84d50b065e0c35086ad265513561e084d4a4eb0efc4ff44d589aa294a7a6c35714bd2f36007971314be4b0c12e96048a1f1b0c2874a87862e287e1ea92448a1f165c7a683f90c724da2193c2570d86003c37482cf06ea0c5c1e0816b2ea259a4595869f1639097632994d684af143c12b83a304ba1b0c26886e9059e1c5c19386710c8e52d454386890ad6160c15485f907824c545e68a1f04a259749f245f98966158c9e4872d0bf217f4450885f23610c9e287875b04ba1b0c3748375062e0c9c93a8b5e89ab2d6c26a89a48a1f143c12e8375062e571c93a8b62ab8f09741ba83170ca2470c397839f0d425e0c2b5825d06ea0c5c93a869f262a2d3252bc7ef25a11f7e2cc94ae8a1f09741ba83170d3e143c52b97888a1f097436186e906ea0c5c98c86a12b8e5e0a193c4b30ac65dca12ec25d04ae0e8c390835705d6003c1ba831706d60f641e0910d0776) (ReplayFast.packedGroup 6 0x9445b1838502ca471c594863907022cea45ec66b0f631b5c50443258296074492e835c84ab099c3aa83c90d7a1b5c5b3826713ea09543d886e30e26165c35089af0c7609345c988bd10de48dcb3d8b2907e2191c240845108ba2cec1928669236522f645e97630e812e4e37185d916ea19bc9608211141250548e088c5055209a495e932b27a62ca212ac2670dae207412a87b18eb22dea12ac81d04c6099c4fa86e30e262d9c2cb86d705d60f241d587f90f6250145948639167619a42298741118a4af443993d304aa48da5c4c66f26c527d636e86d7103a2d224a6c2a9265520763aa826685a30f141c2426785a2099c5c043798aea2c02133c37904ce207459c8b67172618dc38885970dba25349f58b47135a2d54a5d8b6108ae15cc96e88612432281a4a6c3d1140d207613394051039099e36e8267168d228e2bf838084cf0de4133886111722e4c5b386370d7a24e449a8b270ace1cb46168a07103a26b43248b3907a215fc45192d316e5099e1bc826688f727a41e189f484cf253459392bd16ce4f4c0f383f9103e2e4c31b8711103a165c59c866908a6099c97c847b135a09240508649052a281c1d6898115d5099e40f845304ce5cfa578c60d04cd283e1e493ea929b2d9c5c986370e22165c5fc8567129e25345d1968b17122bc41e48669141e4fac4398b9b08a2494a507c251141d0de6460923517262074614872b06f2501496f8c09127226b4616c3a515d65a2c5b096e516710de636e8379168d305e125836c86f32e4c46288c118521cac1cf88c3107a4af440e8b670d7a24e449a8b2707f24f4c0f3868b06f216342978c1709d22d54086853f061622642c94379926a24e491a8b930e222d9c2cb86bd0ad61f345b085812d162ce45aa8aeb0cd24be437684b106f2227a614c76b0fde2d9c5c986370d7a1cb45fc8c291812159c5934c29903a4b7ca0286a7127226b45b0968b238e2bac0b2824d07920e12604c6dd168d2f4e12896a085a32ce416886dd16ce20745c986a124aa15ac31b859718122d1c4d68a0704962f4a604c81d0d4219c4a538b6097f31b745c98563168d233e9209429026e556403c95ed06150b4635e86dd16ce20745c986a10ce2529c92a856b05a22d8459c86490e7218dc33a8b4716021d7c1cf88cf1066281c96e88611052158c22b8711017a19b496c80d9262e127421c84ac96034b742b1921285a3207435092550ad6434c1de8671294e52d4168889d16c20ebc5b38b930c6e165c36e86a91672115c5808165073609245a38bd38e224b7443096a1140d2c0658088650f4207240e380bd144a04ac4f44b01a5ba154c25a8bf885a31a8440e8671294e2d8440e86a124aa15aca5a8b67172618dc2cb86dd05a212d45758b3902d6115c2a988650f42477c50342d197a62c14512816b05a2477a416d65b0aa50b463cd92350f3a1c4496e96a104a22c0207bc0bd02561bd42b884b30e2a165c944939f109221144268829246a227c3d0939d0ede58ec07b82d10396036421c841f02d21d8441684ac97fb1bd4ba84beb89660fe42b084e687031c4c334845310e61fcc46293e707012f86b078512903b2e4c40e8bbb8eae2de240ecb3917762bac5c0881d1726281c5b386370e22165c36e86a7127224d45a3978716c25a5c22b8861243250cc4d64bbb8dba2d1c5b38b93140e094431b87110b2e2eec5e5d70f2d2d2eee40e8b810d4e5e1c5b04b938dae2dfa50ec6f1268d207636b881d146e1b5c40e8c4517021b5c36e8c0f17822fc424f8979234e30c24bcd3d12c7120765c086dd103a2e4c4bc91a717f925e636e8c090aca11545e5865f093e28742ba8b670c6e1c442cb86dd0d7a1aa49ce8825246a1fbc3b5836d0a9e46d4396824902ca2c041cf839a92ef15c4986481d92ee2e0440e8567234e2e8a40ecb8112f225dc5b3863717762f745d1865f093e114c1fc8be1103a206c4348823246e175c61493712b7215acbaf4bbba34e2e024bcc9771702469c616497796ce18dc17586bd0966158ca23897712f22eec1fc8beb10c2217c3b692bd103e20f445d93d3246e4a5ca0084e709c21cb4224823501aa0524137950e97d75a5c5f5544796ce511c43092bd103e4f745935447ad2e2ce29eec3f9246e19ec94b53898fde1dac9ee838496cf1b6c5b58b670dba1b6c5a14b67a7121d545b354338caa50ca5b3c6a10db64e24a238b66a89f15d4b4b80bd10c220a43b754478eb62dbc5b4867324fe4dc4a5a94a7077a15ac5008b33169e2d6c336845725ba02f49a1886110be106c3e588470baa49641088aad054e22741288ae496cf4e2436d8b670eaa2dbaa19d6652b552d9e9c486db16ce50cc338875b16d150ce350943316b61d2c2b5858516665c245a754338d42529aa02c0b32df14fa633894a6a34f1a9c3508583234e529a9e8d31b2739225e2b795d3112d4e2636d86d716d930065b085e516b52ffe6008c090bb230125c7cbff171d4b9e5a28b430bca2d1a61ec5df0bae30f27d4ce4d243e3fa43408fa8a5370c5c1ea525183da492a133c26708f5492e3e694ad27a548c6226842ea41f192494d51798136592a7a6c0e7058d3496a029466979b02540be4a8785961b4444f48a79052127243ac44f007a011c070928e8fb706dc7db45ad81ca0b1a1c7d23707f252a20fed20f25cd05ee0bd8b8301e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a840ed90d3077a19c413381770dce025c2988b670d7a0ca438782110bb2495c2e88b848a1f099c07b875b16ce18dc0ed86a1012e165c558867127d249542b5850f11f62a9447c8aab13ba27d43808aa30496191cad589908a1f076c350826701ee1d6c4678ab081ef076c350809702ee12c4133853116ce1b5c35e893f12762cec2878ab50f620f2c09580bd0af619b4b5f9597109221345ba87cb0f4219cc0e694a702ca2d8caf880f727f226ba467c3d521a522f60ed8911173d21e68fb822290e317942ec8b70904315d492141778dae05dc5ab86a103b6099c04b8b670b2e20840bb86370eb62d4c597925527d215ac5a6870113ea092c58e940513451da63b48ab082ef076c1338097119e16149b894b50eb620840bb8b670d4e2ac445e8b712bd221c443c8b25246a5e1cb4b8b5e919f076c410817704ce2d9c36b86bd0d4252d446785e50b0a1d3c9b8874b077a245c55a8b3b16ea02f4a9188b503ce0aa497f83ad2b6d245e35081db04ce025c0bb86d716ce2084a5a88cf0b0a1d3c1de86a70b0a4dc42f2891704ae2bfc58780bd2e6621c445a887f15e61a0493d9787273a2c3248bc62f0b2e2a7c56185eb2b362b42467c6d716f520860ed826713fa273c3d8476984ae2ba236ec25713e1143e5768257156905de467882103b61b741e9826716ce1a8448b8b1702ee2d349f4876882ef099c3ad81db296a16145b380970d4e2d7c05e97870a1e2c940bb83f90ace03147654917922e2c5e4fe89cfa96a1d6c50249178c6e165c48b94b512361d6c574491b8c6e165c2f549178bd62b82467c821165e076c13394b5117b1d6c59b482183b61b741e98b670b2e1b5c5768b5714122ceca5a8b7b0c5e17ac8d38b628bd71c5c2f546dd8dba076c13386a10e9e161486987698eb62d4a36ec1db0d421d3c2c286d716ad107e2ec88ae84ab05ac9ec869d0a99093e25a816b0aa5025e3b48b6704aa18dc04b81db04ce165c36e86a115be093c5a089fb0e221d6c5a292550ad6107a127c6dd04aa076c13386a127d2093a3b4c6dd16591b6e41085528bd715d420fc16b08ae2f4c3f9886105a74f7c34e855284a705ac22b91df0f3648d43f785530d3a48a204bc5eb012e076c36e86a127d22d1204bc09704aa099c36e824f8eb62d1204bcb6704aa18dc1d781db06ea099c2cb86db0dba0bac35e86a90d4219c4a5a874d0e9622742b588cf012e1c445a08917123627ec59f8aa7165a1b9c25a812b0cda115c05e8e410e564a2c430885f105221cc4e788a1093a093c12983a905a6107c3b4482190ca1e840e645eb84ce1d6c12ac6d70dba2d220edc6dd04aa2d2c45e85eb0ace076c4108255167922f612a82670bd61af45b3875b16fa2cac45e839f2df218dc3538189167a471c1bc8b64917b09542f5894512862d9c31b8597117a26c458b8a0b2d162cf4125870116c92c5e13385eb04aa22f44d8875b16fa2cacb7c8aef074a0f6c5058b3d289a0f14ba548bd84aa099c2f58b2b0eb650145be47018e222f2a307c3a5136117ae12a86d71705143e36d86dd270a5b0c45e41db962e2fe4307825504ce2d9c36e82eb0d7a2e6c6148b9316960fe425985650c6e1c442f587010e0e143c270883f107220f495e881f10b622dc9e99297280258d439681db01aa09bcb4f81ee985317645bb4b9b96ce099c2ec825516ee30a45cd825516c92e6e3378b9b0cde1a9c2ab86170d052e6e3078bf91726159c5b386a104aa099c2b5858117362d62614c2550dba2d2a604c62909012fe658b8b6704ce176412a8bf90cde2dda5fcd257162f099c12a86db2edd2b66323848093a32c5c12b8ad88c1f1b5c12a8bf50c1e27442bd8c2493a3183c36b825517ea27445d1c5751865274612a86d704ce2d9c2f28c470bb2310c33786830c2e494a307c6a10dae2d9c13382550dba30442ec8c4317461794623866f0db64e1492b8bc50d4e165c960863917f227443078c0923fa4bb2604c56b173630942c089f518652e6e29886e726c9183e5fa82110ac230cc5cd8b170e2e093451c83c50c1d2fe63248682974717642f28c47188619bc9b4482196ce0fe436d84670dba18e491b887710425aac8c59385082e10648c9802500ee123c0608edc97272e4c488c6a10ce630245fc8ba312224dc42b58adb16ce18dc388859702d64f544308b1917a627da5d1c6d71651244636b8b29172649fca5883d318522fe45d1826716ce1af458e8911121a2a8c4fb85310eb603dc58c4c298d4219cc604d4a7163d2fe636e8b1a97470ef493f8b9396560956133875504aa15fc5c4c6d71675273e12596a11681207613980d304e1095613386d7103a1d645bd881d04aa1b5c4e78aec93eb1f3494488610e0e4af491b49cf84ce207437186d7139e2314a0a8a08939f207436b8a09103a099c36b8b3b0cd227d4371871316ce1a94a0a88c31182211c91a89cf16522e8c4d795f102ca58ec5b18b9329762e24afb4ba396521b8ca0a88c3108e0f443e587130b2e18ec12596a1274e2d8c1548b9329764cac5c4d3510cde3d1a4e7d2bd04ce2d9c2cb86d70d521a8431c87cd26722d8cb81882908a602f490c849d1712273a4f7c6690cd627ba5cdc1792dde4d2212ac2670eaa09525c9cb2929762d5a45ec6a70d42527a12ac2670dc61b5c45e86a704aa2d9c1e4874111821fbc2cb8a090fee) (ReplayFast.packedGroup 6 0x2b9c2e18d590a4a10caa4ad49529cf030c63b54c998b6507c68c549fa93e52a61178d64a93f031c02187978ee64da46b244c9862e342c0218797006232e409e80ed025a14042428d19045652a46b184c9172b53245ca8c77034e33a2264c6ab0d6e1ac42d086a500ee031c264949f0ee553265ca8ce9033e4cb466854a98a0216842d185070a16357c9188d58972b162c6af8d5d088a5d9a242d4a9021a188c35a859f0c26168c35281a7038206cc6748d6319a2060c0c0925d0b1634e42428d612d4e357c26d93390e562e52a58c043045e1dcaa54d21f18ed527e6ae84391ab1520e04680c701814da621a9369087a51262178d58a3fb1adc35291fd061e5112981c0ed2605511e63b950918b54ffe31186130ea71204a1d473d9ac61d4c39e9242a7f32d6c0f689a4813f00e404f53e796f2167ca778b6b27b317642eb8b78a7ab069c6324d519aa24f460cf81a118c508862d085a5047e08826a8ccab0366319a68bc0390b4a168c04a80fb005927464e88c1099fb01ec03e837098af35446a48cfd1a2e315c6a0846f04d619fc9ff53858b3e184c2d186a524fa4c6420b536ba6d6359a66eccdd19d54dae6bc85c31a19337666e85c319e94da622184491abd4d9e2d085a308594d962168d58a6c711c48ec52c9a59233d29a8c17b17014b7631286b725b94d3e57783bf156d4d1e9e4971529414d0e2cf85a523ed4ce662d846f1ab94c6e07282812c7d4c5e11f888ca5db01bc03582bca5bb56a41cd454f88ae153a217c5a10b46147c21752d989e24892921d2430c36184c34152d18b421694a749448a59353f466d409f831605fc04f52c78c265b5a94bc03304664aaa0b9c5a50b4605ca937c0d70649497630994e6a4b3184c352818f0e61490e30986a50e5e462a0b9c17324dd4896227959ea443061c08d8191013d47f62cf85a504fa47de1218208a37f12d48df51dfaede2e028e5c6230d6a167c30985a30d4a113c24384f9082d0bf66748c5b19a203440a282fc800f001caf251c18202545285bc2f305ea42da8dac6ff07a62cb28d2c24b2e55464e30c92c8a3172e0c5be875b17012eee3aa8bba9633115422b8b18a29b039cb1f507193fe0aac4d2421b8056086c2164c45ace2472a619c6a10d4e2f4a618d1971db6123c8c848d9817a2362616c6730dee5a6a60bc63f182d30a65748c2195da1d6c5754bef848208725e9c049009a14b25e5cbcb2d0a2f4a5e5cbcb17a62fbc2be857f17a1146e357851a97df2fbcb428c2097df15ec5f74bf984863d325e9cbcb162615fc57d4bcb97962bec2bd959b16052f2e59b857b2d0a2d4a5cfc3c9282a46f4914491d87a2566248cc919123a01fa5cdc0f923492e4e0269582971318a430c97488c0f49b4b0582a6854b453c79f84dd22c109c646087ef11861f5446287c5257a18ec12682cd07421b3c0f693c9243609c417d881d05fe16c4221823925c90a7e1528607053d0a8633382a0896f1bb425b4b8590b61a649454b678af604ac7f14b5d8af64d3a596c5850e9d2c8e2c195fc962f115c207931b09392c3e16686cb2ead2c36376857d0e811c06378870093e30e7c1d095a2939f1bac3a0494d8ce6086cae8493fa94224ee8de93ea923712cc9b5454f8aea153a48bc251274e4b1c8d742d184a20b42488d25d03a1233e93f821e917b159439642a1877e4b4410992c70541097e172825f073922a67559071034e3ef241dc09706260c3c122938a8f633a6c0d38fac8e1f102427e47018cca488236bc4572bad1af6047802c86a71c74b394329879215fc3a042678cca10842cc877b06da489441294c9115d076e04b803b00720c420bdc17b156d03de8fe85d0812f03dc1948b890652025a0bbcf3d09be453204bc267012e05dc29884b103b62d9c36b83530af6143a1a9cb630b064dc45ba40f78652076c07b86a1012e05dc25882670a622d9c36b83530ce249542b589f50d7a143c92b86d717262eda35ec6d706522cea1a9cb3b0ae212c4298850f16ea19cc1a993f510c259fc576450f8cca565a1a9c4570e2a19cc9fa8b7b0b2e18bc32f887314120944576432981ee099c3ad832916ce18dc0ed80970d7a0d4c59b8a0506f2246c1cf95eb15d10d4e5b3826701ee1d6c194809702ee15c44fa856303b61a84869889d077a0d4c58c8add235650144cf43538ce215c44fa84b10dce14c4b58845710be4d0c423842126ce495c591432986522d9c0ed86a1012e05dc25882670dce14c428793e924aa2b8c4ff8b310ad602f4336959716ba0d4c424936686a7099c3368b67012e05dc29884b103b61a8492a856b2b2e094486983bd27d219c438885970f964be41a994228a1f076c8d38b5e8653076c350889d07a62d7c2c1874e81ef076c350826701ee1c443ad850f06521c0459893e9166d1c060bb812b012e076c1338b670d4215ecb5f884910fa1c3c3808b5f140a529caf4867316e11c060ed86a102ee025c2bd826702565afc42687a1109221f43e58b670b2e19c49f490d313fe0ef405e866d2bd207340b295f10e022692387c09704ce095c0ed86a115d24fa45714701849659049d38353929a22f2194c0f7012e158c133850f0eb62d9c31b81770d7a04ac2b8925913ea2124422884d10864af491a883b0ed61f8445496b12cc21cb4086839f06a60ca459b435386a61c24b01830a8653)) (q (ReplayFast.packedGroup 6 0x6243958ce48ea702dc3a986b50b46167c23384170d4a104c22784f900d200f43cb92210236027c67247978d6a188c0b2855d0c4a1adc30986a5073e0e6c398879715fe05ac5ef47978aca2bdc09183a314c91d4e35a862302ca157421c86250d6e06e43a9839f07362b740b58b308ea7033c04584a7037620bc3c080a50366219c418878d02ca02dc31286b70ea61e5c1cd8d4d196a34d46a283db28561614aac8c968f2f188c35a859f0c26168c352879718a6121c20b818d09f11e5e0c78cef2856064464547538c46167c30985a325b2113c912841309a2121c2b481670f2e063c6a88ce719e6322c28e811328521d4a3cbcce50b1635323a9c14719c11af65dd928c8b870a6c295cd77091e35b2264c15327f9121602481010d790dde67a8cef19da186c30983768537124c24b8d66801b003464d848519a20a6c0bf8ce8853713246b1829b035e31da264c48519a20a6c63b84c90b16551c67481a71971121614d8c77099212142c581a119d1121614d8c770376358a14dc29b1972011c0068c9b1a2e121214dcd5d008e003464d84c91ac200e407c829b245a358c040808d18b64ce406a80a50f0e20dcaa78d59089a10ba242ccd1090a067c67444c98b2a12166b0800d1936188c35a86250d6e184c0c5817f031a15742448cd11a724b1c1cd93390e562e940b58af286ef1a0c17ec7070cf62de215bc6ab0d6a0124026852a8567011c9e3429b81f254ca006c00d0536349c0868237046634648fe8cfe801b357414d8d27028e003465c80ed056e316c17e81110f1e0acc3d980db0992346468592d104410bf614d8d270b3e169417582f505e633fc69c828704190ade0068cb901da01046ae829b1a4e051c08680310b3e169406a82b302220bac17a8cff23fa083468c8d651a0a098c33f82b68567010414d8d27028e00c43c78d0524bd00366ae829b1a4e051c018804905fa0ddc3c78485001a31dc01f87730f020acc67f82f52a6a044466880eb0b861af62d285a3006e1af2159cd5d090a00c417e829b1a4e051c0068c77007e1dcc3c083770f1e01242d285a300760acc175811101d603bc0168cd1011e170e62d87cf2b0d0ace14d810d23fa346401f8d27028e00c42cf85a5062a08346858d6504c60aca006cd5d090a0ddc3c782fd00920a6c69381470062167c2d285c31a32003467f803b23823344077811105d60bcc18a820d1a72342c6b28263050e52c462d8781056100361bb878f0b8634646ae848505fa012414d8d27028e00c417a953502223344001800d23821dcc01b87af18b609ac0f745c38536349c08691fd19fe54d49978cd0890b031c06780d5288d0dde6ae87b306ee036c2648d19262e342a1bbcd5d05fa0a6c69381470062497c0218d0b06ee01f444643778062357417e829b1a4e051c92f804526ce356217ec435088a10e4a248d5e856b1c241b142b1810a034c051429b85621ebc01882b51a16010c26483771a3208ac2e18ce9028a1d4c14d8c77289a1e5c2e182b51a160ddc68c822b008634140188c5b090a0bf23cbc3771a320ad4685803100860ac43d784c90456170c67481450ea60a6c99e8c768ea735743408d0526751cf623780a88b870ddc68c82b10f5e0ad468584c91aba1e0430d86130b86316c92c818f1a72358434486810e562dea2e1c0a1090a1f3c05444858b3e1694131826b287e33fa1bbc2b10f5e0ad468584c90f020ddc63b873d18b6020c2428ce90146098c9a185c319fd12161bb8c77035a354c24281a119725644668473d848e039439e828105791cf62d2859f283e33fc15a8d0b05621ebc3c58d3905ee08a4131873d011e33440778111028a4534674473d8c46184c240964486ef0ac43d782b51a1613243c580470e7a33fc1bb8ce9028a1e5c01b808d245a03ac3a98d3905ee04423a9c6230c260a043a94797856a342c15887af09921cf41bb8ce90f02316c3cb826327b61f3e99c8d608f2f0384b1f473d808e091c15887810b3e169401d94eb0412507c175826318b65184a8d813d19a2470465c437785621ebc15a8d0b19fe0ddc62d85c38b8634e413782288b87316c15887af056a342c2648781030633446b093392ad90dde0c793ff06ee34e2264cd5d0b3e169406d80cf01aa036468c8c7718b633a40c7941f27fe34e467f837784c608a2158c2b1056b090444642b18562342c15a8cb9027a52a4018804306ee1dcc06380b929cd0ac61588c5b006e342c15a8cb9027a52a4018804306ee1dcc08686b50d6e121468c80d7019a33a463b8047011a060496243778b42168c21a8d65087a4d92158cd0b056a32e409e94a9008600c415880c70b850ac668582b5197204f4a54804300620ddc68c80d30f9e2e546b181b70356334467481831a7209b41584377856a121465c42b5856a132468c42b5856a031c06980cd288d0ad6685822b056a354c1bb8d0b008600c43cb86250292357ca9583d526920daa2e1cd050ee50ad61de82b50b860f4492145c38d56186c3a642b59a161f3c2648d190456357406d868105691496ab884268993091c0aa837106ef342c355861b09920ccc6a9873d06ee05140a48ce90b16357a1bbc3331aa60c5c3dc80310b3e1694a4f94a91aca4da4a58949503ae33fc01d94eb048a082418293791a720ddc63b80cd019253221bbc0490b42168c8e08cd106ee) (ReplayFast.packedGroup 6 0x27c11d82391a25121600685a1088e10f44ac409f8ffe00342ee8569244a1344aa2809e885f184c3ff800d0bba4b643e78623090e1ea43bc842f06bf0d7c022843909091de611085a10b4a089c10f8d10890b027c2b48145001a177491284d10ef2263466c8485198110be3d4842f087201142ee81630c2608843ff800d25b21f3c3118487013e15a40a28467244a1344227803d016247bc4468779131a21d46648485195d10be3d485dd02c6184c11087ff001a4b643e78623090e027c2b4814508ce4894268844f007a16841af80b123de341c43a853d2422346a1afc00d0bba113c04f8d6f0a3210bc1af48758062111c33f84ad10621e34aa147a98bba058c3098221001a4b643e78623090e4894227803d0b4234746bc8239016247bc686804310ea10f43d48d6690eb027c00685dd25b21ffc30987cf0c46121c2b48145244a13443bc898d19aa121465e47ff8442027c06c80d71a3915a600685dd244a16842b487a98a7a48422b4c00d0bba4b643e78467013e088464880d7193a327c21c8569095a20dc3d486130c46121c0e8813f190e12144df4569844200342ee92d90d023242110c00d0bba4b643e786230c260884243435f9b0206ac6604221844206242d2859f283e00342ee92d90f9e119c91284d1013e00f435a86b711e203642548d73193e340466a8047011a4c5c43a8093245a343469487910f26042c17a87ff02ae15a42a48d771af214741af8317026d23c61108189001a177496c809f11e226fe644944d03423182478c0e52a1208840c480e50b4a167ca0f800d0bba113c04f803d11e24a3c4df8a65034232a42d2859f283e00342ee92d901ca00f4227928f044206246658cd50d6e1a9418885a102ae10bc03f823f198e334c66c848f2a41299604f8145001a177491284d1089e31b46328c7b18d2318c119842f18f2011421c8778937f027c09389be91e3027c02488f1137f4f449ea48f1813e318c0d08ca8844303942d2859f283e00342ee844f25b2027c01e86b70d4a0c4c11089bf10ea4a3c2548049009a29945338cbb18c632b465a848f05ee23c2533c09f028a00342ee922509a20ddca334a65813e290e63d81a71979272e21e925e937f027c07289bf2a1212a24dfc00d0bba48942688221013e05142d2859f283e4b6467c89bd822e0dde3c5955c844300342ee92d90b4a167ca0f837701ca113c04f803d193e0364110804902ae10bc947807f193a324c11380450872052c9554221813e00342ee92d9193e03642d2859f283e323464389bd25a233e464982210466323c18f8324937b027c00685dd25b221d40d38c60911b167c2d28d11283e33da433d58d0ee51de6077947c894f111425392930a691af628487788bbb027c0e785948a5722346b544a981b254921bbc03100663232120cd7d2a4e35ba05bc08d012a066a04fc09f001a02dc6338ced008e00f430d86230c2616942d18cf506ee1a0c33d92d9089e489464587cf090e134406e808d005a03ac1208cdf10ea33843848b788483119c6768cf5088e188c2cf85a101b608e425688310f1a204c08a811328ce04ec0a38cab00fe33842178241048a337466d8c350bea07b49b789ca85fb19eca7740b7801a02dc22791f925b21f3c912861b0c46184c34184870b1614f4993944d05371aac30d874b24861af464140b7801a188c35a859f0c26168c35280b72b3e104c27c818b090d02de14d80b719090a6e0ea944d01820204309861b0d0610d403e806903aa4e1401e86230b3e16842d285a3090e472c20b818d02464b74691820b2a060b1c6958c5727ce4a8c62040b78c26186c3418c7d05fa31ea04fc00d0c36188c35b859f0c2616842d285a30d4a02dc254920b0bba0a6cacf8417244a01f43a9848724ae027c9b7818f04120c4ca818d2b19f22a2214dc00d016e027c35a86a509f21684905829b0b1614aa3a9cd79091e35ba2eec5a1241633ac2478cec895300342d087530952482c67544a9801a02dc04f8a430c4a1adc2cf85a114ca35bc64e88670f9e119c0c080b3031e49646698d3d073617742548be915ce0e944df45dd97ca26f41d28af8895300c422380cf007e175c2ee84a9029235a40dd858b1ad929962d0920a948716844acd20b1acd1d4e05b800d0ea633b44ac809f8316027a4acc41b193e1adc2d085a50d4a290ca74936b12b234a48fe8d0106220bd453349598b42256464f803d1132113c6b88a65178e136c6b94a658d6a1a9427c4a438c36184c3438d1d1af219f459b498d827a571a3cbc43b2b751d4e3a98cf10ea61e5c006488d9af6142465f4797816e1e5c04f4867816e027a3cbc6230c4a1adc2cf85a50d4a060492c818f03160e6c6a48ca30f9e4dbca20859f0b4a08344468d028ea7188c05b8439019e00fc00686250d6e167c30985a50ea61e5c04f818124b2063c0c5839b199e32243e7845f26de219cacf9443041a3314446c2f7148629ac1d2898c90cf00f42cf85a50b4601a403e844f005a082466c8cd701d633140a484db046a51f23e7c6b50b3e168c35284170826113c27c409f8c46167c30985a3090e105c20980692396046c04f479799861e5c0678c53010611bcb4980a48f2f033c01f803d0b3e184c2d186a5030a12140c48c8b19561cc409e80ed0f2e25742ca844f244a104c2688543016251f4113807e8f2f))) (q (q (ReplayFast.packedGroup 6 0x21ec24c4275868e4f841a54255a2de3afc247917083b710fc2239180821700c40178d9c80e3114c32f849880df00cca06406d812e0b74189406b89d21a44271403da9d20d3201dc01100924ad201cc6c90ac6484cb0b4017806a11ac21f93528027184431082948023004c00888db11fe005c0ed82c90d5e0b5c01e83bf11f1005e49a80171232250c037806d06e21bec00887ff073e004c47f88db04a231ec01c86c70c6e00ec39688b110b6474c9f49255123e15ac12a403b9232250c01d8c7a807b00443ff839f002623fc46d8251126a24644a18c7b00721b1c31b97570eb624b401dd3e925be247c2b2890e8073004404b803b007a16ec491403787aa49fa009c011012e4b3a008c011121e00dc634801318b500de035806f00260b1401b803b0caa2e241484017925a192c3ad893c8023244c46d890911a200e4035801300de2424160807104ea00440608017007a092c9b8842d02160be405e84728b9f125c87d4473806e00ec6c98e7b04d63a4217cc64108a623ac009864b093e11a44bd89710e221b2c1d3923b0e5900e6484803904ea23ac009864b093e25ec46a86cb074e16142c18963239225aa01cc56b017a01ac009806f12120b04336845300220304475864b007200dc01d803d1d8e364c73d8e310b9e3a4424d847304d60bdc17c8825279e235a484c66d08a601ac00880c111d6192c01c8037007600f448480bd1d8e364c73d8e310b9e11cc17b82f505f23a84493856b093620943b5872d1279249e13a8c4d0df6249c3a54c4d80da01bc1b449278c223192484c0bd189a004c325849f12f618f447586cb0e2219b4008806b018200f44938909059a0e8c12893e52eae1fcc2348c7525f1313624f80130c9625ec3368275077a02f493f8c4d12e215ac2c2858312c625ac2108565162d3136035807104ea00440608037002e00f43e8842d021611ac6cb848d1b21249e035801300de0b141d896508b9f00dc01e8ec708e2364a13ac919128500560d681bf1ef1004e4758919128601bc036837318f624d462689230c6e31e400988ff04ea5b64324971f11a1004e626892318f219c40368013002a01bc63b89272582173c10e83d323460b7cac9834a98ef236c00a806f0b7e087c63e8c7698f3236c00a806f0dee1bec10f892718ef23e41ab8c7884eb236c338871b18ee1bdc37d892711f20efc13a4c778ce21c6c00b80712db209d44938c770b9d09d646d93e504a2313449180390076199c2ec94f3268e234431b85970e221fcc95e88732c021144254862b04ea464a626c03b007a313263ec6fb07a64afa63dc64b127931e6109909c98ef52d42154c5b91b6248c47588d1126a24b42f28c5a98cb01ac01b803b00de18843388c64854309441504c638d9e4f5a254c4a9222e0bdc79a4c5b80d600ec0378263055607b416090a68217042c7638ecd091a3b124bcc49f12f1192e46d864b12465c4c475825d25da24644a188d103da5bb449a803b125a0aac2f290a6937f18ec4df491998b624f463b892d18c6192c63b892304ba234431d88db0496165c49686450e2601b4035806f00e2569c48c891307f25bec43791b927c623aa63bc759126931c61798f1698db11bc87a4c6b812e4732254c2f1095131a601d803d2d013196162829098c74b7c4874c618d9215cc5804c5b8eaa24d262bc5630d9218f490987cc98a30fe42b38c4fa7624adc8dc498d80822632626c6430b7130d633494ae97cb1c2c384919c978f15bc346479580821e525d2c59725492e560dd81b31f0d2be673a81b71c6d1ffe3ff978095ef1ae427e4af38d421ab427e4a899ff650447bf4a71a0a2424c2d5908494cf4ed42a64a659c3611c48c14a45896a0f0437487170d7e53dc3959606937f165c3b887c125e526ce366932492b34f241d0972890eb0b3436885670c7a21d21a9c6ff012e0b5c1a948f38ace4cca478c3f9237121d61d192730705192e369864a8fff025c16b965e8f9f012c02486b90d5a0d423dad587091e5a4a3d4d4930ef3514ca9a45dd941615a61e489ec8a6f483427684f30d7512a617a8f40890b1bcca3442b3acce4f22110c63927d9042e0859185091e45fa085c497092645ea04fc059001a0fc435a86b70b3e1694352809f056632ac0c58181031e32fc64384fd021632d426f822118c603346578cc1283e32b48f285ab2a2d10be386853686bf29743aa8a5a8567027c02c80c70566062c67680cf2a12319a159c09f00b200341f886b50d4a0acc0c08189191633c427e84df06be337c066944d18cd0d7e02c8ce51916027c00683f10d6e167c2d286a5283e336c189835e8567027c02c86b50d6e042c110842f0d6a1adc085809f090a1adc312818f07361ad4311855d001a0fc435284fd0442167c2d28c610952507c15944a9801a088464084df031e31c492c80370d6e16942d186a523ca31a417b88f3148a29c453b802d074a159405580ad1365121606781b319a910be6a88cc286bf0bdc9648a72856754646354221806e16942d182b2813f027c06980c901aa31ec90f8d1c813f313c0638c5d019e31349968c51018e06cc0618c4c80b35444a4184a880af075c02c80570f7a1ed443582172a520d5c2f940078f021e2c00380a4801b088400685dd25b21f3c3118613090e1ffc217809f1af2347c1af82371a5d027e2178221090a) (ReplayFast.packedGroup 6 0x1cca6b1cfdb1d8e07048c24d619c623be40d98eee8c0f084c2bd84210c0d357e0958f949abb032c75748a7896a4d0420746fd812e168437e94a288b7116c915454d896a15c42a647dd8aee1d5462b87dd114e1db446389cf16e62eec5938d598cde495a453c5770ac61d5494e8b388fbb0f443c3c755140d196e31486210b06196a303c0bd0cda49b430387dd0c1a229a212c43707c2123c053842510321e1a27dc42b26ba130427d4d53a92253325cac1a1172935467298ff5034e3d9a133d5ad04cd353609392e9033e069c72f4d49a10a11c46eb4a3f859a0b3c51f4d45a42a185cab54d3d888a14ea69cc0e100fd34d669a8da701a63c8269ac0d501b63682695cd2b1a6a34e417a8f5b08de3d8269cd13d08de44da69ad0c108de4312695cdab1bf60bd46f04d298092012c1a34d27896a12cc4e14a858d9a1b445424d1f817a20aa488c23b029624441b14d1b84de16ac4d34d199a321a0433e90449a33403433d90109a2f108458b4d13806a00cc0178ddc9a233dd40d38e6080d70fe443b884100d5292655082cb14913436859910d05ea3cda452c2130cce0f2c12882cf26162292685c0c50186008c03a821c9a0f0f4c1a74d03846e4aaa67fc251078e0e1267cc6bb09ea0fc40064cf187f24c8c9e94cdf8e661cd4354940e8fcf08e40a087090fcd300e1668ba495075c9427c4a7594ea2a0c3688c029407280c5a085651635280e2b18567163d03feab5855d01fe04924fcc247048a0a32302c0e704fa52f223cc68101b612b2159c0d52ad909963028a1f13fe169c13289f70bca18bc38a89f908ae197cb6d89d52386165c92383b913da260c12682b284cb28042f2862f0e2a165c22a82650ac215944fd8a0922521cdc92483b313aa260c4f693c9049a21bc3b8865f13f10996132875b141109965008cf913f6179431786750d8249f43298983057e280c2b5826508f2127c4fc44798daa1154a5583f109ea12bc2a58861257a44a49e489d484cb15ac22a862f0e2a165c29e89fd096a152c4fc88610cbe127cb20910304ca11e2501ca0119f227ec22a8cdf0a7a27f43ac8a0b26e227e4501856d093e0a4266fccf913f633c466f860499f3179425987a92cde33ce2b5852f0b1933c69248591031a4d12302c7591415180630286012e4133be59282ab13ed33a62bb854c99cf0b5c1864ce5878e504a670c24306192a1e54388c0939f198c4e74cdfa4fa336e308874a99b35b7c2ba8b3499af08f4b464cd585562562048c0910169334e11f92c099a31c54a7a4ccfa59609ca665c24506d13326231956a96bb10845ae4cc785761a2a65fc57d025648fc65f4cc58c3e4c9a5b3c42116cd330e210857b1da132fe2be91da99770bfc9708272997300bc01a964691f32b6c1d18a4a845308a417b87b30f1e23e265ac223044a01f4015842c89331bc421086650ada115c25a9223093132be8c6846b1c3105ce0a181491de100460088172964700445914b9380222e4a622c011188932b6008943299570044bba420580220812090c0110241101e0088406917f004445f4ca980225a42651c0112d15327e0089626993b0044afe4c9b8022576264bc0112b79324e00895b0992300449474c8f80224d82646c0112995322e00894989913004491944c78022131a202c0110809321e00891ac990700449174c8180224a7a44cc011113131f6008928498f700448d4445b8022116a161c011058531e600891ee805b0044016407f802201fa35ec1430d79225e335889698db31e4636910308d643da636c47118d931e66f58de708d2379263bc46b1b8525764b6896712ba28744ba430982820c2263ac67107b911ee23d83cd078e2a72634c09d08c9319635a954b0019316e35a86ad0d661a9cb9e48eb80220eb496e937905b21c7c04b812311d6187463584f90d76091419a9576989b19cc10f44a78286142424784a68bf31c442fc4c178cca46fa48dc71512350ad611d82b4800f03440034797808a1e5a58bc56d162d2c3e1d18b0e980f1c4460b4917878a245a28dc6b90a35094e1e2825297d7052c0e843798d920de2578c5ff15e1225e376889696031b2458045c7808a171a038c49f00e115a61e8856892b309344ac43298cd20ca25c4c6c327752cb63668bea943b199450e438f8c720e3a4bdc571273d244e1d0891292e3025c8f348f9827a23e24b5c6f91659258e04b96c69287025c948493d812e526a49ac09729490c3604b830c8627025c189430f812e0c3a36fc0970dbd1a8e35186a50d4e1a84279815a925b0f14b3549278de649da491c09723c9247e38892f892330f44bae49138d9e53fa33bc7150ced189e3118626861300d4184490f980e0032484c097297123fe319967c91f303b4088401788d600143c180a50002002c00b48eb802257c41d68097024605d48e681f90585236e25a85130ede20a442448d786a20d2408296088c17183430587150966246c94148d5a08e3b640d98fec91a30684725487b835a06fc7c148679bb2424423590868943114c25080bb09351ffe6de846f1fb51ea63e694ad246d075e0eb87a88623025c18847758a3a4e62325c2d70c951a4613682b08c971bfc9dc45c7887a01ba274c02f10cd138e0a382f506b911ce1f0843707fd0efe01780d50ee90be621f803501b2052c3b942918dce197c21085df0b8e)) (q (ReplayFast.packedGroup 6 0x37433a85ad00120c14777c189260d037602380dd00fd0c160918197011e0c12772d431285e3a42770c40902f634be830867b20c51026793867b1e410c16091809706164e3435c82db09fa082498f8409060a321a098cd2f02623892253cf251e42368423784a69c63090c12383109c57048c78c938c9a6b1124ac045c7822e171c3c74015802a069c7cf44a79e463c8469a8ee51c56129c78f4e279ef2068471e49a983a6075403f47fdaf060aba3fdcb5716762dd450e8b628ff319d48c586918eb224e2157c675055d0eae4d289a3135228744cf43638c2216d2195cf051dde069c718430580c6324a157d18b17761d645bf426b828e52141b142699c4e3bd40d38ee0819b033473740ad85ba1ae4056840480130aa409184d100121fe468c82690cfa0bac652869f01a603bc08a878f0f0a546c348826b1dfe0c14340915e84d319f4195818f0ff20aa468c800902460bac268869f01de04543c787910ffa1fec34080312332457c7f5872b027a0eac15782688ff71a0417584d102461a7c3fc82a91a3203bc08a87910ffa0cac0c7919922be1cac3fd83aa9ec35b6c39b91dd016a008c1044f5b809a112c03f42698082057c156826924be430c21a82452a76011c0d98ed68ff70124195818f22be00240af82692186091410a84c3097a04ca3fcc32b0246060c0c0867d05d61344652869f0d02034c8af91990e5609b41d587f90ff61e343c2945f02290cae09184d10cfa47ac175832b0d3d3d3e72e8f41834e3dc239ecdc70e7a3fc278cc24506253bfe34090c29de71424a964e0d80963832723c03f1c8d3bae01080b49d9b40147c481b31ced04b6076812c9c5b4d7421583eb09f91af602086bc9c3f06bc0d38ff29c1b324c01681df062534be0d381ad1dd5329e0d381ad1fad272eaf980ab058526f649485df127100ee01d836506b91f9602289ca8fc71ae49c6435d820204d2192d6db0e6e4774ae740098cfa0022098c1a91c590026004813120de035c26881231e6a0ac60a282eb137904c61928141046e04c41da83b70012048c17584d106ba3c24a3387910fd20ac21aec2eb064a050411b8131076a0edc95987a50fca0ac61b1867505610c96004823705d6134419281471cea045c18b878b0f464acc7c48343a7360d0a192d39b046e048c1758ef31e12035c19283170687316c9cc93928263002409182eb09a204c48378f350657035c0bdc145137904c6004812305d613440bd8131028208dc1958e7528ce0c7c3c5905d0f464aca195c2371e323c2418f926e8263002409891c485631d6c97f413185d60024098814709a2045c3c587a3271a0b5c35c93932a564acc7c44131a71a0b5c49e81231de64e6c09c400982460bac268800902623cd40bd818f030637f480f913f01a603bc08a878f0f0a55b4237913882f7048c9c682d7068504c609182eb09a204c40bd831705ae4e340c78183028208dc73a835d1b5a3bfc7b187e301a602143c080a508de3d720bdc2eb02621344091861d0012329c1db818f03060f5433a817b28ce1e443f4878f0f0a050411b8e7506363834158826b21720cac8f14ca79a5e0022652c6811c3d0cae73a836324fe3b3210ac123012e2a0c652417b842a3d3a098c23700120bac2688131062e39d40bd42b19c1a0ac481a417b812e048c6328ca71de6192c1a28d52826308dc00482110c3a05ec69783b7073e134404b81230262051c17581170f221fa41de86751cea0d8c3748c290eb60cac12680f49a5f048c1a14ca5aaf24e4a098cca5194e3bcc0a9813082f708dc0048d2f09a2051c17581170f221fa430e81230cea39d41b1817b076e3b3493f91e306220b6c1124ecd81e230a20bdc1230616478c93f817a9a5f048c7668ef286874c3c185400985520d0c6978009024e0b5c1a6938d0d5a060c9c9901f036e162c6f04009868634bc86c84d102463cd41548e0f0012449430e83d48013002488b81b50306407a697c3431a5e03b41548e0f05d6522418f90e49a5f048c34f4215836a3bfa004d4670f121edc1908299042a06d4004901f030237f413680d31a490d0e09183430d3f1a047ae43439a5e187434f90d906860a641e089ec9d9b054c9cd81369a634aec505469f9a5e0c5c1548e0f05d613440a381170f221fa41b18d310d3e1a047f5469f8c3a054c34f81369a630c5c0bdc75902f534be1548e0f0c3a0bac2688ecd1cea0d0e04b8d2f1a6244947dd8153068604c61ec813702621be4a484343812e192c1a18d529d9b0aa470782eb09a20ef473a90d905323b344ee86fb05ae0d22766c6751d9a3d04894875923153d061e48b809d9b187473dcaef0eb22baa73ac147290e045a734cf09131a3e226f5cdeb0f05386613f96449c1f383c70c82390456436270cce0f219208bc8774e0f845a08ec11b90cc9b770bcc17b90aa85f300fc6dd8fcb1fae3f3c041823b2ade1e0417c4dfb82964a5a6f5c23b2d5d378687691370cfe450265fc6ed197d3766173851a9b571154b0c4d979cd23fe40d98f7c9b233db47fd81a71cb136161e589ec9af735ec0dc81a3036a38da6bdca890342067c7214b9595f22e540cf81a51c992be66bd8b9515f135ee7288f650382400a6bbcdbf091e36126b6c46f08d63b2a657cd6d195e45f26b6c46f08d2383a692cd25014535ae0a3947c9ad3162c3a54d65831a) (q (ReplayFast.packedGroup 6 0xfc71d4d9da15e08d489f4d91846608ec82a4d8ba88a090cb8095749ad3012c11f807e9397272c7c582f71f5934e68f9844708724d74847410b82163cd411a8f0c821708cc11d8f1681c334e4783810b1c523b8c6ce8f0301c23c2269cc0cf01b238a2028c051088e34e417a806f9f76069c754405198da014469e806f1f7608d47c5406fa8ce1e3c0d38ea900de39e269ec233047634e67c881a71cfd31b6018898d18da0bd47db8e3f1b6e562401f92ac9a6b09f415f4c6d931a00c46d88e391f1e11bc01f80070ee504566c38c6d28ce1e3c3c28d35022a41ac6e995891ccd34d684c8e772b12376a636cd871b5e38da4e5c2f305ea3e323fece9d035238fa2f4c03f1c95100614082be84d312d4bb9401788d655bc00b87830bd2201c20040b7816e09a23fcc235045e427a3c8c0312a191cde0a38145027a3dea17cc1a7035a0be47d746b3887e0ffa27dc5ef0bd2178c61b44a781ba1e4478080831a4a3c7a1dbc0471a710c96aa880b4856b441c22190f48407369c33d8dac81bb375c33d8dda816f02dc0d0819f1c4902de77181b31c5102b68fa95b8803b35ec6c881ad035238d2004c203003a496c1da82630012048c17584d101ba4e4c27b82b50d72130425e819b1c560c4c9c684c903f2057c0ea8f5b016e13ec05684a72cf203243fc84130f1e01a43c29465058502de02380b705850376101801d0012048c26885410b1613ec20483251352012402383b7042a060468c87e50366037227dc20303aa00741da81230cea0d0c1624203803a496c1da8123033a080c15a4325876a1cdc09181ff1c560d0cadb86af0e960aba15ac0ab01660ed4091939309ee13042618e0d082601a44e54203824600741da819d289a00741da8123033a02bc059925b00120bac26882b5040609fc7728ee0856b048c00e83b50e6e019c0ff8e2b068623acadb86af05ae4fbc1574203812e0c4c18586b902c600ee27e8a832b6a01fa00ec03b282e007206ed3011f55007633a803b04063d3400e80090246025c17584d101ba066c359939309ee1ae425e938d0992057c05680c909f61fe43c787930f0a21643fe81d51eb60ad419291072202016c69a44fb89ee1344253844b09f51ff67498e911d3238f42228149131a17bc69e40ad9b4237b46f38de9015a1fe422381490bde5402359c123003a03740cd86750076080c7a6800909a24e6c2c584c9081208541dbc7e5076e3e8c0e091048193032406a8e90876f0ad43c1878d28ce19ec7d54115888e08ec4c640dd8cea00ec1018f4d003a025c0918c6500120bac26881832736074c0ea8115272613dc9a286b31eb6354c25387f90f1e1e1410a83b71ca63a4474a846f01b90ede1db82b3201904562688541172601fc68c8409042a012402580ef022a1f943c783b7064a441c11790ca8ff3519c08b81491f490ede3c787852b123e9c0d9900e856706cc7d142038076025c0918c65040638ac35786b905b24e4c2c5912905660aba1a1c243048e0c2a101c22700fa007401d80970246319400482eb09a2060c1019393268a1acc35c84bd1c62354c0568d19081203bc08a878f0fca13ec19240ad815a3682101c03b03060ebc1db8227003a025c0918c6500120bac268939b0b16080c68c840901de04543c78785042a037463684eb055e4dc449a92110fca0d0c19247e59d2219ec74c43258f0a00c406482b51f4604f43f242b58cf6562488442b3926a5e0a10acded0cf6379a101ce310d5e0b5c3fe40ddab0e0acc74840ad9b1637b46f38db5019e37aa00ec03b01c6063c09180ad003a5b6c7b080b50626006435c8214803b02b401d80e3031e048c0e9801d272613dc35c80dc803b00ec0e980e3031e162c2a0807f003a1abc16c82d72f061fe206ec01d081a102cae09442803b01fcaa8801d016a4c7ca2140ad8076038c0c78123012e01f40338e2b0d5e1ae4056939309fa573c19282030b6e18446b482ae8077048c06e80751c4e0654996803a85630ac406880d91bcd0ac66e880d520c100ee0918e27032a037403c807500fa165400482eb09a20ac4aa38ef5273600ec15a4ef5820201e40918e3105ae3c82158c1231c4e037400482b112221022158cd87044e134448882b11de9361e77f8d871e453bbe7778e6e9b0f03540678d869e47375c0648e6e9dff034406c80cb1b2507d60fa83109c4f0374713808d00ea0302713c0dd1dfe165471383b700f2025c0918c652736164c15793990a4624d2713c91101ba3bfc0c48009024613441138d191dca102477a819f1c4d3c869cd81349e3f3e0c33d8f889e33401433d8ffe9e0339bc33d8e769dff01d403381231c5602b464347e5a20e1f9487d4ef5a0c2418c7bc8deb888e26326d7c03f006236bc7c48f851ef656240a38dea9ddf21ec83d40e1ab12111c020814104764ab206ec12301ba06741d783b7032a165400484d10a82150c777804700fe031c0708409056234ba777c5430a822444074955100fe554c2c992d50ff1244633a82be8f233c1433d8f08860b052c09f8ee6856b0c1415a906323fe417c384826a856b051408b87910f1654f43f487a31e622fac15a80cb1d310c167938da11e023c6c06887091221037633a85ad0b2a00242a0854301ba3bbc2ca83052252150c1b88097024631942c982af2dba24d42c184c32e090c162ca85410a86) (ReplayFast.packedGroup 6 0x3a44aac871b09a213c427984ed1aa21a7c0cf944d0e8e085408a92050d765c4c1d982e91bd60cec70782b5051217846d684e900161ffa71ec71b06d61bec6eb874c994b3a442c58ca51c7a3d9c0614e3d9d22162c65281231c7a54140614e3d9d22046c09184ed09e613c42c58ca5289a085401781151a3234bc17e95590e360ad434f87470d760e2c17483bb0676098ca7282892a3617847b08782994b346469795591c79085610a867d19493d3e33e8fea9bcb1d3435696a68d3f37946974409881219f434f4de59bca19f47624e7594962c8456d9347133939b65018b49165215845b14e459e9e39d271bce6d1c6e06840cf8e449d23162c33a8e91080206527acc46b0f693a462c58195289a3a446978d1903423992748c58b0d024c1a6a8cd511d213d3e3408f589d23353471e8f4e9aa31a046a84e659d2219f476b4e3d9cca38f27acc67b221139d6881867d233139be85f8e751eb139960d0819f0d0239226a8cd511c7b39940d0819f1c79399673281b31ef135367c18e6f03663ffa468cf5b1a9a23449744d1d836a3aea17ed4ef05fa19f468e4d2fa3d634ba797c1a9035a390276fcf85037e39ca762cf2f206a067c7eb4db988de36e26d8cec51b61393e5208a4f1476095c52d4e1f9c3e3b7c7274f8fa44a30227c6d169205606ec75a45cf8b9e3a42604c6130c461202218d5b908624d746044f8b99260c3a0a8c0f902a13c6ea26801c9d8b3c6c17b82f32145173613b82850b9939fe21c8e7f2b0a069c7624e478082391a7bbc44f2c453b7e0d58ede9ebb01f47ae4f6f80d201942a24f6780ee01cc2a24f619c1e36b43bb4db5806a00bc6da4f5d80f215127adcd4d1ee53d26a3694030a893ceeafd8e7886bb055c1ae4c4d9dfe46620efc1df18993cd614192da815b4d64056436f82c60dba792c1571e493cc607592989e5f068c0d48f769a03441474881c11f451896309862505291ece6bc809f18ba340471d87b29e4f09dc142862a9e4b1c6c09993990df65242675c0d901963b5a66ec6172745319e308970c8e1f0b0c38747378bca177c5d44431a6b23c92182c3050e6d0a26226843084f309e41444c53889e104a212c00d19ba319c6768ceb084a314a792c71b2cc656e48fa85cc9e473c8c4d64a0184ca2802791c99101e2264a784cc6907ca3c22790cb39093e2c9a387c6d90e1e00b278fd5532aa205f278ec3a7133936161e08d849e37429487482f51e390ace80682b31d210a2e1d3899084f70a2c13d4f17955e2aac554849915493aa67548fbb0366407a789c4ed02360cea786c6172d313c2e7e0915d03823aba784c4c109f912a62548f17131a3e42782d1ed22bd37866f08ea10376405a746d0ed201206ec7464f038daa13f277fc443087a45ea77cd5750db2082a772cf47167530f661e8ee51e760bd485a4ef5a272430c17a8f5c9ceb0bd489a4c71832a0a040cb4c3d9dca0bcc1788f1298730bd473a4a8b951a12a463890b094ff30f47a48c3883e7405c77c900703e6411253eca6b151629fc24c8a7c9dcb42b479782f7221d3b8e0228043007e3a12728c0231ca13b8672d8fea856300c401a802f1b49045615881148bc317840ed918f086e461a749c0c7265a361a6edc13f02963eea002d0892132376c7c4906f210605040024e47808a391a73fc439087e3f6239bc7371dc605047814de59bca068c0cf8f9e9bcb402c0d48f6698db31b43c84a8d951a544c5b54dd789e613b4aab4d1b827e052c6db8f8b1f623eec68d8fac856b375c71d4001856a00049554dd7827e052c7ce867f1f7536d66da8de49b5f4df496883d49a471c6c15f83b10332348c73b42b181ae0ac208ac2b101b6034c6eb40e19b0e038408a909320d208ec6d740e181c23c126cfc031006600bc6cf4e79804a593273bc3910d7539a6677899c8677598c8f482e983c60cec1744e5b8f461e2c3d2803128ce51bc7f045ed9cee17b47c44c379fd606a48b945ed837e42020edc43903b517862f385ed0bc230da6cecd9d046608ec8634e53994e3b5a632c6a518c90c86190911d1f9e0c7c86e432186423ecc18c8f9886430c6c19090d495130c6c19090d6803b00745444af78d522bda728c02702f9321e6438075041d302630c8c089b23364427d906e9c7704fc0a58fb284eb1bec13a4a8d8bca2a3200bc01721d537d60e887a30f16519c6fa81169c735374ba083149397519c4e54da18082368271bce5b034e3dba714c1af1c69374e01a80d91ba536b60208dac9c4f125c8974e259fc2067c81e4d7b81ae3b926aec0d91ab92a265448d7b1ca206fc7b240cd819a3b926fac2f31f9255126f6c19f035206ac8194deb865a0daa6d8cf1b1e3a36c478549cb9396045a182c1450609379e0839704819b036c06642299f063c1483b90510452416a002c0051bd6002a6dace170cfe384200bc67f2259002e01a87770f0611c4aa6800b26a5000615a8041000236d47d18fab002e3e8215acde7056937ae3c194809bd339a421c908e9bcf10fc22390f89ba710fc955426b84660bd41354dd19f66443c89c9127215a37d489a8041027e09bc221823501a24d8a6b9d5cd09e234d40ce47b3801a35cc23887b29b630bc49518a5c8f6700cc2d5844329e107ce11982f52a7e1e3c3d981f3284216ac8714dafa3e626347c14dad808a010c7cb4da18086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2400a818918ca15042a184d104c61d1c2c5808f2a8e0a24723805101ca386413b82851ad218ac63483e5003e1784788807f1922089c18280a9151a33ac95540a99e0208a40678a8d1bd101466978409019a391c63284d10e3600240288deb06d653eca3595eb044e1784798970480a334bc0a280cd151a05ec0378df505e608dc8794015811e1b64784945080170014aa3858b001619d42f68e531e920052005d27f0b16160c0028007011e551c29785430016591405a800900ea0dcc13a822301c1002e2a1927f0b16160c00280072a8e14bc005818909a219d42f68e53026200540a295cd0012499c4e5878b0f462a340378c3701b22faa005cc6524fe023c38d92c30db256cc92d8f09050e09fc100827b03be34bc722874306e609d400583210cf6329a005cc650db2041cad981fb0e1d001e002933d000a001c2c5800b033a120c2c180510e8e0e3473c841529b613bc004862726de0eea028c007090651d43a686fb00a2058c9bb800906d501460029547000e002c2c5848326ba51d42c183f1001a19d418285ed0262394c00a80511ede3d747b38415005200ac73c845b058d014626885ed1ca60054adc8d870cea35cc2f1805102f5002e0038467000a551c2978675263e19349618f5d1ece160c2c584311b0e117c0ce94750906121c455844f1c8e151409d816300161d1c1c686271ca205f404b85b301d6087c25382c704c6042c2db832b0fca02a43c1878d02223bd43fc873c8fcb37040d38d928e7b02a48ec8781087a1e8c5f5912e8b6f19ec0378beb0f461e04054873d034e3662085c10b1a72424c21e908a894f3c341dd410b81ba413c8ec400b8cea1d3413a86a10b6e478c00580e186421a0400a400bac264682003c0050fca160c73c8e5100164b0c0038047265a02547b382c30daa5a9a003c0052a8e19d42c1858b0fca39e400592c3033a5c4c1dc84a72abe361cadc80071eba3d9c20882c70bc234bc10a8dad1cca069c7a78fa2800f0ef473c955f1c8e361cb89819d0772394410684d10a86150420985e1000e499c0708c4d0216367427d8e7502f6378c77a4c4d81c20c146c38d9f2555129eaaf8d870a5e19d493f8de51eba3d9c20894fb058e178413a8215044636b41904279834e3faa08acd2f01d3394c00a40079b0e34bc10a80e91e3e089c20481452a8a07443d1878b000e519c2518ee0801700143f285831cf2557c33a84a700163d9c7ae82c51c2d002e3a485831cf231a42c5819d2a8e1c6c2a18541001231941dd8f3504f24cf473c80e90016089c78f400b9c8e045426895b91c8a34bc10a95b3082617842048dad028a51fc0058fda894f162c0ce85830cea129c7ae8f67189a0ed41638e16989b00143f285831cf2129c20882b11ece4cb433a8f5d0b160674aaf954729f60c142f68e53002a34d47368d9d1899129e002933d0fca162c0ce80090a82150c00285831cf2557caa38e471b0e0eec13184d124fe39e433a84a71cba104c2f08e53026200540a28d3524ce0be42f187fd1a7a31b272ec6d92b66584c10080e91e3d396e84c867b2121379636a92c30e5e18446f247e58b1600140ce838d07624cf43f24e538d0219f461b47e5800a17beaa3858b0cea17b43f282bf0029178e729814503a2396c2f185ef16e51f96340867d1ca500562f680150fc921ee8b8887b1da939263a38e769abb357495581db1dfe457a71dc67b0d0243ca653c95d194e1cac75a4e179cda3912626cc4d01b2032c76a4c4d9c8e074495587a71cfe31326f1c46908de19ec70b45ed8bda19ec7774dd3801a4aac6e984371acd35461198de28aab1554b0a4607abea133a135d13504d642fa190c3211e2d10061e58606800b00142c584012ab2057433a8e3b1eba3d9c2a2844f090602cca2682c11aa138eeaac815d0cea15042788483289a02cc0588d4d1aa238dc71d80d91ad20b0401a843f1b42089c1238ddb255538ee33d8ecc9bb7376c33d8e3a87cf0f9c2674e25890636be27893769b234114731848f207d35eeaac801c88033644a26858b000a19d405984011eba16b49824401832e19d4a6d80091af610046a84d918b1606522fcc6c90bf135eeaac9399281235ec0cb42938caa0a4a6bdc19501660eea6abc6111aad03366bd80cc800b00146c88f670b16065c0cc815d2ab236bc7124e3d84fe5a1a712c545289a113c71b88d11a4635326d7d71304ba3bac0924d4d9a9a36bc0d08f409b5f39740cf8e489a3b08b486d44e989d23dc472e81bf205d13a62748d1d1c9113a60dc81b31f9d0ace27482b29b5b19ec34090f921fe3d6474c4d91800a162c0cb9559033251342a084f102ba49244688e371aa203946b496630512348c6a682e91c4a1cac7724d2388d23296790875b16511a7e0ae926705fa38f2274c67d03663faa19dc7490c550ba67e08eaf03664092141c4b51259001633a8e9102ba0ba4002946d0a89001674881230322162c27684f305d219d4002927f0dee348c78940059d220574174812324ce06442c5955909e613c426882890e3619d415f827d050653941d885e1151a0cec3a48daf1b0e0014822909303423b5a002ce3711a2391c6898ea908d200146ed8d3d255500166c8800486773b148408f89036a3c62174cca51d2255642c582e91ece5c4cb1082971aa10ba62c58d2f1a32391417e8ca52586) (ReplayFast.packedGroup 6 0x4cc4546810b002e3c148834007800e001433a80dd01660afc08a40dd800a038c33a80dd022a091c16240dd800a05840c0818f00024dc433a81152b9a0c2c90f81131eba15142d6844f04ba38f454681111f1a03740708a8b0e5629aa089c6750002001408a921f26e2063c0c095cd061614bc26892492aaa15040898c3d1ac20ba453e875b0e5609aa08ac00503020004074d41701d103260fd85bc802b19ec89f90c71ec6439c0eb904a800b000438d80c9000a055c9cc961d0df6040c3a580150a8a113c6ab40158c3651ac6ab4005800e19d400080c928ea1d2c3a8947b0d5e1bec00283d5057e4d2c32a8014800b0324000937102c2120c2278545263e505c546800523363fac0e08e6481a7387c84d40c98002164c33a80d31e92505c00080d31c8a102410a81610a8a113c064819b2a7a00146b1847109be2c6a064c00126e2034c10a80c91c8a10247ae81610a8a113c21a94e10306346407780e9299a5064013834f0666087c7078ee3021639946f081bb1ad6137c8c2410b8cf61a0488581bb1d31034e00481610216499c00093710a82034c0cd953d03aa4924268852f29aa044c7858675057e0b1412196572b6630f49938a8d14fa1cac8cc411382c2499c06e867b194a12942518113044e090c2548a4c822724544d4410b8002034c268819b2a7a535410a8409019200147858e6501063404136867d1a4a3faa069c67501a6042c1dc82be8217058406980e70a8235a400093710cea0024933818318ca134415f827d243e56cc1448ee302160124a668f25135203ac27782270bc22a340898ed7233606ec8224113994a378c252913f1ad63d8a085d371151a044465280e11d52042c2378d5082233b5c7f581b32089042e65280e108de12942518203131a371a069c0010306319406992c324fa1b543088f250e961ab45798a83082600940ea80c101d102a6054874e81ef1bec1ea40d380024dc41448409030634640778e45042a319426894170a8203a402494191e4a26a41a783330db213bc11383410bc23b8c00b8d6b0193034c06440179bc2348c00b40e99a3200141598e6481c319ec8cf8edd03823fc206ec49f194902a63a886af27e501de8a9846b1c1101465f484571855005607382c5057e060ca3840078002164a002c67b0d02442c7d581c11d31000e24b8ed48003001400181850002000c0ae8e248003001400181850cea0014001815d2a8e00047ae8f6702fe061c2a294e1265a4d646c38e47000e16942cf800d05fa087c01a82c104c61894212950b1bb6374c27d8c85034e3302003c003000a00040bf8f67265a03ec0ae81250a8a113c0c3971b0b065384aa380070e8e01dc736887a800f0014aa3800302ba0004a708f67265a05fc07d8125012e15142279359030e5c6c2c180070b7601dc7368a8d2331001e00080052a8e000c0ae94e11ece4cb4723867502fe361c07d8125012e15142279359086a061c7ae871b28f20c0c35d85552bd6088c7a48e0f1b6a34bc15a92aa8003001499e858300060014aa380010a32162c003812309e216842d2861b05fa53a467b84f30c261cbca7c84d10d3e01dc3d98cec800f0bf409194448003000437b82890e8e1d0c357800309e613c4002954700a2162c09180070b7617b492484f10d3e01dc54682f91dad001e09180070bda03a412192d71df24fdc7284007ae824cc430c83951ca2572c08a4001800a000c276871b09e61aec0c3924909e219d400085bb000e02a432b8749002902a600285ef000f000c27984f10b760014aa3858b1d26492438d80130e9a0e440038e790246557c7898e470bc201dc0548dd1151a37ec8614077994a19ec03b8de31fe2069c76e4001800a000c27984ed09e2551c38d86bb030e162c74984d1060638e40f08d8b1df23684b3182151a5e36d4113824505120ad49558d5d0002076c2f08eff04da5d041d540cd88de11a46ea40a981ba396c538908520ee11c43958bae80ef19ec0ed8d8701ba396c780908f1bc61ed2028c005030e000a00ac6bb072245e2003c0072a161892003c9f909da13cc0ae86bb1bae0c041b44003800e5134001400b99260c4a001c007000a551c33a85830b16000c00580151eba3d9c0c491c30582045402893592b7210c4215864d1cf20fac36f839123d1014600285830b1600547ae8003000e002c7b386750582551c08a87470e920a240c48f8f0e3601440b194fb06e2025caf58de680a334bc2048145006206248e181151c8a03340e887a30f4a1e2c02884df00ee5c1472880eb022224f41038db10d0230f203bc71b07a60e4c111847d1ec2076c77f918680a32d243ad8b46802b002c4888003263e15042a184d10016162c00380052a8e34bc0668409028a04543a38749031202c400a966301ee31e40544015800a001c2c195470b16000c08a81890e8e4c7c14480508017000c05980068007162c0028007011e551c005874703120054b2280b51a5e3d9c2688409028a00c4004807500ee033417e871b2a0a07443d1878b1396044c643935f29ba000c36c946b1c1e38b49558df503b63bfc03740158b06005412e8e17015b19d47a44015800a001c2c1800b03121d242c595470e3613442a08c65002a02b4adc966304f610ac71685cd1cf2025c69780cd08120f4c0a2836b01530ddc4e540158e36001400385830016)) (q (ReplayFast.packedGroup 6 0xe4c19d433d867a195c73381b31ef5195e0d0819f1c7d0d2e32b834a982f5d14b7e406f80de41ba601c8d11c6e11a46a64bf997d61c2c88b4beb8e121c1c88847b18f6241925f4d6ad0e5d2ed67b581a71cad2eb6383870b22492e5637f834c906f38ec8af867d21e111e641b847895271ba45494ac995924d4259fca6b14952be65bf8a5d06ae2ad2157d18b17760aba579c23b1a392a2611d8235215104c654481311f6d2b4ea3d848718fa0e72566c031005e368a564c6e30dde2aca549c6e515a52a364ee9777140d000e001848d09263b3a545c67f095929fe56e8b3901e22a9253ec493091a3a3a178cdbb1e1e0bc479543cd879a26c2524d37f149129c65758357152529ae593835715450c6e18d8b388a73111429c4a4984b6194c6338cdd0c5528fe25f84f8919f458c2848fc683c71bec1a3834b03c6233a500c1491dd127ce033806506e634a2452c2891149274659e842116ed272e17a8da8931b41c45af450b8c861a0a282c5050a163f0a4c3c759164d24f625a84b3167d24465278b4706ae2a9a1e6c991079a260a155c2ab13f515e62bc8b3091af1d544d648a794a62aac1ab8b608e9f1bb43a748a5a50e10ca44dcb5f0eb62d8243dcbbd0eb22f02133c42104cd21ce50483cd156921c631f921890cf191c243474f8dde1d3a41acaab1682095c5b047b58f4a28123d9c2ab13f91e965008a068f47093412889868f0f0b5c188476f94fe30ea3b4cb1b04ae2a8a3a7c6e315910a7614e876e8e9b1d545b047498e2e0b3436894368e871d5457545e38eaa2c9a1e3c3c70bc51cf659e87378eaa2ce2387c78714151bf648f87f28a0f455c8aa85071f7d0abe1578b7a8d6f12d4373856d08424a2c453886110fa1c1c45746258c4a154a34fc457243a103a343c8c311825b8c48d4657ac3e0d42327c5e52791189e16686c50c4b1c5c9de45f78e0e1c2488f45bd8d5616f22f7c71d097e1bf22f6c4470bee20d425642c5878e0b1444d45e3a7d646f467f45e18c2e129e30f868280ef01dc8af44a38946129c83f45dd89c63fec0e18f648b9b32342ae4555a0d63c1c17a9052821304242aa45cb951a2da44388b788b7b1a9435b86b519f10da61b48ebf1fa606cc818436986d2397c0da8e4a8b772d5c57083a314a116ce2d985a5036a39322dbc17b0b4912a62548e668b6706e42d245ad835a06e480044a3894e128a2d2cec1206606cc7ea42f98c8e0be22b4c1430292053c7734519889211148cc44fb85ae0c3a272c3c915b5129e2538ded1eea06c47b644e3836e06f47bf44a99fee06e483344a78346067c7ea42a58342067c720417782ee0a92199c3331dbe5b3a064c64f019105de0bb84d709b63ce223fc47f22d5129601381248947400c0da8f86892f35a41a340898112021c439447d812e528a22dcacd04ae308a218c6c90d8e1b2c5394425834e3a9220ac9d11891104e2cb8717059a58cc8dc44098e2e300a202ca53074e26921f5c63b049a07b466791b887570eac5bc41f585b607d21f0cb7915620d5c52c400fa6a22b8c555800f16c10ee6006847108d231721d5c76916890e4633883fa8703058c93343779fde5a948244369837206fc7b941e18c8e117c0f0433d9ed239540d38ff686670ccc0d481a71d7d0cce7e981ad1c950c860068443086e35ba18dcaa506ae293218ccb4516d20fe4592430589661392181cedb03424122180c2b9057601fa17ec3c915d90be6a3a868685d32cdc1e482b485830b041e38a04858f02f445242c5a37a3392160c3d113e50ad63348641049a52841c092790d264c4a159d2bd23710a1e89f81411fe106be84b81af1fde069c76d40d181a2032c6c74285a5764d3c698427787c210dc21341ab84ee2be468881ab1c510a0635c88d683bf10e40ef427d8e2a305a056d395015909de0b28b9484eb1c54b5c426d85be3762135ca3f1491094e2ba975a84531914969422381ce52f210ac23309c5081e37885ca840715d412941f3888e3bfa096c13d0259078635c840483bf03543da41d78c52326a0d7c1ab035e392a0e8c1a5035e397a0bdc5dd0ad20f14577413186360c647cd41159d4a0bd473e4113809a00b416183e309f9044607491971c4611ac8c440058e6e0012066c0cd10cd042e6f9846f08e2449a074c0e91c2a11a470e40e988de11c48c240cd819a3522070c2012b650376af383dc815b4c3c11282db061901b679f8f3305e23c5200bc03125c9001e3178635134d00165da8bac800300040568016800300042c980070002164c00284f309e219d40009371002e120c0bf8d652ab2487c0368a8d022232946f18edd1fe206cc825406dae822fe4ae240178002164c002800102fe556407440158e661cd43508cda800f062c002400380064632002c007002e001433a96a8800f001400b80e5000e055c00093710e3619d406e81332a7a00a4013802101d6040c91895412c8a38649388ee304c60974140806d24ce4e6437d82c51e92089c2688c6528d656cc2f08a8d002a07cc76b81bb23350056652801508d212947aa8d6b2259005e00b8001000e055c38d82fd0266040c9cc86fb0e9658c4227946b0a8903761a79398802f00042c9800727321bec000834f2c3a04143a58005289a1844a9e8559067a0ccc18b818f0e6a39142048e6d1a3200043a5861b0c224dc438d84d128d6) (ReplayFast.packedGroup 6 0x3c425d8ada81bb03741cc44bb87665c62081c13902062a4a04cd37b013203121fac57508ae19b405e93f104a20f140b5891704061fcc3fa91d701ae1f2c414879f09760a9c129939d039a08ac21c813f0f290a7621085990e2e12d422b889f2a9252bc412829d0bf50ba610985c9244e224a138c5df1439099636a93812b4e14f498e94db22521ccc39783b30c2e099425f93272ad6287c2b58189030e3c0cb5383f1005608346cf839f04e25cdc5928ae913560ba45be42718c5a39ec1fa8b81135a296c5aa893716d62ce41388a0e87eb24bc38b85970eb2527459589b1167a21bc12684530cbe1dc2132c6d50e660ecca6d93812b4e14f426883f5000239ec29e84d12b4e1b549c094db0e660ecc1fa80010e5e18b4894931d0e2e09945c089ad14b62c9c5aa8b6116d6197412682cd08aa1bb425a85971731099629e84d12b4e1b549c094db0e660ecc1fa8001225209943ac8a5e84cb14f426895a70daa4e04a6d873307660fd4000931d04ca24be3ac8b6e84cb14f426895a70daa4e04a6d873307660fd400082650eb226c2132c4d10a7a569c36a938129b61ccc1d983f50bca0e7c8d2826487eb1cbc3168733073e2de4b9b8b2515d25cd44d58b5f16a624bc16686c50e2e165c12681ed096a1b9c1dc84090f560fd43e187f10fa64bcc40e838705f60bfc11b816d1ad52e76459836a97331b3ca5744b782d612da516ca2d13f5183e5c8860f15dd2e463aa8743074a26b2589cc0d162600e4547459fa6e20a6a251c08306410c9e251859f064d15e62bc8bd68bbb177455245798af215dc5eb4b8f8746294a5c6c665295d2ade04b942c95272e6ca62830e8e631924398430dac9247dcb15830c95171d545a3488fa9ae2bba0fec88f0cfa07f2516c9ed13ba095c50342b587420ad236ec9e50dba28b2151c0bd0f9620a49ce86810545183637493fa807305ac36482cd07461cb401c88b10c1a5c1a04cc0990c551da656d8769164d290e16593b292bf19aca0a824b2365233e37194148a0f09449ef869b19a114162838505119d149e25e852692af04ac55a433b87a2347a0fec59904a207f2002c005067502fe00280be92ab0014ab04949800a3c9a23ec00508f9251e00295629287001479a427b800a09ea49ac0051aa5024600280908c970014325490f800a517229bc0050a6d0d4e002835292130014622409b800a026a46dc0051285041e002810691670014aab415b800a056a446c0052b2921ee00294908fcf001448447b3800a24d23b7c00528391d4e00292048a2b001428a4731800a47c2315c0050c551aee00286ba8d7b0f2c55b46b58842094a358c6ef2782505450b46ab8d0e476a352c4450a764ac4a3346578c321884341462382024d54a6181328c371d5c5b240118d3a0042309c2cf0801180e0d68fae8c033a74741831f1c8517de002871b1c9117765548aab143a2aba2e6cb7f156a03c457645c3975a17dc8bb45bd97d62fe48b242678de2099a2d9ce0d2be5168e30f8463192e17422d0c7b313450c9e25183270bba37b47b6459f83621772295cc492c863042271c3cf13b910fe3ab8b44864310fc1904499888e2a2a216c1650b65104e2e688b287731b3c2094327834a138a140c6ad05010ade3718a9285371beca76424180821f9a04fc6030c0101662b688da80231bc45f0400d8d9a33c2002c00d009a011c02c86ab0c36188c35a859f0c2616844af80110b160adc2ab8bd304824974341829b0ede00142e1856512ad004604f800d80b21aac30d8613001a162c3a5925d0d060aba006cc2312be004402c86b10c261a942de800d064e25240c687311cd90c9e4af86a507722e3a006c6b10b7a308c0068d7d09ae0c9c62f847112be2c6a193c6b10b7a016492c832687735bf4736432792be308c0088e6c864311ac06a956f254212b215bc0590d56186c309858b0e9649743418b912485090602680470d6a1aac5e98049198232146b789551b01016630d86130d06016204fc00d07e2302402683210092027c02580350d620adc2de86570a5609041dc8469111a35c46b386bd1979090602680490d6216f415b86570482012c2d0894f12962e342988d0e80b3016400683f1181201240238c23064e00142348a4319d90c9e023804d001a0fc46048d79190a11a43a9894680b349742ca85a10b460164226842c80b3308c00683f11812186c309805919ea33b42348683000b16842cf800517564f645d940598b260164611800d07e230242ca861b0d6a167c30985a10b461a94341832709a214f4b53801109320ee423481911af22ffc6a044998c36184c341800d07e23414604852f0b4221ec9218001170e2e745d08bb309322e62193c61b0c2616543418c23001a0fc46048011121e35e4234832710f6490c2c28000973b00342cf85a108d22e745d58bb310624f6440394771add308e6bf861b0b3e184c2d086830b952e362cf85a117192e7623484ac921f167c2d0876f171e243c2b3856317392ffe395876e972316842cf8d7f17761dba43dcbbb10f52e3e2cf85a1171e167c2d08bfe8d7b135c35e494992920032192c0e50649258634182be92bf00341f88c08864f2e441938bbc9293135c26f8ca08caf00342cf894912be0fe44b04393920223bc1d18940868f09fca5e423399ae0d1a116c23b045a08cc850433b8e3e))) (q (q (ReplayFast.packedGroup 6 0x6464442c38032131a138c0191905092600c8c8080ff006444c4069803231ea031c019058500b600c802c809b006403f4049837e3dd2023c561035d007e0c38a3e80371e5492a4019803e006449886911289006600f891500c624c42c685830b0a01246168019124205ac482816b00d1006648a80631262163400c80490036160c0be8c2d009a011c4de8d9080d32b9c138890a80c724c449c80010b0a48f43088c330eb61cbc4a0404b82563f32024c063185a01244b988e5042630b44b9804d0096011c4ad80bd1d0a3a1c210848d12ca1614745404991ba018c0248c2d0096011c4948915042602f433d86811d0d018e47d86fb07a620aa024c049077a018c3e787b313e5018e1e588fa8093239c1de88e511be30b4471804d008e01242ef896b11c2108476981bf1fc9007e00f8063128219142ec893880cf108405e8eb880c72504b768066803f007c0314067928a0f4446e406390965b0403140658aca1ada031c2490d16434c37d86af2b5e01949fb806300ce0af2032cc2d00ca018c023804900ce01a478f892106d2252c2b28599129e2c7447e8a45120509262c19244803f24542b688af003e4fa41c986fb02f24a6c47d401fad821a2c49094b511ba006400f84650ce21c6c0318067057a1924398862b049219b461683bd07aa234c37d92550ad623642f587290e4e1fb246cc5991251234e573890311b2241448384210aca2c5a457c56d109725143aa89388adb2454032804b0092019c2b689410c8a4f8c1b992690e5e1a84354834d07b117669f192c311de2494934825d12025c8c469456d985a19c4b76897d12ea15b42ec86830c8625ba2b6cc2d2dda25d4a5a8967084225f4372806500ce22bc43f884b129a14bc2b6896d0b064fa41c985930d5e1bec0bc817f03060dc418782908adb15b425a850c929b30b42c6858312b9252e4b48565129520ae16f8f808c0302f41e58600904f025c4598ce6891f446c2478e9c887310e487e4003800630c23e8c1992ec206722f1c5e3165516ee3aa8b6a8a0b2a2c5a5449f8afe2e8a21cce97091e4412215c4b323750a765288aa906ae2d52148c58300e21c74afd93712b3610cc1c98b3b16ae3b9414e800116f64fa492286a10d5a1bec5ce8af905210a7614e85908727160c977429d8992060c28242918af644ca038c82b2b362b7414e8a5d059a2c34594894d16f60e4c4158b230b0657ec38b85bb167615ec5bf8453093e000401386c50dce0a445ba87d10872106c215807100f6209c0998d75232a4dd47f4494d929a20aa586d383287919ae3358b0c95bb0a74415894d1622160cacd888f80021632415c29d07b620aa14ecadd111e0a741d18c21129a2ba2610c29d0746308261bc65f08a6127c24d4add853a0e8c56e8739072627b41ed8c3b186d20ae14e8aed255250f41cf8c3d059a25045048b3b0afe30dc2c085bb27d61bb44628b9f02ca20aca268c44905715fc9c1882a986f32740118c3698770e7c61d944d267a3116a0b8198987705ec14e8c3b187b223c5c14c3ba87a4e0c2c0856b187616ec9f586ed1056231261dc3a32bf227b2415caed1652282422980bd105530de0628918984735ec0cb482b9d7e20ac639846d1301299e2378d8e853b0a740e68a5306be297c4a6c58327d21e5607b9244853b0a7452c4439929a0f5214eca5d0eb6296a0e6ca4114ba29340b5872b0a9e218443287cb10521e8493c843914b20a740e689d48873290452e843906be535a21cd43d0c92297452687290e56290438d867113aa026405e8c7f0bd50b565cd819a853b15c422b816b29a221844ea8251078a0a8a115c251053907362ba816b04a20f14101866d273a02f49d3825327be221406b8439054e073416a822b027e23a43ca426982d612d416783c104d21c94533479f918e1e7c0e54c11837a06dc7de4891a02606dc7d646d19e36065204fc6d109661bbc165809e8a43224429093989813145cb0e46098c1253425ffc101270d2f4e07c81352b922f4a5fcc30729b92fae021933e97c30574aac8b9b01f24834900851708f92f5e27686ba97a7145c0ad4bada8b25622351cb9b01f2556419c832f0d46145c35d4b998122190cae7449389263a9c89b848f2265124e2498e9f091a3a82249c4931c4d10962128fb6910f2e6412d83b1110e07ec0598bad17a658f4a98848297a750140ea83b104b6221c9e6924c975b0ec412d8887249a090c0598bad1352102e2058482975b0ec4059963d090613c42ca4bab85ce05c49a54b998762075c9b74a938ace4efa507c8d1071a589249bc577038d10c631e84310e590d1e072834683bf39346e28fe303be3fa2497c4db0a6924367e08db91f8912e62c284b8912704ac30642698dea09a2141c5710505224643d921690e305ac25a885da74e115c42e87c685a705ac2ba845705a5172636485c88e6704ac05e80588cf7084c45a867b1d0d1aae82b8e81034e3e4a32ec71110e1172622b8563060912ee1e58d5e87ef4d2c93191b6853b1bc414e409f813e1aaa120cb1d0b9212c425d83170dda1c4c593890d0d8615f43ac8b252e324b0cb89825d073e0ecc5908a4b133a2b6c2cb863b03da093416683b90812227c44887ab07ee1f0c42292bd0fa64bcc40e96bf2792090463145c99636569c4c38b2489772c9c25d8759164912ee5938aa30e72) (ReplayFast.packedGroup 6 0x4f464a82b51a12085c3dc817f05590ad61278cb30282348409e8c95066234cc0bf81b519990ab666680f30ec6021414cc18b18a909d60bf8ccc84df07c467d424f862e014c027805b0b3a166c2cc826f18de093c075810101f2333464a808b028e1d8c69087b9066e085c684424f862e017402d813b189616742cd8599299a122c90085010a2e34ec23e8427102e1ef410b824e84df017402d813b1896166c2cc80df052e533424592010a02145c69d847d084e205c3de8235049f342419b833f1a4214dc0a38c94846b16742cc8217062e0304010921684530cdca478bee843345247de81c11d5507ae89181c11d3907a62d281dd83ba06ec0db8e4283bb39640e08f6c83b312a40d181ad1ca90046200812b0af61084008416f87920ad20b6c3c508ae15d40b585eb0d321a3c349869b1059043e2c0858c810f003400b80870147191caf04087801a05b4050810f002e191c5a583f1010e470c934839f14be26c41f58aee810f021c051416d801a5be400b40a38146297a087c00d280a005a051cb83189e26c2043c563170500e622f88e4802f0abc00b800d0ca249a4577401794be2df4166801713622e041d0824d0c9e5c1c437401784ba0dd45a580171696311c31b85631625005e12e85970c5e005c51c85eb17e9005e31785970ac600e44ed85eb14d900365a5800d03b212cc59584550ac2097400b825b0762028cb4a83f910c2021c40f963711fe192462340a383b21b3c595856109660fe40f4800d002e028c270870717e5028e1d8825b04ba15841fc863908aa12cc13186cf0b2e1c5441f8839257a207cb1b885b27a6500423b86110c9258d40f381eb0142021406a8165051a028c9a5948b0f060b2435782df10261eac90485d1056e043c2eb86f315a9043e31c84550ac20fe423b844718864f742fa4017802e2bba043c3f90d9e169c430885f0eda4af441e88bb27a6139c17b8430802f00340f481d90d9e151c08785a9002e22c40438b9704ba2f145d383a30e59021e00b88b11072206c0f4810f0b5607640f585a900660b3400682630d9e169c22a816d169612cc2b09401165a09d4270847701aa0bdc224816f0ee61e04a8d80a3010e57520b7c25d12fd043e00b800d03b221bc08793d3169505b62b283a30861043e5cb810f04ba2f12087c2cd07464b8a00bc1d9001a005c42d96cb1695005e2a38b9704ba2f1431b8ba7007100360f481d90d9e165c38a8235169612cc006895312a226e457a863b03da0b341d0824d045205bc979881d04e608e400b824f014a043c3c182ff12261eec3eb87d302da4af48e987ab0b6252841f9876503ba0c8c14c821882df0e8416681ed09661b3c3e187d508120bec3818bc2802f09341d082cd03da18ec25986cf0eee1e0c0b7826f04e61f0c3e087d50812474c17d94a10e060c7400b42198b820862137c24f014905be12683a1059a07b431d86cf122632ec0b780a4845312cc22484430bb6179c3668bb9177e158c1148bc4849f0e8404284590aa100365a584b303b215844d881ed249633cc006423596562d2c0f481d90b4e26c46288b8307665c648ef42218ac600e2107c571049d07be1d895ee83d32d2c595856109661ea467989b283b3169c53188f711ea29e422a8561150a12cc0f7856b03b20e3c91b89b30442035443788770a5e111442d88412c6a2cb413a80852d061e3c419878524be028c113826303d2083c11a9639095508d613182270cea0ab42c78f4d214d07665318a6d14f207644309635107e2cb42d38a8504ea5a0c3c9885907f212cc2b084e10892103cabd41d994f218e42b083f908aa4af440f93d308ee500411a80d5088e09bc0438af128b60762137ca7907f218e440f940108aa158423b80d5257a4f4c0f785a7150a23d447b859719a219dc32c8491151e12ac95c96eb105e2a443c08275107220f442d88b72c2e1cb4137951a84eb12cc2b083f9165a052427041ef8c7229e42b083f908aa23d447b87cd0f524a24925886110be08d4224881f107a11dca008b2d01aa05243b980610f5e22240ec8677257209d44fa85f483b3076457881ee8aa312cc12682cd12260e1c3f987f5257a1db48dc84df0aa1242e59e8a1f166124260958f9c920f261c5954905a7322e6c9a24903a9160b64af8830c920324041d997191689240612e88e791ce4b0c5a148e796825c4c31785a70b2e19d438a89a113f6198412592e7149e24048d2886f073e1dc48e188e685570aac4d0490193424f24527409f8aee027a47ec6c30d8a1b0453948fbae0a041c0cb43798c7a0de203dd71314b500a6aac9399027204dc62d84f909ee00a403d939091df334c15e425984b25772246c025004202ac24646cd8d9a4c8427048eb8662339a473c45516352396b27819885df0bbc48d48e38aee2d7a470d1fb19ae0a5246fc36503fe339a46ec6ff08f923665538adf01e22d1a469c7530249221e0b582cd07464ed4a6847cf8f9e006600c8886917f006456944138032104a0f0c01903c10c0600c8300915f00647c5400b8032002a44cc0191351212e00c88ea9057006459147ed803224223e7c01919591e5600c8caa840b0064102412180320482203c019080d1cbe00c88be8d230064654467b8032328a315c0191939075e00c81d68bb30064648456d803254ea263c019191d123600c8c8a88cb)) (q (ReplayFast.packedGroup 6 0x154401880f006a00cc65980571a76556c2c58d4a80af203440580331966010402785990b2e11345c9822700c2036c68a8d690bb2090c6a78d091a42015c67d40558886353a029c80d0f2600cc659805328ce3252029c803006a01160198cb3008216742cd818b02fe3154666808501e61d82019c05300be014c0228bff199a03bc0198d37009e1664a0c850100aa204413b8d3b0a3e350c26e94730451015601980551a6d01166718053008a350ca958775199a06946a5404580a62e6c64a80331a6e013c22084dd00b6201440688510f2614d40498501026900ce69f80331a2a16642cb804510da353c11c84470cfe17c2022cd4f10aa014c02294190a022e6c64a80310066345469f80db009e08e40a68d430e0e14e2022c0331a2a013c67180450f4e4aca022cd3f00a6166c40a804527321dd4280851f1a96108c69d4045902a014c5cd8c9519c600c469f80331a2a013c2cd85991a8611140468d3b008a109cab98d20811b34fc6a18445011a014c5cd81550a024d720aacd43192a33340a9d52f1a8d02360298b9b192a34fc9a6952b248234846a18501088a023407c404581ae011421d8d0282832e6c0ce4135a482333207cc04f01d724bc6a3408d8362215a019c0f9006602342808ce31a7e350c22280d900a62e6c6a18ce3009e32546a38853125d023607c8ce3011a31bc075810103423332075c053027102360758c55011a49c2075c05302a203e409c80a1032500ce07c8ce302aa348469f844f1a9e055c06c8053009e16742cd823b088e00cc67d8243009a0edc0728c6f18aa00fc0178767010605343b080eb026900ce11d8053006605341ae8151199a32543bc81f081f30554690805301f2350c2278249042a353c57982431a1233ec9cc80330b32165c0a0814d00ae205a07cc0e702a605546908d3f009e111410b8d69009a342411382430086353c67d80f9006622244358061077e033c62a950918dd085e222815300a6166c2cc844b1a9e34ec07c8881101e14920aac05302aa58aa02fcb9b1929014e02f8d090276014c6a182170892353a10bc3170b3a166402f8d09042e165c3df888900a6350c6a787070be508a6220805a83e316742cb82f503e106c64358d4f01f316642cb870d047611242f9405f866e34840298d43062e013c2cc85971a9e1c3411d84490be622243f5836080b7166c2cb84dd07fd014e029805b1a120cdc07c405b8276014e02d805f00a654f40cb405b862e16742cc805b1a12085c3df88190b3606c202fc3170b3a166402d8d09042e1efc40c859b00be06c6280851d0a3e352c69d84231a7d017e18b859d0b32016c68482170f72010c0298c950062166c2648ccd01de1d8c040808b291a31ba02dc05b00a632540ab834500be338c0d893771a6e132462582290d4e24d2114cccd0b16351c2ac8d4b09be15245a041b1866e34840298c95062e166c2cc85010a3e34ec0d88d37086e109c4088055900a015426f8d468363113c0d88d4e842b08fc12441b18062055c0a0814d102e031c3f4804d042a08f467d414d8a3e34ec022804f028210f4abe405f82ae0d04699805f03464ff4666405f8a3a017a02dc053192a312c268814d19c6016c27784eb12aa34cc0d882291a9d06c63dc878b01263334aa3805f8362352a02dc14d19c613440298c95062e16742cc85971a6e016c19b8d09027609ba02dcd3700be053467184d100a6325418b859d0b32165c690805b046a1b641278d0904df085c3dc878b100a024c2398ccd1a76147ca9e424f862e0c5461c8cfa846b08d402984fc846b0414604405f89a2014c64a8317009e16742cd85990b2e0bac27d83371a12045c3c4878f0f6e202410b805f07fd05366a7814d09a2014c64a82291a6e0154401880d0f2608d44078ccd0282132211ac04f28ad08a618b8c4b0b3a166427784eb121e348411d82171a120cfc1a286ba829b13440298c95009e1ee43df878b1032353c0a084c928ae33320a0c59b0b32140428f8d3b087a109a09dc22f1a9d01562cd85970d6634fa029c05500a603e6690805b8476353a02ac0f9062e312c2ce85990b2e015490684d109e234dc02d8d09042e1ee44028473091634ea02dc33f068a14da02acc4b02462f82029cc4b0d45013e625859d0b32016c0278ce3028a05340a5813f192a350c6908cb300a60c5c1978337067214dc68487ad04dd014e0278ce3027e32cc0a28c9501f2052c690814d1a86017409d8c4b0b3616642cb815117a6538c28084d109e234eca9c8d36809f093c0278bff196604f40bf8c94809f093c0278d21028e050464a8b9b1965013e6668055192a04f465981491a86093c625804f012e1482027cccd00aa325409e8cb30292350c0778053009e016c2ce859b056a315407182ad11021edc3b0808b18de08a411a8d08855b093c6a7805d00b616642cb82ac856b093c6668055192a05246a18d4f01de014c027805d00b616742cd85990b2e02143b18883055b17c415a836e80ab093c02a8053009e16742cd818b1a8e31540428b9b196603cc3b0877f05590ad612396f484df16742cb826e849f015402d859d0b320c5c1278d430292050c0a78c95196634840bf8337199a342410b87b90f020ad2137c2eb060e09ba15ac18b1a8e315404282ad814a11bc69f424f862e014c027805b0b3a166c2cc824f1966) (q (ReplayFast.packedGroup 6 0x3ec0ad4271817a2bea104c2cd0c9e09341d0971681d7165c1fc84550c720934259871711e207b41dc886f24961cfc3b840a3873a06241ca4041827a0102002c68b05c605d416c85950e3e025c2c9851505ba0b8c07d80050056028c2768465099d028e16e859505b21c7c04b85930a2a0b8c14a82f1240617dc2638588800b0b6414a82f124061c7c04b851501f600b4002846104e217dc2c4400585b20a5417892030e3e025c28a804f02ba157c104804d1726028c7fe854101d61ab42c496dd000a192415a4209852a0aec7b3830d041213b441342f185b21c7c04b85152eb2048c7b342e385b20a541cd975901ca066216ec2d906260d1c0ce42b792ae2d5a15ac209156d0ab638f88dd05b20e6c90188eb03ca05d4161429982fe25c4122830e852b091c670429386ca0d9c0264041808200c498142918ca21174b8c96bd03122fa2147c28f0e161c1c6fe428f9bee1c247104287850e15dc5b042878eb2238a13dc0bd140d09d613a80bd14161d545044275967a1d5459d424f967a1cdc59d42018aea15dc59e40d781ae2d920eec1dd038607140de8e3482bf397c0e08f72828f053c0a38f5e822742dc85782f72225025604a95b703de0a1c12d839b04ba1abc1474095850e096c1cd825d0d5e1a2c04a861f051d02560af8113012a0a1ca45825b07360b9c055868b0e5e0b7c357825d0a36074c01686b91ffa4c3c2b685d30402093c1574235914e124c598415f812a0a1caf8825b07361cbc16f818b04ba49340af82e70226146c9c3924f289a39b411a88a706ee15c45f28b54846b44f43ed901a82270a1caf8825b07360b7c089815f82be332a089d24d012a096c143839b05be09d438f948b05ce02ac01683e904f631d435495f10316044c1f1825d270e1cbc1ba82632aea53942c68f5d085208d2147c74b055d0a1e0c0809485030c6c2ba88a684eb09d404a427783020e6a13ac181283509be0768bac84932d8c30d8b5e847b159c2b28b4081a758842798bd6812b096c069970b012a0aba069c25b2e160a4c04a94c104c65b2411e86a10d5e1ab437c86f707364904069824913f24e2a124c37502f205fc124824f800208fa124c4f9046b172c7368f63050e459c7f8913f05e603b411a423f8b962d4c59b8b5f143a2dc2069c23d2d92096c357839b0df2490437b970b29824cf4069423d98ce1d2a069c5cb01a505065ff81408473224488a423786160c4c16b9576846b4e941d442318bc62ca2006c25d164a5c64b7e95a72e3a4b0c1cf83b30d4200342c28230801b00345d84231963a2c6c25985470b12434c1de8231136e26544c586e702d6189a118ca4b10ca49e4a508ada83d707ac7d7400582f21624869800507da17da114c0410bd106d670581b51b99085e82081b522e10856324829483e3165c2cc8ba883c317842ad41b1a28a136c79b41a58e261bbc54391da832710442c6415586020e420a9c68b055d05361d782d90c3a38acabb938b0b1d052e40e80a504e504ee385897a826b0dcc9338245051d04c65048b3b0df604d486983bd0ad616140988aed0ce22d5c0b6862d04a205ac25a971110b904d62b5858502622ca422a813502762fb450c8aff0c661984107886110ca49e4283413b94121614594856b02622dec319816d15d904d660f8bd5144e2c1c319816c82632ca422a86fb281222749fa83d305be059427f8673042204c443094d116ad04c64148b3b026a307c0988a26826b21f44148701187e28cc098c0bd186d040643487d527921c2463140f999ae2384072828e81e7025c45984fa81d7132c1f7406b80d64f4a071c5a116a5037e50f829081b70c5c1f040d78e9a2d8a063c2dd03c1017e36c805e814f0ed424640958e3e2922049c8fd14e90236171802702020d2a041c4b30d0d018638a869e80bf10342af405b97fe016a022c1310089016e1cb82e7270d015e25e828080ab0bc4686405380a63f1c81481b52291014e608902103863daa027c15d1b5d011687081311fa60c7c8904035829608ec955403384860922017cd47006600d40178ce3265e34540228c551a7e11bc06c804f27861e9c41984991a9d011601a8033012a512a019c02f19c600cc0298cb2806b00bc671803300aa32ca017c02f1a8600d4666858b006632cc0db8d4a806b00d40198cb31a960704a6a8c6e806b00bc2c58d42805f00cc659805719c600bc07680f304ea3252017c05719c600bc69f8445006632cc020859d0b3600d40228c9500b633340308c6f01f2213c3b0808300bd018669f805719c600d402d94d51999016e0228c95088a054a022c02f009e0114427805b0a7100be018802f0532325202fc18118a9016e3838d4e80af34fc222805b192a00c4027805710b200d4075405b9a7e11140198cb3033e069c6668c6f265e351c68a818518aa00bc237847900ad00d601a8d37006632cc280850926ba34ea02ac19f199900d62cd8597006a353c22183fd1a7e11a46a3403580aa00d2029c1a718dd00d60298ce3101a00d402bc03319660104027819f034e3334637932f1a2a035c03082391a9d014e401803500a6015c6a184dd008a325202bc055100e1e0c4068803006a00cc6598041009e16742cd8d3f00ae031c07380df01c6018468a8c6f18aa04ec11b8231014e020c6848d2119f6098c3b08bf901da325202bcd3f02c2) (ReplayFast.packedGroup 6 0x29041e4824d05822964b8c839f11462932160d7130eb2296a148c2912de209748e194bb0672001c4d58ae9166e2d4c160893e8673001cb9b432f800e2df218fd71325860974b78801f16960c7c52f8aef13622dbc48588f10e2e093431d859710de5bec505431fa5862dbcb89801f16960c7c53191c30ca211745f481892df2001c547401f84ca492436a801f1a890c7eb78825d16562bbc4d8865129761174166824d07422e045ac8be909621b9c0b284092ef50c7636086c515010bfe03995052e4d0b561d98aea85a74ff417f42b788ae2932159c16b173d0a8e2828b48810b0214190429f893e2f7c2bb8bf484cf10e453e85ce843b221494094d0802f2d04482801684130f24b0c41f586a6002a0f4c2cb0d8a1c54374812b096a18343ec92350c12227a0dec6e700f5037e09b813900f2009c10e85d080cf0f14033407b8d8a0b3414140378d5a5e1a00bc8a51f99001e01b807b000e005c06f81bd04ba287c0f492c30766492400a88e70ad61e944bc89f5166507a6003803700f6005c06f81bd08aa097431992c30f4a07d40f4886f0412099c4c9864f15c9099e0b683c5133e5c8c5994209948205b452641e98cc21c543b8868f03d107d61258251132507a633087152b4a1dc466c85970d321a4c34d892d15c906f612e8a1f0c6619d44d28a530d8a4b0c9fc8c0116b616bc4378843037a2b8c66a87b4837b287c1d99249002a57ac5a0856b0b0a2aaca058b4c81bf01ec3ac803701be09744d840df802e01ec3ac8a5f000e00dc33a92c316de5dbc327886f1046037c5b296f115de0824b9181bd037230dc59e40df8b2e297c319871508aa021c92483b315de09344ac86790ee1005eb898036800f00dcb89803704ba01ec3ac86752586001c4838a5f13622dbc98c94db248e005c3538aef16ca471c0b28208800f097433a80070766491c00a95eb19be26742c2836b167e2a8c67782bf2482242458e400784ba4b0c00381f50bca037c0f4839f2386578c1de8e7481bf287c5268a5301be29020faca1f16662d6c06f8ae483d34b0c33a87b50bca287c12e92c3000e46944cf89a502da264a06fc16d0f4901ee01b807b04ba26b203dc03700f600dc0f48b611672115c0fa8b270aea037c57583b323ba49245b59251168d037e01b81e916c22ce422b81f5164e1c5432f816b049a0e8416680df2baa2dac98e8b4683eb4c64a6d92472db6470c3698b4715d6296c1cf8b6b02d615420f4cb390cbe00dcb788aeb2e264b0c38b824d13e2296c5b582cd01be11442298b270ca2470c5f4816503120e1c24487f307e20aca06fc5970c6a26fc3bd867d10d24f2201bc0df0eb62ce406f875b03d22acc33a82af04ce161c2c2833f0ce6281c0fa8b73017a15d4109803709662d1c25c832f0a4e505c65a8e8a806f037c3ad8675055e099c50381e91566161c3398b73042600dc19f81f50aea115c05e896b077a18842c2871105464d2452d82cb0d964ebc24287c90cfa0a7a151c71102ca4cf41c685531d163acc056885f0e4a4ebc52d426781be1d6c5aa8675055e00040f48ab3025615ec133889b0b0616445039419017a3ea2133c0df0eb62d542bd81e9156604ac37a8675055e099c5b98a07017a0b52133c457096a18c4388842104ce09a6424851283d300dc06f875b0cea0abc8da86fb1a0e0f4ca0482df16722d542c1927f09fe07d45b98211040d00de06f86310eb619d415780370df6281c59c831f017a160ca5393710c3e2dcc1c99253267a3cec5aa8433198500de06f875b15d619d415781e916aa00dc50341fd8ae21bd438882690e460c8a01bcb3903fa00dc5b941fd9566184c57541e981be1d6c55986310e2219d4157858712d60cfc32c867316720ef450381f516e6115c12881fc81bf19d415781e901be07d433a82af03d22dfc59d8a09017a161c3398b750bbe25ac1de8585054630a46838ab52e6622d443f868124f64e72151c2a30fe6218416941e98cea2d5c15782b724fe4dc41de858303ea2cec22b81e91852083c4308a090547094415141e98cea0abc9b8858303ea49fc1e981e8856f19d415782b70b060c745bf42b78cea223c15741e996762dfc504867516ae50d415b8547055e02f40f482d580b2106cadc40df80160d4c8da80de84334f3400941f58cea226c5b1414182820b52005c3390016566cb4283d88017002c0fa9685257507d62c094c726a1002e98a858124a652fcafd809d29aa05fc00581f5030616043148617115e08641a294252e8e0e5403843458a7e22620fad4bf0b0205fca6a92530c2e5a14315818303ea086439a807080174e2c1b582450306002a19fd4bf0cea494c30f96d30c2e16042c981830e6a0aba19cc581297e0cde5ff952b0b210cbe29e800086470b3c1e084b52e5e083c25a972c863f2d84575816d16710c765ba85df0ff50c56b298c2283d32d5c5048b3b1e8e01645b14049885a07a40248e60861f0ebc0bf830c83b312a40ec901503423a72183c7fd034e180a155c07324d506ee15f836b1d1a4bfc73483070aca159c4c6955505562d120dbc1b70376392a186c2d910750c2e15f8e8d131a038c2b8901d1d4e06cc7dc41c19d4a44f40e08fb6860f596480d42ffaab2065217dd30915610bce28b88dc85e30f4435e42e389c6282a16ed2d70d09040612682cd0b2e1c4c080877a82b7))))) (q (q (q (ReplayFast.packedGroup 6 0x345f643bb801a28d21dcc00d17050ede0068bf4876700345bd43a9801a2c421d0c00d185d0e460068c3e871f00341dd4379801a29721b7c00d17150d9e0068bbc86cb00345db4361801a2eba1aec00d181d0d4e0068ac4868b00345a4433f801a2fea19cc00d14ed0cbe00686de84bf097c197916d09b63d0a197c4dd09ae3d2a12fc47f22e901a6034825f08260e742308463063f0b9c0164143a2b245842378e02827b050c7e1813d1e79050e0a18a00863b513490f8c66860f00345b142e3801a2dfa170c2e12d1d08fe003823e85ab20dc2de8b7884db09b42c2858c8583001c160426da96a001cacd81cf05820b8c003959b0a7a505c2c386210b0a4dc4a5a831d03020e6c136920b2c620b5416ec307001a0b7218ec00d000e566c29e94170b0e52d42c2947505aa0c1c16ec2dd14690c1e395889b166e208450242f5857e039c10c42e3800e566c29e94170b0e52d42c2839f031e51d416ac2d505ba2d7c59b8a0310410b760068c0b177a2fb4617856110410b560068a2b142a286c51a837914190b065748b5f166e080c50242b78bc24c9a117c88b267a0c9a0ccc6c9033200345598bfd01ad066655982cf001a14040bd83d9156604ac0cc9383045e08c403884d483332acc0bd82b70e5606649a842b78c1e5a72117c00d27060ed411881030ace3f4a0ccc47b0dda1b2425896d111824fac560857d0d61044e3aa935104ae001c558822f0b0612c437381131c9e4dc412b8199073e0e9405689912be620aa117c6e70d9212c441a8571125a28b2089c75526a2044c1d186e709621b2400388350756158c2fc8671237615ac1de87508227095c37384b1000e044c1d18ab10333160c9b886c927d2133492286ad077a46ec2fd85670726155c4ef8ab902ca1144a8341138eaa4d42036c11300d9048611d822f0d5501e60398079097e150c090415b83320674084815a8547283c199427b88ae4ec445c88b1170a197213ac00d04ea09ea148d4170b290a1ea6a859484cb115c49b879b0f4248d446485530d2a5daa12ec1790725090600682a2821f14f4087420982ea4d2a0dec87b2c3905be22d8b0882970bc4171410193a22d6200fc5990cc6334200ac3071ef6399c0df9066801b007c50f825d2e264b0c00695a72e3252d460b839f077a00545a081010296269c4e289c9131e165c25886e70e9226120a5c101002a007c0068c17077a4b0cb898a1f14a62d84b918b5a8203007c50f800d002a19149348ae2802b0054006801f2dfa1a8492a856b0c8a49a433894b52b4e4b0c5758adf15ca2b849ad925715b5005600a800d003e5bf435092550ad6305c1de9719073e52d4ad3800725865c4c39c8721020209348d787f30f8a05ac3ae893d119636ac8eb87810bfa115c22c814b03da2cca080c16b049a040415b91d6820312cc25a8a6e802b5c4c12e8989003e4b0c12e800d2dfa1a8460b83bd2e320e7cad3864524d226b4a5a8d27134e49542b58671002a266c4cc89970a624d6c287899515ce5be405888ef2655005616693571a4e1fc43fa84090eda1b9c4e1967f13750036003825d1356007c50f825d2e264b0c0038b79001a18449348b5f0e6a0e7c93e8673063a040400a9779037a291a00ac24b0e2a2da45748b45166e2dc431d82cd0966115c160400d800e007c50f8b5f003e287c0b783b32492161c9618007248e00542b58cdf02ca24049fa8ab116f21ce49d493a10aa6003499a89f5183105be00f8587000e2de4b898a1f020205bc57441bd922e29a20b7ca5916be06f45a94101a5861ed2075cf670b29007e0b782dd2e26007c961825d04120e7c1d980eb048226845a18a4f168e2c6caef8adf08aa5c8c39d810084834b0c12e801f2e260b7410480eb07660e7c2bb82410f9a219493c931105aa27d4572424195b62c845938a4b133a1394b9140eba586007cb8982dd02de082407586450766151c22f96f9031e02c40c485950b261624060851d048103ae1d9800704ba024c38a8b7914b22da44d58b4515d21b8c2cb863b09660b34b9180eb049a0ee439d8b25295e0fc4328845109010826003816f05ba007c2a392c323865c641438291168905be92483b304ca16342b5927d0ca649241cf859529b61b54ad382dd003e001c4d5816f164a2ba427c8455049a12bc10442ddae26007c96180872b4e0cba160c5990dca2e32148c00716f22c944fa8b6882df06349244087810e2dba00fc01f16c205bc5b2875916be191493483da82df05bc12e801f25862d945b08ae307925c4c4d28b5b2e46294a0b7c3b3239d007e00f864502de1784b36416f803e05bc18f424187b600720b7c58105220904ad382c104ba4b0c0b785951eba1a2c7b382bc82df5c64ad386452e26074c0c1818d031e162c5f4861f2c5a5d9416e9267021605bc737831908d63d4c17a90bc8633272c6ef416f82de11a42378da505ea37720b7c16f08e242ec17a8f5082df372c70d8da71c221c2c957401f863e007c18c858102dd0c669948183115905be14882412de209741608319030605bc456431985220904b78825d05824ca40b7c56b000e05ba00fd2c3063e0a4412e82c12de2007c2c98581063105be4d58ae902de2cda085c10b1bf244aa18cc007168a2de418c8b6913562ba45a984b10dc60ee2160c25d05225c4c9618a4b1312295432085972de2) (ReplayFast.packedGroup 6 0x26ac1d88879063a3a2a030c01b04ba018406f83d305be502427f821116a62cdc5af820716e103f61258c072d89037e03080db84722d4a030c0a900360974339937127ea2ac407e80db00c2175420d80df140a2cdca278b5e81bf2fdc5a08bc914361bd43994061956215ac68580df0f9e2d4c5028b3716be29645a28b2514061bd433680bd0596182c31e8c7f00c1037e2b58b45140a2cdc5af8a591356158c13d40db81fa070433993f51562006c9b880df24fe02a412e84d102360e34b318d0b06d62de406d81a5067a04ac2c5818d031e3ed47b48e3f1f663edc6db8ee7113614cc0b38bac838319cc9fa930f2cc5046e07e867327ea2ac49b8856b24fe0ef4054825d0382046c2c584f726ba56e208dc11b032d0706b31811f01fa19cc9fa8ab100364dc42b5927f077a037c054825d1a16559c06d811b29160cf4adc92090b16062c9ae82d5051a042c2418f1d14c1046e5bc8165113606940f48a5881fb19cc9fa801b04ba1c6c1d788db0ba24c3c3f38c6b0246181a054c0070765006e05487470b260b7405487470e8a03f437d86f70df21abc0ef825d0b1a505c00d81d528320a2492b8235075e046c1b581c0846b4d2c1cd819b04c202d200dc1d50036163208dc3af031e046a0efc0a929aa0b7437d86f928321d1c3a280fd0dee0974187818106d6046c2c682890383000c18d81c082371634a0c828906d608d42b8811b0256019208dcfe91b8a11bc0ef40a981fa1bec37b86af053602a408d80070471046e1ce86210c32078434440a98df60a6c05486af02360074174c7750b290b7600380fd0df61bdc11c4151881e11340a883ec85370a6c00380fd0df61bdc1b583af061e001411c42d987fe10041fe8011084d0a6e12e86f90df64904357811b000e03f437b82390ce2019414d91e105b20ad2032d25700c90b6625d860104262cd215ac43b13ba27fc02285652d8227da14dc6f70df603f4003868b047101962268aaf154a2acc5558065154509261e5812b1fa2390c7d780bd0e162ce211ccab1140a2dc40088b3683c34fdc15f8657072a060c1ce41bb875e00120aacf950eea531486f870b21a10546008843a81fb03f437d86f70df21c6c0a887450e8e268c0d286490e6202640aa89fd15522d445978213017a3a2c2ba8b4d2dfe0dac14e8e8082b32f3c1098abc82ab4784bb2415181fa1be44d186af27ed046e9bd933d073903f637d86f70df22aa45a88b5513fa092c1e582e916a619c407e83af000a0c3c28593491206464a07ecb5515520a7452882cb0492249c1549565169d034e24593510eae0f82008c2130cce0042060c593012b49942ca40539fce31dc7ef404f83aa006e0c5818d02fe0254029804f02463d7406083930b16006c05f40c1812e522c9a482d92be257ac30c85b5056902fe0e782c0812b013c2c5817f02d207841574053831a05fc02784830b1605640298151018204942798541113203f408d80bf012a4d2c0aa82f50d5e1d2a05fc17f280e57ac0008159024a13cc27682392ab2162c0a880d30d5e1d141cd80bf0c322582069d25507c2505c18540bf82fe501caf5871f0b16034c1cd87450c32464c05f83e1037508e638f836b173a0b7c1cb411b8b16120c20a40fd8906162c23c89f9082a11e4241858b0002055407e810b06c60f8207ec8f906cd0306aac804f004e046c07e8f5d0a8a0dcc0608479047205a4000937105365e0c3509575042a0eaa11cc027009e188432b946d051a55d4350874b055d030601084830736195c06082af00020b72029c05302fe013c241858b02b2054411c812509e60d8c20ac2310af204421b1d3710df649543a58363047d08e6aac804f004e046c07e8f5d06e6167c0b4c483046205bc0884151aaaa12943154053800e05fc027858b02a2014c0b484c707260f620b4c36b04720a74453857122a240a4703915d02d20c821efc46f08e2452a145c44d051628ea14fc4c700e109ae2348e00834b001c5a9416f81ae0a7c2ba873c82270bac2c1856b001613440d28285082a09ac0b783df02262a84a05812b109a1f84306411389a2044a1efc4d1082a066458a41a58b060f7c00581a50b061d5423e41a5850a15ac0d2849108f906963a787130ad627b454e8b0513de5054165812b0962230c65f81a51aaa32dc5cd848c89231d3c1d182c503322892246c4db09b2134c64c88a08493199c379960c801b003412440d7801a035a0ddc00d03750a7e006829e849f00341274231801a08c20a9c00d02a504c6006813080e3003403841cd801a0732245c00d15f112260068872890b003497a42fd801a0bf2240c00d0ff511fe006852a88fb00342e6447b801a4aa220ac00d082911e6006943c88ef00347724051801a0142239c00d1cd90d7e006835e855f00341574465801a49d2231c00d2ec503d600680f488c3003497b445b801a4bc222cc00d16d9114600689ae889b003455a444b801a2a7a221c00d15a111060068aca887b0034517443b801a282221cc00d13b110de0068a268863003457f442d801a2f52214c00d1781109e0068bf0884700345834413801a3052208c00d1855103e0068b74881b00344f54409801a2b0a200c00d18810ffe0068ad687fb003451b43f3801a31221f7c00d15d90fb60068b3a87d7003460e43e9801a30921f1c00d16ad0f060068c1e877f)) (q (ReplayFast.packedGroup 6 0x505c00086fb229a1a2c3a581a50c2258c49e58023016a2cdc13380030af603a47344041808214fc03f868b04da0aba020c1e306d60bac9c5822702c233f42a2962b0d16077c027858b029a0024a0c83d92f061abc356892312e215645748b5f02d601042b88b528083410c8268f751dfa373c06a84470081078e0ef8331066a0cb42c581cf03c6056492a874b0c42079431582c083c745340a941698c5605a20efd14d0022054a0e8c36106de0d9420f842883831ffc23884691b8106de1f7874315dd059ea4b858b056d00de01b94a680d305e4034415f93022314672404b849a012a0acc3d3002105569058f770c450546013802b0b45046e30f86ff0a5a14a429f92fb0436174207ecd97054a2ed207cc5850a7a09b42c840df938227345ae89c681b70f5400840a783760c3c9d6408d84b61c7c46e82ad03f20b0a03dc2bb241d01d60918097150633f43f140638246074c2a1819d272602ac031403b8c9208140918097060259e405380632d4e01d4057803b03fe59d203ace79033500e632a80b30071019e32492d280c7048c26084c30b66018a032ce19124501861bb81b702bd01660e8830280a30f4421d404b878624ec90d402da6220f2425b401782da1ca406f4011a4fe25ac00380170df60d3c869858300220efc1e083bb07220e8422b80bd0de2108410386b500b20844412812706a248d416f820f0751004600b834f0b061bec869800724fe25ac016804b00a239e4008843300c1014600b86fb21a602a2008c0170df649fc025808d21a60d3c2c195690c22001c0be80110e4e586c02840118096005c1a785830df649fc046817d12d639e42198e51005a434cab486590022001c03280670b2a551c19940678c22132408d961b0696077c4da87a305ae09545878a68809700b400b86fb21a60d3c2c195690cb2001c93f896b2812019c025806502d6077c818404b92d649fc00380172ad20d3c37d90d30b0600b4a0486110cb2012c033872b0e4e0144455947500ea27b4573827115f62c0c210818f1d5901d6028947502d601d45188a151446063c210902280eb05ac1e280512042063ca3a40678c222c2c5158bdb00c20f1405e935d11563afc75d8eb708d22e82025c04b00ce2c2c5158bdb078a5dfa033c06502d640c42d68e5e80cb27b4573827115f6345c581404b8ad61c8c3958727009622ac030806513da2b9c1388afb1606007421086f1024e0162032c01d02d6049c0328a31142a288c21084570de212d413e902d06fe1892032c16d166d01865858c1314562f6c0338c2680970074093804b0d3a1a6c34b80511616304c5158bdb184e2e841288421123e09a2028c565141a2b6c0b68b868097012c5858a2b17b6309c5d08251078a5db42cc86fc809715945068adb170e2ecc1158b1c805b005c37d927f12d6222c06280c3004601d41a581e305ae541200bc96b24fe001c06d868b0023001c93f896b0022018400b802d0ce2491486985830dc25b9c2c5941923c2487c230804b02a2019402282490e4627b419189fe809727f45548601165d00b64b58011002e49fc00380da802f039c4b5871b0df6434ca01946d01fa251c03f84968023001c93f896b00c200b4338924521a655a42c1804b0dc215ac03d8d85002227b400b843907fa10f421b816b03d1005e00b8a1103fa284a00bc9fd00a2361435081fd0256108436e801680a328840fe8a28802336148f0921f05520044028815504a2056203dd1e10ad6487c15481670022014407c8a3d157a2b0403d8abe82cf27b44f189e113ce279420689d313d21adc25a845702d653443958626809700b486986e1248a160c3389569000e018493f896b02ce012c4f189e113ce279420689e90d6e159492b89de809725ac93f800700c200b433892452ad2160c86986e102ce487c6c281c1020622a400e83330e5639e421b84650866012a0e0c00700c225ac93f802d0ce24914ab4858321a61b840b391e10d5e487c0e0801d030e0ed4718964906e20ad20e0d559026e38c403992cc82cf47842b5921f055200440288251078a059c0aa8159817a4e9c75f87c70e56295a0aac3c502aa2f3c0ac82a10e5643820aac3c503fa04ac5ee8bd9042605520b3c2a901f2019455e40f9878a094405e93a71d7e39ac3e487c70e56211c3f7891705a25db45638acf033e1a749db405195ce014454c8a9b152e2a7435b856524ae2a52028c3cb0426416474181a7017a055457e401180a22b9c22584310022108a028c56b04a20f140288441081221c4221405180a2104c1f582c7085901461e2856b05b204ac0aa821300a210440b5821c805b487c0e0802d0039023e3958332805b001c030816715620d3c2c18e791ca21bec93f808d005a023c0e0834b05ae0b244b5843302ca15acab486210c220afc0ef8235073e086403a80f905fd08d690f82a9066608d44f68a151456288c1dd89d708ae221a11ac23515ce09c457d96a3160508d612883850fe61f2c9d38be717a22f6c1df86f10e460a0a0efca05078a2ba20e0c96b0382500c9fe41c192d6556463882be82cf001c93f896b062e036a030c01b21a6018208dc1810306319a07ec0970d5251b46b492670691037e25a96548153001c030c0a904ba01848da858712d6161433983bd140a2cdc44d80bd0cb2188430884570aea2dc417d859901fa) (ReplayFast.packedGroup 6 0x393c10c8a70805300a445340a98cea02a2006c167001909ce56c800c837706ec006407b80f60032033c0670019029e053800c807700ec0064005800a003210ac215001909c632b800c84db5b04006426bad7a003202fc05f001907be0f7800c84d31cc4006426797320032131c50b00190986433800c84af5c2c00642538bc20032128c2f9001909261fd800c818f031c00642458602003211fccc7001908e6bb2800c846f5b840064235ab160032117c55f001908aea02800c84434fa4006421da96a003210dd6f900190846b17800c841f495c0064207a9be00320f1c6150019073692a800c839719c400641138cde0032069c64900190346323800c8193190c00640c58572003205ec68300190226345800c80530c6c546800b053a122c38881cd26a20f74178874f0396078c04480d30052031499e8cc8805301c405e8eab071e098c9c186490051022648881131c9d00a605e8ebf001613440148e430112129cab54089817a3aac63980c9118a19b40b2818703120f1c48e95a11b1e2b6c0688475011234920f1c1cd07ba01a20e6c01104ba0f520e5c1e3123105ae1cf829e82771afc0b5412b853a15c40e68a5b06be28ec47488ed02764d441ac835b02562124426801110521e8454683bd0636094c9ce80bd083a55fc0e541cd853a15c4003800d09161b2c3468a6b2d82001c006829d0ae2122c365868d14d612d49a8875515660b2c9e28d5916e505b6245872b053a12d42b8816d0276211491a928b063505b62b8848b0e4a04e425a81a500322cfc4bb816d26a21d545218ab2834b122c1d389ad06ae0a2a0b6c48b0aca151c39c863d00220ef406d80a9296a0c6c1408a8d053a19b498680bd10c2217c58b881f105232e4250816d0916211c14e84b50cea151c388813b05da06943af8ab3119a0d543cb897a834b4a9c373870911262e9455694df0bb904ee52d813b147505b6245868d0e0a05ae3658a5a8273122c0e683a314e104de5aa93510eaa0f8a039c2e5063d00ae0ba93aa802f04dc09c8073052d0036015820701f20694107800d0ae20ecc1038011077a281459b8251002d038e2bf833a806f08ec01b4063876a018a046c3ad0119037e0c1829881930f4433540ad83ba16da050c571110d00de224842e801b003444d83b2801b0abc015800d006e0c5c0508583234e1bdc48288a516a62cdc5b38b70805700ac5a2400d801a00dc18b800a806f00dc056802b021e2d12056c037001b00ac5a080f9001900de5af80371562081c37d80a18b063314a534037806e00ac6068bf70b064dc45e48a1b180a15ec05e8421072657ec99e84331da100de015843f076500ae103816d02d602a4071803716162f2c41583930b0600ac9b8843315ce2bec210933d13da09c4768403781c605ac38d816d076600dc515882b0726160c8d3802b00464dc421980c514622854210857b23223b442b3872b141a455cbc381830d5a164484681bd034e3f8a01bc03702ca0e4c0b58b5e806f05ac5af80e300220ef40b684d1076620ac2c191a70056008c9b88433018a00dc0c980a110ea23cc06f80c9042202f453495f3076a07e447580ac84230ecc2b38ecb1db60fe42bd8be281432e1c5ae8bb2806f20ac01180c50b064dc40b6802b0866196c3ef825100220ef41d9845d2f0e00dc35c86592706037c31f83a5112a1fcc3e287cb043608440f281e704e60284243421b84a20ef415380bd166d038e054816b00220ef40b683b318262c0c1c9858302ca4dc43ef8a2318362f4433380bd0436159c58e845d006e08743f987cb28464db4071421d87662254b3289c6843705b4008816b1826160c0548b0314462f4405e93711836166412886671056008c062802b08660e4c0b283bd07661b243888ecf1db6125410d8211054e1f1c9c4872906d9086e0b680a916060ecc00883bd02d6304c1c981652666271c2c18a2317a202f49b8882b005610cc01180c51d9e306c2cc95f31d1229ec2e283a30e9221d42579787163905ae0b68b5301520ecc2b1854700220ef42b8820f02d608648d5854d10c2219493c8a05166e29644d5922904a2080c33683b50d36247c0e78039164908660b5822107460b342ff85fd070e4a04b0b416d82da081e1038b7c82db2de40b68ab104ae083e0548ae882db161c30f850107660c5c0ac8ae91256281459b925316be0fd4394816c840f2eec1d941ff8d860c120f1d417045d077e203832e82d3118c3a040e9939e03a20b0c6e30dda2d520a6d5470b2503a6371840081c30d5c165889302561f64658889e817f50e41714087810e2d9203fc6e70dea2aea029c3df04d501060e08052800301040a981d500fe0104000858b02c21764123853f089e013c933823703f209fc0b4407f8002058403f83b524cd01fe0a9804180820044136804f0e3600042c5807f048e0914adb874b0d421abc3568313173901fe136804f0002162c44c950319fa08dcb4486fb03f2495431580be8083000403f80e70082176203fc07f0d16060c1c9807d04da162c9b8800102c21514070823e80ff000444c8041876a540a000c041048a05841b980970002226422785410a7e05840ea8b930b16090415781530f2a157c8fb82312b86008c088927100061cf424283b68007000c2bf857b0ace0fa2000c041048a2264227853f02c207545c9938b0b16))) (q (q (ReplayFast.packedGroup 6 0x11e42de809c818b493c27b834d04ce13240cd40b7816e0314052914d04461e1c1c785bc818b02948a682230f0e11e205bc0b7014a02fa05bc20f243e02dc8b0818311aa24d406294cc816f02dc0c0818f204e456c79f8445029203bca2a853a816f083c05b84c9126a53340cd80c5812e4bf44a1838e816f05cc05b915b1f8a1a9479f40b78c0a02948a68787071d029606980bc813b2c6c11e835c8137405c75081b31f65024627b810b1635021e887826f1d350206098830680df04d40a54035829a00d40378195289a065c0088747043a072c38d820f011231c4072838f01ce024404b8025004603248fb8595037a314c46880b71c6e300c26f8b1b0a822bdc2ec831080df01bc03fd21f011101be0e5820f043a556401a80f711a201bc2ca80bd01a602042a0807e8103021c7ae82bc80ff047c091824508f20e3c07e406f849201fc07e806f08f101fe1c7806f824611ca02ec02906d61ec201ac595006a0534037819d043a03dc73c955f2a7a39440b280110e8e072c38d820f04a6022405e95b901e603ac99780c929d20bac04b8d8718a647dc083817d010201fc08484d101362c7404e805d025203142568831105e20043c080a51aee36f46e38dbf2a3e36ca062c32b028a3e0a04ecd871c8e027419580c503e61fe43c8409d8562391c0ed84ad106220bc3c687770f02045c82780a51b06069c6cd409b9b0e0334020813f0256069c6578d6d1b12360c2e38d9880ff025c0e580bd019256e4107839f01ee118400883bd043a1c6c3d986bb09fa0b2403f80cd008204ac0d38d6d08e6365203fcadb16362c740f88383096201fc3f987f110fa228436481d080df00d40a680110e8e03dc0e5871b031223ec04b820f04a603cc0444035829a03dc72881850022061c472809d04c239e438d81cb0136032462980d301f62f346c3821d2a7a557c723815d0e8e02248fb95b91a2653a401a8545024a04240ad84350f6601bc3b480cd1a364aaa01acd131b0e391c1de84d1024613b42798b9d08f201bc3d8815303e600d47be907520e60334184415388f201dc73a414d8182036a0a5c14b029a136c7ef903b03663b2a0a6cfdd1d9206cc81c414b9c5e3bb40d98ef6826b235426e8ef11c6606cc77d412d86d600a419e41219f6a3a8c0d9901881ef0884008801b01ed03ce075838f193d03ae4a189490339039e0ca8c712c8901be090822d00dd031676b82792125012619394170091030637d81cc812b3d14127408d82f60f6c1c7847903de3aaa043c0e701d501ee387843a80e73a9c89181b9203901260ee804880bf15ac0f581c5038638fa023c01102950066996828703323d9a002c0192be20ec412d80050152576c0604005803257c40ba96ff04b60ec49018bab0e3e001c00280a70f9e212c0c0817f011a08c407985790b120f9c08840198762096c00c800701a609743488047039e074c06b8231026a11541fb816502ea4bac0c0817f0432031410a8073296e0ef402f807b04f64d1427b858d05c20f942b58127049e09a40e3826504ea19643ce879b105248d424d854f08de159414783f280f7001c1d8825b008e09741fb8181042a034c34881cf003208c40b2821925d6031403994b7077a017c0fd80d7048212cc2b081c1010d017e06b820b049e05bc02f8275048207249cb87cc80e7001c023825d0762074c1fb821904b6060410a80d325d603140ba8135003208c401496b7021601cc2019462808f011c03d869104ba025203dc00704b60ec403d80c3008e1a4412e801902a60c5c16f94b701ae08c4120820926960ef422a85610966070409681ab029a16520d5c19d1c3206ac0f7c275049d06ae7588e331cfa0bdc52f412d82ca035c2b58257030a093c2c482750a0239cc71986db1d2a04fc09687992565054e003825b076201ec06180470ad61a4412e801901ae08c4120802906d615843e691131a5a3a94835885f034e3edc9a88ac917360d7c1778f32829b2eacb10827b0111011e12d83b1000e01ec38f80c3008e4d2c0d586a905be14842c84047800e096c1d8807b0186006412e82310d22035c2c8815303de09ec120814d008d054e1d8800702ea00640a98e190fa209ee2a085430489054e0a9825d800e034c0e580bc8433034c97580c51131070616f934b02ca15dc67491d1000e069416f93f7077a273c3aa806716e5069621d88cf05c506662a18541000e09140444171812e0bcc290401da89a061400e416791523cbc0b3416d803602a40e64167a99e3df209ccfad202606cc74d412b8fca04ac0d38ec708e23b52095c1c11fcd03e62c183da81830c3c0dd409f8056536404f82e7080d027e326845f29b20e5c0b88406805300a4245813901f24d44564875506be2acc1e7809f0e56069418d976b118248d436b816507ed027e07c935109161d5455983cf159204e42a3809f02760c6c22b976b118a23043b5812b0462030400c9417151a09d41ee89ad18e61972095c63d117903e609580f9013d04e6095809f01f204e49a88ac9036e1fdc334831a813f001c04f821d02ce04ac4534167813e09740b6891109160dd472782190051027e488848b26a21d5404f8167036e0664453800b0539027e24593511222027c3ee8028813f122c9a8875515660d7c488839f0e56027c26388a682db29c4727412b82da04aa0b3c9110916) (ReplayFast.packedGroup 6 0x443203ac565022101c6038830680af001c044403b800e029a01cc007040d008ea26818902cd006600380190456021a00cc019000e008c0e9808100ce018c0028007076a025c091803b015201f403a8a83043e015a011c019004600e4239406381ae15840854039800a0ed401c4023800a001c1da80630b2a150401d4019824a4e0c0118087000615ac02096ff076a042c08c81090ace03c422980a9021e0c5400c8c7307c6026c171843b0dce038c236815e824b0664a4b4121801e159407d400980c60ed400480b3081600ea024c4890135006e00d8048802f006c00b411f803607ba06ec01b01b9023600d808c8237006c09b4119803606da08bc01b02dd044600d8b64814f006c053410180360402087c01b04e9035e00d80d68217006c12041098036093a083c01b040103f600d88d881f7006c23e40f9803629fa07bc01b159103ce00d83cc81e3006c23d400f8036003a077c01b1e4503b600d828481d7006c0bd40e180364d4206dc01b01e1033e00d8578819b006c22d40c980362dda060c01b141502de00d83dc815b006c1ec40a980360f6a052c01b1701028600d8588813b006c5ac409b80360ee204cc01b14bd025600d89b080f7006c5b7406180362d2a00ec01b00f500460d7818300c10006003824702c603940268211089e00041c08095048e03940268097045e570c0dd837105ae0044189811902660f6c00e4095a6360222049c405060d02462bb8306811715ac2b78003060d021e003808700222caa043c7390461021699e8479010a1c6406e86190c420262042c4790152004203bd06b224206a47db406f93aa10ec1d3898280bb49ac00a404987ae0122029c5932a8e1652005d56b001501062c08002806f00340054023800e002e005800500460096adf80888047002c01184c70006162c2c08583006e094c1188241031a5674a0b8024806f4dccb11855c8017008c00580030b02160c0448253243e0f6c2ae959d02f60da427486a7046a08c40f7834714cd002e00185830482002c0c580030b02556401180370b16160c0c68053006e06dc12782310e2e114c020856700ba11a4237846d18b23724709837d06f6134c26c847f02c230d202eca650ace114c38b84d309b2135c23f90371ab638440b0866906fa0dec23a94ae8083010402e83db042d0176020805d2076022ca0b8eca80bb11ac1ed81b480a708c40a18053204e456c7028085229d014e02984d72295002e0018023006e162c2c183db001500deb1695370ab900960a5806f08d2135c26f8f56804705e4001817f0b16160c011824101f2002a011c0030b024d74001817f29aa162c2c180f902f60254120824f03de095426d8ebc801705ec12f40038e3a164c31581d32bf6008c013805d010e000c280800b03ea131437f810f0fda494c903831700e20494012832f0c2e060c0c0815102aa16e40fb889906e614fc04881771636050c01b80768007021c02e801b0b2618ac011948d004e57eca6680930326000c1ed817b015a05fc12f8240800757ec04380930326001c00d85930c56008ca46955f04a6156c0c0824f0462000c1204093800e094c9934087800e164c135818129a5020616d83b501a607e4491825880bb001c0bc82530ab500d671880888007000c0884025a4a618ac262811b0015006e0038010802f4d4455987550899004601a8159003606ec014816d043a0dac00b807f05d206ec0ac801102da15ac1de821d01ee04b40b2838d00ba1cac22683e305c60de40f48306802f41ac0128ea5267a005c80d819f1f6d00960d081a7203649047db401b802200d40b68159043a03dc0e59419282e162c107826304e20204012802906d6006c7998fb7226a44ec02780ed088a0604048935d012644c42688ef2804b0ebc186401b81ee087401a81d5002205b42c581590396083c131800504e20204a0b94190ad6006c1de871b00520dac012816503060604048935d01261344043809b0e562d54adc82d8810f04f47948def010e3eb204dc72b060e0f8c1bc81e90515024e19795370bed00961b58005077a026c19780930142066c09c80b50e56009420b8f2d1682027419f833906a61c5425a86e701c102860c7838b0d7654dc048cf2d0121026e090809b088a15a413884d1249e13dc1cd935d031e391c56680891d520af43838227252a033c06a8d8c810305b42c5941702b250640e9801b0e3606340bf9349073600a41b586a90d72048409c88d309ea4d74adc804f0e560b8c3838480809f3edc75281b3203500d610e8011039600d40e980b72ab2013c0c5818d02fe02041ea82910192031409180a508f10206136821d01ee020458e83e30aca2d32040c0b7006a062c0668123043a013c0c6955900220f5400883bd01ee072c06082630102118409d80a116c22c7c5718b5b13fe2e3c52986e70286243416693e50b2e140c8ea40a18aca2c6456d80a11495033607b821b08e5032610e804f2ab203dc0e5871b0df60a44131832f0ea6234c3d983e70192022c7658ed5010a3652045c08b03663f9c6e183211fbd032681d8dcd1cbe128c82040c59f8a409c0d98eb0816f00d40ea821d002203dc0e5871b011205342c5874704c6036c10780b709a202f4069914d04460af43c3807d071e11e420c8176816f083c0ea80b7014a453491c8223057a1e1c03e838f018a)) (q (ReplayFast.packedGroup 6 0x2aa457080db16a900b6008800b0076003c070801d0eaa2acc0fe8aea8053002c008803b001e038400e939b0fba03f200ec011003a4e6c1a2800b01360b8c3718307010e4cdc21d401d87c6026c045808700160c1c22a82e30dc60044066802d023200141d78451005e19044af843a8017002c04380110cf6010408c8109003a026c1f182fd0cd24fac46288c10fde5accb9c845101ea0064021401d810e042422980110cf6046438b80410c7a00740b083c90cd21d5419488c10ed65bcc549824d021604944d6401d810e18f40848453002219ec08c8717000615ac02080e1014a0274373801d021617bca4b81250192040429780950b32199412697390efa1fcc424927b0a1a144424e869d037e0e2200ec007013a004404b8567152612c445c88b7257a20f4a598b8900f60fc4117401180160d7c04c400b80160044395800700160bac0b5809b0052007422882e3060e01bc12586e30aee505446287cb01120aa49d383ec803b0074022402980a2026a00ec00b0746026c166837505d601c417186e3003a0fb42b982b28017002c023802900060044043803d00ea026a01ec0870052000c008803d0aca035a01ec02900060244003800b007a00fa022c005023100a6005804700520114052404781660082022c007013608fc0088005010e159c07580a90186042c08f81991d7a1c1c7614029800e002c2b58029007f019c00580050232281c16286eb16e500f6005800502321b8c06740298dc6002c2b5800502321d54067401581d602a42e1400b80220bac005838f002a008404380eb015237fc23791428043001c10d401585d6002ca26808c8017001c02b80150082131c0bc800b01ca063c15e82530b2a55ac7ae400b800e5924175826b04a603fc0058194802b001c02b802100520114130801101ae021c2b2809b008a15dc01f8007002a09c4175964924ce0b7c0ea81e1044648e40f28237007a06340bf839a807b0ef40e78087002a34ac2c59345007a049c08f879f01d10116003801505be09c401f818f04ed00fe2ca810f0b2500a600382528043001c00880210c3e083c2394021800e0bac02b80112c92499c00a82df04e2008404380d108be083c13081290cb2044c051834724720ef40f28109023e035c08b810b08ae158c07488c51052127423b82c3172a1dbc09781de8043018c008c0070112001c0088021005200fc0ea8045057a090c023806d02fe0152023c021031a0044014803f03aa0af412180c3023e04547194045804200fc175838f08f2010e07580a9228d00fe0ea8005005603ac0618031823e3afa010c021002200a400a82eb243e164401880450e3e0014b248523008641ac84c9095200239cc11d814f0e1a06e401f907d12aa24cc02380bb0172285a021c0210b220044175921f0062011400280152c92148c38f802900923a9476e8e5f1db239c411d870d03463afc1a089551d1224cc021804701b23b52023c0070892011a024c0070022005401f81ad0342032c80d904b2062411c11d814f0e1a11244aa8933008f509c94a85a709a20cba022c045005603ac818907d03423afa022c38f08f23ac481381a120f100c6029801080430044010851d0b250086008961d020a0084013815727fa556401482eb18e20b4c07395cb0162471c2aa829701420162014c2eb2d690046175801100ae00a41c085948053074c9334011800e01fc00882eb066600a40158031071e11e4b12403191a2059419983bd035e15ac17582a302f2024c175806f05da00c404d81a505c61b8c44b8be501060f8c29e810a80630e9c46b8094805700140544011800e015c138802b008a00440184045800e015c015825304e2162c1148d9d0062060c0c6818f009e23547378d9f04c2051c18c8be50a32002c06a958f0a020282018c007002a0bac036817f0316031410a95e708f100ae00380150446001403380a9046500a6212906a802b0bac05b8073000a00c4015804700920114233802906d6016ca1d80b502560aac00a405b80520dac0a0801500ee02142378dee808b001c024846700e602dc0188069000a017c175836b03aa016c0448271247207841cc80170d5205fc02280a1271e11ca024c00700e602dc01894d9010e075c13080490302015613880dc8093001c043803100e602dca6c81d704c20014175809f041a00a41b58049221a0154042818503b101260038073000a0bac05b803129b2021c04f820d008e00a41b580f300920e9c88b90a920ca111c54481ed01b212b42f68aad1062204c2f885bf044a433c10987550181011e01880b700e60014175802906d6447488780f3074e0122018c0b7008e01cc00280b705d600a41b59121223a01f4003911d224a111c043805d016206440c78f2b20ce00c40a280d9095a20c45f590d12472022202ec00701a2094445f933d2c92060c02e407d88ce11bc6f8943b0312063c0ec4073816e0bac014836b01da01cc23c807c80e70bac014836b016e03b4890800701a6447412980bd26de044c084808708de11a46f89119289a482c247405f816e001c04482eb243e00a41b5807300520dac096833700bd04b67539123037e06b47dc8bff20d901ce001811700e504aea2681d88253001c0588260821f14f405040e9813603a40b440e3896a152a067c2c50875029e050858c8103033c346407d871e) (q (ReplayFast.packedGroup 5 0x26003800b010e11540008003002206ec2c980bf0ad607fa002c0090003001c0058011000a006400b80010b2a00dc0bf802b01d6035cb7481188003001c00880170246043400c80d30002002c0438003073e14bc92d80bd0216004c0f3806b001d005e001839f0002004400c800503360674a6a802b01d600c2007c07b0b761162000c00701120044001839f001e258c00b80af11be013405582d70016019470c859519ce14fc00040178022000c1cf800f12c60b5c0058057052a56fc192400f8022038401d80fb0e86004401d801d001e038407b80fb0016021c090801f02364e6c07e84b310c6005a00fc00b010e11543aa856f01c62bac3b688c719ca281a00ec007002200ec07d800b00060e7c0208037289a02b4081808e8017000c008800b01c200ec07d802101662e42005c0070436001c0088003073e258c16b80b30162002402682950111002600380248007001c005821b000e0024001800b002202c40c48181030a06ec2ca80fb04220072004c00301360fb43348009060e0b8c3718011001a1fdc1f7400d800e09c49a44009800e000c0058011012e19ec13583ef07da513405480f10876007cba54003800e002c0088009001a009c06b810b0cf60104001826b289a02a40118c230b16062c02180eb0361008e0c080530045009e00380090016034401381892d761d34088402780220ebc04b80a901ae007e003871d008209ac8e38191031e1ab436881bd0b29007614984fa801b001c0058011018e4c7c04b822b003a510c06b80270e3a19ec006800304d6498403c888d0152008a00ec011075e007400f800e803b001c135818924c1002600e80110a8e002c08c802901c203dc00b82cf078600b407e8009273603bc07c804b023500b63648563085500a6003801105ae002c00e81190a8e042400f810b0aea2c0431f80290a5e165410781cf2cca080c4c14029800e115c2ba91b110be20f425985630d921724270810d07e200d42418273016602c415e8238803f001c16b939b0246029c01a85430a8201341298128803b001c00885470e3e00ec1d781bb282e041c08f8eb11d66158c085864b0141002e003801100520b5c005800503760754138934901be0af402b400b8016035c00e801f0d7e00b428080870016020200fc02d010e007431e8011001602945b08aeb0ade2f1c62b930d0d8e2dac0858861040a00e44d6801f16e500b6043801d0c7a002c008802d014a2d545b0939b168e318459c402d8232002c01680d7003a1afc043863d001600449cd823d0e5a22c442d802f2d960182017c7550039007e126801e805b00743aa809c8053004401d8029005a) (ReplayFast.packedGroup 2 0x402b800b00060e7c00880050012001c2ca914d02fe003400a80be800f0044001839f0016015c0008005000e00261a18899193d001e003852f000a000402b800b00060e7c008810d024604740858545008211cc06b8009229a162c0bf803303c6003467381710035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31667 : (runProg 6 (evenMask 217) (s31667,get4 s31667 0) p31667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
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
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h104 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31667 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z7303 u110 110),(R u1 Z8 1)⟩,⟨Z903,(R (R (R Z5241 u32 32) u87 87) u96 96),Z903,Z903⟩,⟨Z1738,Z5775,Z1738,Z1738⟩,⟨(R u53 Z2726 53),Z6840,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,Z3793,(R Z7459 u116 116),Z175⟩,⟨Z1116,Z5404,Z1116,Z1116⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6086 u110 110),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u64 Z2879 64),Z6960,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4372 u32 32) u96 96),(R Z7673 u104 104),(R u65 Z424 65)⟩,⟨Z1317,(R Z5548 u124 124),Z1317,Z1317⟩,⟨Z2189,(R Z6378 u104 104),Z2189,Z2189⟩,⟨(R u64 Z3057 64),Z7070,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z5057 u87 87),(R Z7801 u116 116),(R u78 Z680 78)⟩,⟨Z1469,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1469,Z1469⟩,⟨(R u112 Z2428 112),(R Z6702 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3373,Z7194,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,Z7353,(R u65 Z28 65)⟩,⟨Z967,(R Z5280 u87 87),Z967,Z967⟩,⟨Z1782,Z5813,Z1782,Z1782⟩,⟨(R u117 Z2745 117),(R Z6876 u116 116),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,Z3837,(R Z7499 u116 116),Z228⟩,⟨Z1151,Z5430,Z1151,Z1151⟩,⟨Z2034,Z6150,Z2034,Z2034⟩,⟨(R u121 Z2930 121),(R Z6986 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z482,(R (R Z4440 u32 32) u96 96),(R Z7701 u110 110),Z482⟩,⟨Z1358,(R (R Z5592 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2225,Z6493,Z2225,Z2225⟩,⟨Z3158,(R Z7112 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5117 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1505,Z5683,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6736,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3467,Z7230,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,(R (R Z7384 u104 104) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),(R Z5866 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),Z6907,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3882,(R Z7554 u104 104),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1231 u87 87),(R (R Z5461 u103 103) u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2117 121),(R Z6226 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2948 57),Z7006,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4464 u32 32) u96 96),(R Z7730 u116 116),(R u4 Z554 4)⟩,⟨Z1384,(R (R Z5609 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u112 Z2279 112),(R Z6546 u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3237,(R Z7135 u116 116),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z723 15),(R Z5144 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1565 15),(R Z5705 u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2622,(R Z6758 u104 104),Z2622,Z2622⟩,⟨Z3527,(R Z7251 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R Z7428 u104 104),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z5359,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z6030,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),Z6929,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4220 u87 87),(R Z7601 u110 110),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),(R (R Z5512 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z6306,Z2157,Z2157⟩,⟨Z2999,Z7037,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),Z4600,(R Z7759 u110 110),(R u68 Z590 68)⟩,⟨(R Z1419 u32 32),(R (R (R Z5629 u32 32) u96 96) u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2353,(R Z6614 u110 110),Z2353,Z2353⟩,⟨Z3317,(R Z7167 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5211 u87 87) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5731 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,Z6803,Z2672,Z2672⟩,⟨Z3579,(R Z7272 u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,Z7332,(R u1 Z13 1)⟩,⟨Z913,(R (R (R Z5245 u32 32) u87 87) u96 96),Z913,Z913⟩,⟨Z1746,(R Z5783 u124 124),Z1746,Z1746⟩,⟨(R u53 Z2731 53),(R Z6846 u116 116),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3799,(R Z7466 u116 116),(R u1 Z182 1)⟩,⟨Z1120,(R Z5409 u124 124),Z1120,Z1120⟩,⟨(R Z1975 u110 110),Z6106,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6967 u110 110),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4406,(R (R Z7683 u110 110) u116 116),(R u65 Z431 65)⟩,⟨Z1330,Z5558,Z1330,Z1330⟩,⟨Z2198,Z6409,Z2198,Z2198⟩,⟨(R u64 Z3070 64),(R Z7080 u116 116),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5075 u32 32) u96 96),(R Z7812 u110 110),(R u78 Z686 78)⟩,⟨Z1473,(R (R Z5660 u103 103) u124 124),Z1473,Z1473⟩,⟨(R (R Z2453 u79 79) u103 103),Z6717,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3412,(R Z7200 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z7359,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z5287 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,(R Z5829 u124 124),Z1805,Z1805⟩,⟨(R u117 Z2751 117),Z6886,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3858,Z7512,(R Z254 u14 14)⟩,⟨Z1182,(R (R Z5434 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2053,Z6170,Z2053,Z2053⟩,⟨(R u121 Z2934 121),(R Z6990 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4452 u32 32) u96 96),Z7707,(R u15 Z500 15)⟩,⟨Z1366,(R (R Z5596 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2238,(R Z6510 u104 104),Z2238,Z2238⟩,⟨(R u64 Z3173 64),Z7118,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5122 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5693,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2573,(R Z6744 u110 110),Z2573,Z2573⟩,⟨Z3475,Z7235,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,(R Z7392 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z5339,Z1023,Z1023⟩,⟨(R u4 Z1838 4),(R Z5872 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2783 117),(R Z6911 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,Z7567,(R u4 Z335 4)⟩,⟨Z1235,(R Z5478 u124 124),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6246,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),Z7011,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4480,Z7738,(R u4 Z561 4)⟩,⟨Z1389,(R (R Z5615 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2299,(R Z6554 u110 110),Z2299,Z2299⟩,⟨Z3257,Z7140,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z729 15),(R Z5169 u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u15 Z1569 15),(R Z5713 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2635,Z6771,Z2635,Z2635⟩,⟨Z3539,(R Z7255 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3749,(R Z7438 u104 104),(R u68 Z163 68)⟩,⟨Z1087,(R Z5369 u103 103),Z1087,Z1087⟩,⟨Z1935,Z6046,Z1935,Z1935⟩,⟨(R u53 Z2820 53),Z6936,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4261 u32 32) u96 96),Z7633,(R Z384 u104 104)⟩,⟨Z1282,(R (R Z5517 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2162,Z6318,Z2162,Z2162⟩,⟨(R u57 Z3003 57),Z7043,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4632,(R Z7766 u116 116),(R u15 Z614 15)⟩,⟨(R Z1441 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6634,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3325,Z7177,Z3325,Z3325⟩⟩,⟨⟨Z877,(R (R Z5219 u87 87) u124 124),Z877,Z877⟩,⟨(R u65 Z1698 65),(R Z5745 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,Z6824,Z2679,Z2679⟩,⟨Z3586,(R Z7280 u104 104),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7341 u116 116),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5259 u87 87) u103 103),Z917,Z917⟩,⟨Z1760,Z5788,Z1760,Z1760⟩,⟨(R u117 Z2737 117),(R Z6857 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3805,(R (R Z7475 u104 104) u110 110),(R u65 Z207 65)⟩,⟨Z1125,Z5417,Z1125,Z1125⟩,⟨Z1985,Z6122,Z1985,Z1985⟩,⟨(R u57 Z2917 57),(R Z6976 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4423 u32 32) u96 96),Z7692,(R Z461 u14 14)⟩,⟨Z1338,Z5582,Z1338,Z1338⟩,⟨Z2214,(R Z6442 u116 116),Z2214,Z2214⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7087,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5089 u32 32) u96 96),(R Z7827 u110 110),(R u78 Z695 78)⟩,⟨Z1485,Z5668,Z1485,Z1485⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z6724,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,⟨Z3418,(R Z7213 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R Z7366 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5303 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1816 u103 103),(R Z5835 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2755 53),(R Z6895 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3873,(R Z7520 u116 116),(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),(R (R Z5439 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),Z6189,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),(R Z6997 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4456 u32 32) u96 96),(R Z7714 u110 110),(R Z540 u79 79)⟩,⟨Z1372,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1372,Z1372⟩,⟨Z2245,(R Z6528 u116 116),Z2245,Z2245⟩,⟨(R Z3206 u128 128),Z7123,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z5126 u32 32) u96 96),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u78 Z1534 78),Z5697,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2585,Z6750,Z2585,Z2585⟩,⟨Z3491,Z7240,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3726,(R Z7405 u104 104),(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),(R (R Z5343 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,⟨(R u117 Z2787 117),Z6917,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4138 u32 32) u96 96),Z7579,(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),Z5486,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2136,Z6262,Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z7019,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4509,Z7745,(R u68 Z574 68)⟩,⟨Z1393,(R (R Z5620 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2320,(R Z6562 u116 116),Z2320,Z2320⟩,⟨(R Z3261 u128 128),(R Z7146 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5192,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u15 Z1573 15),(R Z5721 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2661 u116 116),Z6781,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3550,Z7260,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,Z7444,(R u68 Z167 68)⟩,⟨Z1098,Z5374,Z1098,Z1098⟩,⟨Z1942,Z6062,Z1942,Z1942⟩,⟨(R u117 Z2834 117),Z6941,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4272 u103 103),(R Z7646 u104 104),(R u1 Z396 1)⟩,⟨Z1299,(R Z5529 u124 124),Z1299,Z1299⟩,⟨Z2177,(R Z6334 u110 110),Z2177,Z2177⟩,⟨(R u57 Z3013 57),(R Z7049 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4694,(R (R Z7783 u104 104) u110 110),(R u78 Z631 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5643 u32 32) u96 96),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u15 Z2414 15),(R Z6654 u104 104),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3341,(R Z7182 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z888,(R Z5227 u87 87),Z888,Z888⟩,⟨Z1712,(R (R Z5750 u103 103) u124 124),Z1712,Z1712⟩,⟨Z2689,Z6830,Z2689,Z2689⟩,⟨Z3593,(R (R Z7288 u110 110) u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7348,(R u65 Z24 65)⟩,⟨Z942,(R (R Z5266 u87 87) u103 103),Z942,Z942⟩,⟨Z1764,Z5803,Z1764,Z1764⟩,⟨(R u117 Z2741 117),(R Z6865 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R (R Z7484 u110 110) u116 116),(R u65 Z214 65)⟩,⟨Z1134,Z5422,Z1134,Z1134⟩,⟨Z1998,Z6133,Z1998,Z1998⟩,⟨(R u57 Z2926 57),(R Z6980 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4430 u32 32) u96 96),Z7697,(R u78 Z472 78)⟩,⟨Z1346,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1346,Z1346⟩,⟨Z2220,Z6462,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7105 u116 116),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5105,(R (R (R Z7838 u104 104) u110 110) u116 116),(R (R u78 Z702 78) u110 110)⟩,⟨Z1497,Z5676,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6729 u116 116),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R Z7221 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3707,Z7372,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R Z5312 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z5855,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),Z6903,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3877,(R Z7537 u116 116),(R u15 Z289 15)⟩,⟨Z1221,Z5449,Z1221,Z1221⟩,⟨(R u57 Z2100 57),Z6202,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2944 121),Z7002,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4460 u32 32) u96 96) u124 124),(R (R Z7721 u104 104) u116 116),(R Z545 u79 79)⟩,⟨Z1377,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1377,Z1377⟩,⟨(R Z2267 u48 48),Z6538,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3211,Z7129,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z719 15),Z5137,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u78 Z1546 78),Z5701,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2609 u116 116),Z6754,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3500,Z7245,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3732,Z7414,(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R (R Z5348 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),Z5997,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,Z6923,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z352 4),(R Z4200 u87 87),(R Z7586 u116 116),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z5508,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2148,(R Z6286 u116 116),Z2148,Z2148⟩,⟨(R u121 Z2980 121),(R Z7027 u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4536 u103 103),(R Z7754 u104 104),(R u68 Z583 68)⟩,⟨Z1403,(R (R Z5624 u32 32) u96 96),Z1403,Z1403⟩,⟨(R Z2344 u110 110),Z6602,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u64 Z3269 64),(R (R Z7159 u104 104) u110 110),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5206 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5727 u103 103),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2668,(R Z6789 u110 110),Z2668,Z2668⟩,⟨Z3574,Z7265,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3786,(R Z7449 u110 110),(R u68 Z171 68)⟩,⟨Z1107,Z5381,Z1107,Z1107⟩,⟨Z1948,Z6074,Z1948,Z1948⟩,⟨(R u64 Z2868 64),Z6948,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4318 u32 32) u96 96),(R Z7665 u116 116),(R u65 Z415 65)⟩,⟨Z1308,(R Z5536 u103 103),Z1308,Z1308⟩,⟨(R Z2185 u110 110),Z6358,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3037 121),(R Z7062 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4711 u124 124),(R Z7791 u110 110),(R u78 Z635 78)⟩,⟨Z1452,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1452,Z1452⟩,⟨Z2418,(R (R Z6666 u104 104) u116 116),Z2418,Z2418⟩,⟨Z3355,Z7190,Z3355,Z3355⟩⟩,⟨⟨Z895,(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103),Z895,Z895⟩,⟨Z1729,(R Z5758 u124 124),Z1729,Z1729⟩,⟨(R u53 Z2722 53),(R Z6835 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3601,Z7297,Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7304,(R u1 Z9 1)⟩,⟨Z905,(R (R (R Z5242 u32 32) u87 87) u96 96),Z905,Z905⟩,⟨Z1741,(R Z5776 u124 124),Z1741,Z1741⟩,⟨(R u53 Z2727 53),Z6843,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3794,Z7461,(R u1 Z176 1)⟩,⟨Z1117,(R Z5405 u124 124),Z1117,Z1117⟩,⟨(R (R Z1972 u104 104) u110 110),Z6090,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z6962,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4376,(R (R Z7674 u104 104) u110 110),(R u65 Z427 65)⟩,⟨Z1322,Z5555,Z1322,Z1322⟩,⟨Z2193,(R Z6386 u110 110),Z2193,Z2193⟩,⟨Z3061,Z7071,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5060 u32 32) u87 87) u96 96),(R Z7803 u104 104),(R u78 Z681 78)⟩,⟨Z1470,(R (R Z5652 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u112 Z2430 112),Z6713,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,(R Z7196 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,Z7355,(R u65 Z29 65)⟩,⟨(R Z968 u87 87),(R Z5281 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1787,(R Z5815 u124 124),Z1787,Z1787⟩,⟨(R u117 Z2747 117),(R Z6878 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3839,Z7501,(R Z249 u14 14)⟩,⟨Z1153,(R (R Z5431 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2042,(R Z6154 u110 110),Z2042,Z2042⟩,⟨(R u121 Z2931 121),Z6987,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4446 u32 32) u96 96),Z7702,(R u78 Z485 78)⟩,⟨Z1359,(R (R Z5593 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2228,Z6494,Z2228,Z2228⟩,⟨(R u64 Z3170 64),Z7113,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5118 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1507,(R Z5684 u124 124),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6737,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R Z7232 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,(R Z7385 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5329 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z5868,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2780 117),Z6908,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3883,(R (R Z7555 u104 104) u116 116),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5462 u103 103),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 Z2119 121),Z6234,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2949 57),(R Z7007 u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4466 u32 32) u96 96),(R Z7735 u104 104),(R u4 Z555 4)⟩,⟨Z1386,(R (R Z5611 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u112 Z2281 112),Z6549,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3254,Z7137,Z3254,Z3254⟩⟩,⟨⟨(R u15 Z724 15),Z5148,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1566,(R Z5706 u124 124),Z1566,Z1566⟩,⟨Z2623,(R Z6760 u110 110),Z2623,Z2623⟩,⟨Z3530,Z7252,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3739,(R Z7432 u116 116),(R u68 Z160 68)⟩,⟨Z1076,Z5362,Z1076,Z1076⟩,⟨(R u117 Z1917 117),Z6034,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R Z6930 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4236 u87 87),(R Z7606 u104 104),(R u68 Z371 68)⟩,⟨(R u121 Z1277 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2158,Z6309,Z2158,Z2158⟩,⟨(R u57 Z3000 57),Z7038,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4606,Z7760,(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),(R (R Z5630 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2354,Z6618,Z2354,Z2354⟩,⟨Z3319,(R (R Z7168 u110 110) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),(R Z5213 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5739 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,(R Z6804 u116 116),Z2673,Z2673⟩,⟨Z3582,Z7275,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,Z7334,(R u1 Z14 1)⟩,⟨Z914,(R (R (R Z5246 u32 32) u87 87) u96 96),Z914,Z914⟩,⟨Z1749,Z5784,Z1749,Z1749⟩,⟨(R u53 Z2732 53),(R Z6852 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3800,(R Z7468 u104 104),(R u1 Z186 1)⟩,⟨Z1121,Z5410,Z1121,Z1121⟩,⟨(R (R Z1976 u104 104) u110 110),Z6110,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R Z2910 u104 104) u116 116) u128 128),Z6968,(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R (R Z2910 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z436,(R Z4412 u124 124),(R Z7685 u116 116),Z436⟩,⟨Z1335,Z5562,Z1335,Z1335⟩,⟨Z2207,Z6418,Z2207,Z2207⟩,⟨(R u64 Z3071 64),Z7083,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u78 Z689 78),Z5076,(R (R Z7813 u110 110) u116 116),(R u78 Z689 78)⟩,⟨Z1474,(R Z5661 u103 103),Z1474,Z1474⟩,⟨(R u112 Z2487 112),Z6719,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3413,Z7204,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,(R Z7360 u116 116),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z5288 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1813 u103 103),Z5830,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2752 117),Z6889,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3861,Z7513,(R u78 Z262 78)⟩,⟨Z1186,(R (R Z5435 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2055 u48 48),Z6174,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2936 121),Z6992,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4453 u32 32) u96 96),(R Z7708 u110 110),(R u15 Z512 15)⟩,⟨Z1367,(R (R Z5597 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2239,Z6514,Z2239,Z2239⟩,⟨(R u64 Z3174 64),Z7119,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5123 u32 32) u96 96),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5694,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2576,Z6745,Z2576,Z2576⟩,⟨Z3477,(R Z7236 u116 116),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R (R Z7393 u110 110) u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5340 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z5914,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),(R Z6913 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3888,(R Z7572 u104 104),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),Z5479,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6250,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),(R Z7012 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4496,(R Z7742 u104 104),(R u4 Z563 4)⟩,⟨Z1390,(R (R Z5616 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2316,Z6557,Z2316,Z2316⟩,⟨(R Z3258 u128 128),(R Z7141 u110 110),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z730 15),Z5179,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u15 Z1570 15),(R (R Z5714 u103 103) u124 124),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2639,(R Z6773 u104 104),Z2639,Z2639⟩,⟨Z3540,Z7257,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R Z7440 u110 110),(R u68 Z164 68)⟩,⟨Z1088,(R Z5371 u103 103),Z1088,Z1088⟩,⟨Z1937,Z6054,Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z6937,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z387,(R (R Z4262 u32 32) u96 96),Z7635,Z387⟩,⟨Z1288,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1288,Z1288⟩,⟨Z2164,Z6322,Z2164,Z2164⟩,⟨(R u57 Z3010 57),Z7044,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4634,Z7771,(R u15 Z615 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5640 u32 32) u96 96) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2401,(R Z6638 u110 110),Z2401,Z2401⟩,⟨Z3331,Z7178,Z3331,Z3331⟩⟩,⟨⟨Z879,(R Z5220 u87 87),Z879,Z879⟩,⟨(R u65 Z1700 65),(R (R Z5747 u103 103) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R Z6825 u110 110),Z2681,Z2681⟩,⟨Z3587,(R (R Z7281 u104 104) u116 116),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7343,(R u65 Z21 65)⟩,⟨Z935,(R (R Z5260 u87 87) u103 103),Z935,Z935⟩,⟨Z1761,Z5792,Z1761,Z1761⟩,⟨(R u117 Z2738 117),Z6858,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3806,(R (R Z7477 u104 104) u116 116),(R u65 Z208 65)⟩,⟨Z1126,(R (R Z5418 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1986,Z6126,Z1986,Z1986⟩,⟨(R u57 Z2920 57),Z6977,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z7693 u110 110),(R Z462 u14 14)⟩,⟨Z1339,Z5583,Z1339,Z1339⟩,⟨Z2215,Z6450,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7089 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z5102 u32 32) u96 96),(R (R Z7828 u110 110) u116 116),(R u78 Z699 78)⟩,⟨Z1487,(R Z5669 u124 124),Z1487,Z1487⟩,⟨(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R Z6725 u104 104),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128)⟩,⟨Z3420,Z7216,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,Z7367,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z5305 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1817 u103 103),Z5837,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2756 53),(R Z6897 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3874,Z7522,(R u78 Z274 78)⟩,⟨Z1205,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1205,Z1205⟩,⟨(R u57 Z2089 57),Z6193,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),Z6998,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4457 u32 32) u96 96) u124 124),Z7715,(R Z541 u79 79)⟩,⟨Z1373,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1373,Z1373⟩,⟨Z2252,Z6533,Z2252,Z2252⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7124 u110 110),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z716 15),Z5128,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u78 Z1536 78),Z5698,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2606,Z6751,Z2606,Z2606⟩,⟨Z3493,(R Z7242 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3727,(R Z7407 u110 110),(R u4 Z149 4)⟩,⟨(R u53 Z1039 53),(R (R Z5344 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1874 53),Z5970,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2788 117),Z6920,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4140 u32 32) u96 96),Z7580,(R u4 Z346 4)⟩,⟨(R u57 Z1251 57),Z5502,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2137,Z6266,Z2137,Z2137⟩,⟨(R u121 Z2977 121),(R Z7020 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4511,(R Z7746 u116 116),(R u68 Z577 68)⟩,⟨Z1394,(R (R Z5621 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2321,Z6570,Z2321,Z2321⟩,⟨Z3263,(R Z7148 u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5193 u87 87),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1592,(R (R Z5722 u103 103) u124 124),Z1592,Z1592⟩,⟨(R Z2663 u116 116),Z6782,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3563,(R Z7261 u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,Z7445,(R u68 Z168 68)⟩,⟨Z1101,Z5376,Z1101,Z1101⟩,⟨Z1943,Z6065,Z1943,Z1943⟩,⟨(R u117 Z2843 117),(R Z6942 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4276,(R Z7650 u116 116),(R u1 Z398 1)⟩,⟨Z1300,Z5530,Z1300,Z1300⟩,⟨Z2178,Z6338,Z2178,Z2178⟩,⟨(R u57 Z3014 57),(R Z7051 u116 116),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4696,(R (R Z7785 u104 104) u116 116),(R u78 Z632 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5644 u32 32) u96 96) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2415,(R (R Z6658 u104 104) u110 110),Z2415,Z2415⟩,⟨Z3351,(R Z7184 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z890,(R Z5231 u87 87),Z890,Z890⟩,⟨Z1720,(R (R Z5751 u103 103) u124 124),Z1720,Z1720⟩,⟨Z2690,Z6831,Z2690,Z2690⟩,⟨Z3594,(R Z7290 u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R Z7349 u110 110),(R u65 Z25 65)⟩,⟨Z958,(R Z5273 u87 87),Z958,Z958⟩,⟨Z1765,Z5807,Z1765,Z1765⟩,⟨(R u117 Z2742 117),(R Z6869 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R Z7486 u116 116),(R u65 Z218 65)⟩,⟨Z1135,Z5423,Z1135,Z1135⟩,⟨Z2001,Z6138,Z2001,Z2001⟩,⟨(R u57 Z2927 57),Z6982,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4431 u32 32) u96 96),Z7698,(R u78 Z473 78)⟩,⟨Z1347,(R (R Z5588 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2221,Z6466,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7107,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5106,(R (R Z7840 u104 104) u116 116),(R (R u78 Z703 78) u110 110)⟩,⟨Z1498,(R Z5677 u124 124),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6731,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3462,(R Z7223 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3708,(R Z7373 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5314 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z5858,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),Z6904,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3878,(R Z7540 u104 104),(R u15 Z290 15)⟩,⟨Z1224,(R Z5451 u124 124),Z1224,Z1224⟩,⟨(R u57 Z2102 57),Z6206,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2945 121),(R Z7003 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R (R Z4461 u32 32) u96 96),(R Z7723 u110 110),Z546⟩,⟨Z1378,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1378,Z1378⟩,⟨(R Z2268 u48 48),Z6541,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u64 Z3220 64),(R Z7131 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z5139 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1548 u96 96),(R Z5702 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2610 u116 116),Z6755,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3501,(R Z7246 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,(R Z7417 u104 104),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z5998,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z6924,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4202 u32 32) u87 87) u96 96),(R Z7595 u116 116),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R (R Z5509 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2149,Z6294,Z2149,Z2149⟩,⟨(R u121 Z2981 121),(R Z7031 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4540 u103 103),(R (R Z7755 u104 104) u110 110),(R u68 Z586 68)⟩,⟨Z1404,(R (R Z5626 u32 32) u96 96),Z1404,Z1404⟩,⟨(R Z2345 u110 110),(R Z6605 u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u64 Z3275 64),(R Z7160 u104 104),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z5207 u87 87),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5728 u103 103),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2669,(R Z6791 u116 116),Z2669,Z2669⟩,⟨Z3575,(R Z7266 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3787,(R Z7455 u104 104),(R u68 Z172 68)⟩,⟨Z1108,Z5386,Z1108,Z1108⟩,⟨Z1949,(R Z6078 u104 104),Z1949,Z1949⟩,⟨(R u64 Z2876 64),(R Z6953 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4320 u32 32) u96 96),(R Z7667 u104 104),(R u65 Z418 65)⟩,⟨Z1310,(R Z5538 u103 103),Z1310,Z1310⟩,⟨Z2186,Z6361,Z2186,Z2186⟩,⟨(R u121 Z3038 121),(R Z7064 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z645,Z4714,(R Z7797 u104 104),Z645⟩,⟨Z1453,(R (R Z5648 u32 32) u96 96),Z1453,Z1453⟩,⟨(R u15 Z2419 15),(R Z6674 u110 110),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3357,Z7191,Z3357,Z3357⟩⟩,⟨⟨Z897,(R (R (R Z5237 u32 32) u87 87) u96 96),Z897,Z897⟩,⟨Z1734,Z5759,Z1734,Z1734⟩,⟨(R u53 Z2723 53),Z6836,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3602,Z7298,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R Z7305 u116 116),(R u1 Z11 1)⟩,⟨Z908,(R (R (R Z5243 u32 32) u87 87) u96 96),Z908,Z908⟩,⟨Z1743,Z5779,Z1743,Z1743⟩,⟨(R u53 Z2728 53),(R Z6844 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3795,(R Z7462 u104 104),(R u1 Z180 1)⟩,⟨Z1118,Z5407,Z1118,Z1118⟩,⟨(R Z1973 u104 104),(R Z6094 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2907 u116 116) u128 128),Z6964,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4388,(R Z7675 u104 104),(R u65 Z428 65)⟩,⟨Z1325,(R Z5556 u124 124),Z1325,Z1325⟩,⟨Z2194,(R Z6394 u116 116),Z2194,Z2194⟩,⟨(R u64 Z3065 64),(R Z7076 u104 104),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z5065 u87 87),(R Z7805 u104 104),(R u78 Z683 78)⟩,⟨Z1471,(R Z5658 u103 103),Z1471,Z1471⟩,⟨(R u112 Z2433 112),Z6714,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3376,(R Z7198 u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R Z7356 u104 104),(R u65 Z30 65)⟩,⟨(R Z969 u87 87),(R (R Z5282 u87 87) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1788,Z5816,Z1788,Z1788⟩,⟨(R u117 Z2748 117),Z6884,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3840,Z7502,(R Z250 u14 14)⟩,⟨Z1154,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1154,Z1154⟩,⟨Z2046,(R Z6162 u116 116),Z2046,Z2046⟩,⟨(R u121 Z2932 121),(R Z6988 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z490,(R (R Z4448 u32 32) u96 96),(R Z7703 u116 116),Z490⟩,⟨Z1363,(R (R Z5594 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2233,Z6497,Z2233,Z2233⟩,⟨(R u64 Z3171 64),(R Z7114 u110 110),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5119 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1509,Z5685,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6740,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,Z7233,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R (R Z7386 u104 104) u116 116),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z5330,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),(R Z5869 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2781 117),Z6909,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3884,(R Z7561 u110 110),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5471,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),Z6238,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),Z7009,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4468 u32 32) u96 96),Z7736,(R u4 Z557 4)⟩,⟨Z1387,(R (R Z5613 u32 32) u96 96),Z1387,Z1387⟩,⟨(R Z2292 u124 124),Z6550,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3255,Z7138,Z3255,Z3255⟩⟩,⟨⟨(R u15 Z725 15),Z5157,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1567 15),Z5707,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2633,Z6761,Z2633,Z2633⟩,⟨Z3531,(R Z7253 u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3741,Z7434,(R u68 Z161 68)⟩,⟨Z1079,(R Z5365 u103 103),Z1079,Z1079⟩,⟨(R Z1919 u103 103),Z6038,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2818 53),Z6934,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4240 u87 87),(R (R Z7621 u104 104) u116 116),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z5515 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2159,Z6310,Z2159,Z2159⟩,⟨(R u57 Z3001 57),Z7041,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,Z4608,(R Z7761 u116 116),Z599⟩,⟨Z1422,(R (R Z5631 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2356,(R Z6622 u116 116),Z2356,Z2356⟩,⟨Z3321,Z7173,Z3321,Z3321⟩⟩,⟨⟨Z859,(R Z5214 u87 87),Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5741 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,Z6821,Z2677,Z2677⟩,⟨Z3583,(R Z7276 u116 116),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z7337 u104 104),(R u1 Z15 1)⟩,⟨Z915,(R Z5254 u87 87),Z915,Z915⟩,⟨Z1752,Z5785,Z1752,Z1752⟩,⟨(R u53 Z2735 53),(R Z6854 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3801,Z7471,(R u65 Z202 65)⟩,⟨Z1123,(R Z5412 u124 124),Z1123,Z1123⟩,⟨Z1982,Z6114,Z1982,Z1982⟩,⟨(R (R (R Z2911 u104 104) u116 116) u128 128),Z6971,(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R (R Z2911 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4421 u32 32) u96 96),Z7688,Z440⟩,⟨Z1336,Z5564,Z1336,Z1336⟩,⟨Z2210,(R Z6426 u104 104),Z2210,Z2210⟩,⟨Z3072,Z7084,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z690 78),(R Z5077 u103 103),(R (R Z7819 u104 104) u110 110),(R u78 Z690 78)⟩,⟨Z1476,Z5666,Z1476,Z1476⟩,⟨(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),Z6720,(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128)⟩,⟨Z3415,Z7205,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7363,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z5289 u87 87) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1814 u103 103),(R Z5832 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2753,Z6892,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z263 78),Z3866,(R Z7516 u104 104),(R u78 Z263 78)⟩,⟨Z1195,(R (R Z5437 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2056 u48 48),Z6178,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2937 121),Z6994,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z517,(R (R Z4454 u32 32) u96 96),(R Z7710 u116 116),Z517⟩,⟨Z1368,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1368,Z1368⟩,⟨Z2241,(R Z6517 u110 110),Z2241,Z2241⟩,⟨Z3183,Z7120,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1531,(R Z5695 u124 124),Z1531,Z1531⟩,⟨Z2581,(R Z6746 u116 116),Z2581,Z2581⟩,⟨Z3488,Z7238,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3724,(R Z7395 u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),Z5954,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),Z6914,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3889,(R Z7576 u116 116),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z5480,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6253,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2954 57),Z7013,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4502 u124 124),Z7743,(R u4 Z564 4)⟩,⟨Z1391,(R (R Z5617 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2318,Z6558,Z2318,Z2318⟩,⟨(R Z3259 u128 128),Z7142,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z5183,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1571,(R Z5717 u103 103),Z1571,Z1571⟩,⟨Z2658,(R Z6775 u110 110),Z2658,Z2658⟩,⟨Z3543,Z7258,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,Z7441,(R u68 Z165 68)⟩,⟨Z1090,(R Z5372 u103 103),Z1090,Z1090⟩,⟨Z1938,Z6058,Z1938,Z1938⟩,⟨(R u53 Z2822 53),Z6938,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4263 u32 32) u96 96),Z7640,(R u1 Z389 1)⟩,⟨Z1289,(R (R Z5519 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2166,(R Z6326 u104 104),Z2166,Z2166⟩,⟨(R u57 Z3011 57),Z7045,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z618,Z4644,(R Z7772 u110 110),Z618⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5641 u32 32) u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2412,Z6642,Z2412,Z2412⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩,⟨⟨Z882,(R (R (R Z5222 u32 32) u87 87) u96 96),Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z5748 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,(R Z6827 u116 116),Z2683,Z2683⟩,⟨Z3589,(R Z7283 u110 110),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7344,(R u65 Z22 65)⟩,⟨Z938,(R (R Z5264 u87 87) u103 103),Z938,Z938⟩,⟨Z1762,Z5794,Z1762,Z1762⟩,⟨(R u117 Z2739 117),Z6860,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3808,(R Z7479 u110 110),(R u65 Z212 65)⟩,⟨Z1127,Z5419,Z1127,Z1127⟩,⟨Z1988,Z6129,Z1988,Z1988⟩,⟨(R u57 Z2921 57),(R Z6978 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z465 u14 14),(R (R (R Z4428 u32 32) u96 96) u103 103),Z7694,(R Z465 u14 14)⟩,⟨Z1340,(R Z5585 u124 124),Z1340,Z1340⟩,⟨Z2216,Z6453,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7091 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5103,(R Z7834 u104 104),(R (R u78 Z700 78) u110 110)⟩,⟨Z1495,Z5670,Z1495,Z1495⟩,⟨(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R Z6727 u110 110),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩,⟨Z3422,Z7218,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3694,(R Z7368 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z5308 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z5853,Z1818,Z1818⟩,⟨(R u53 Z2757 53),Z6901,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z277,Z3875,(R Z7525 u104 104),Z277⟩,⟨(R Z1207 u32 32),(R (R Z5441 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),Z6194,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R Z6999 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z543,(R (R (R Z4458 u32 32) u96 96) u124 124),(R (R Z7719 u104 104) u110 110),Z543⟩,⟨Z1374,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1374,Z1374⟩,⟨(R Z2264 u48 48),Z6534,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7126 u116 116),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z717 15),Z5134,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u78 Z1543 78),(R Z5699 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2607 u116 116),Z6752,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3495,Z7243,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3729,(R Z7409 u116 116),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),(R (R Z5346 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),Z5989,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),Z6921,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4174,(R Z7582 u104 104),(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),Z5505,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2143,(R Z6270 u104 104),Z2143,Z2143⟩,⟨(R u121 Z2978 121),(R (R Z7023 u104 104) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4520 u103 103),Z7749,(R u68 Z580 68)⟩,⟨Z1396,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1396,Z1396⟩,⟨Z2334,(R Z6585 u110 110),Z2334,Z2334⟩,⟨(R u64 Z3265 64),(R Z7150 u116 116),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R (R Z5195 u32 32) u87 87) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5723 u103 103),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2665,Z6785,Z2665,Z2665⟩,⟨Z3566,Z7262,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,Z7446,(R u68 Z169 68)⟩,⟨Z1104,(R Z5379 u124 124),Z1104,Z1104⟩,⟨Z1944,Z6069,Z1944,Z1944⟩,⟨Z2859,Z6943,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z402 1),Z4309,(R Z7661 u104 104),(R u1 Z402 1)⟩,⟨Z1302,Z5531,Z1302,Z1302⟩,⟨(R Z2183 u110 110),(R Z6342 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3015 57),Z7053,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4704,(R Z7787 u110 110),(R u78 Z633 78)⟩,⟨Z1447,(R (R Z5645 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u15 Z2416 15),(R Z6661 u104 104),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3352,Z7185,Z3352,Z3352⟩⟩,⟨⟨Z892,(R (R Z5232 u87 87) u124 124),Z892,Z892⟩,⟨Z1724,(R Z5752 u103 103),Z1724,Z1724⟩,⟨Z2691,(R Z6833 u104 104),Z2691,Z2691⟩,⟨Z3595,Z7295,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,Z7350,(R u65 Z26 65)⟩,⟨(R Z964 u87 87),(R (R Z5274 u87 87) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1770,Z5809,Z1770,Z1770⟩,⟨(R u117 Z2743 117),(R Z6871 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,Z7490,(R u65 Z219 65)⟩,⟨Z1146,(R Z5428 u124 124),Z1146,Z1146⟩,⟨Z2003,Z6142,Z2003,Z2003⟩,⟨(R u57 Z2928 57),Z6983,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4432 u32 32) u96 96),(R Z7699 u104 104),(R u78 Z478 78)⟩,⟨Z1348,(R (R Z5589 u32 32) u96 96),Z1348,Z1348⟩,⟨Z2222,(R Z6470 u104 104),Z2222,Z2222⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7108,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5115 u32 32) u96 96),(R (R Z7844 u110 110) u116 116),(R (R u78 Z704 78) u110 110)⟩,⟨Z1499,Z5681,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6733,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3464,Z7227,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3710,(R Z7377 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z5316 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),(R Z5860 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),Z6905,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3880,(R Z7542 u110 110),(R u15 Z301 15)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5455 u103 103),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2112 121),(R Z6210 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2946,Z7004,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4462 u32 32) u96 96),(R Z7727 u110 110),(R u4 Z548 4)⟩,⟨Z1379,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1379,Z1379⟩,⟨(R u112 Z2269 112),Z6542,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u64 Z3221 64),Z7132,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5142 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1553,Z5703,Z1553,Z1553⟩,⟨Z2611,Z6756,Z2611,Z2611⟩,⟨Z3505,Z7248,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,(R Z7421 u116 116),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R Z6006 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R Z6926 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4204 u32 32) u87 87) u96 96),(R Z7599 u104 104),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6298,Z2151,Z2151⟩,⟨(R u121 Z2982 121),(R (R Z7032 u110 110) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4548 u103 103),(R Z7756 u104 104),(R u68 Z587 68)⟩,⟨(R Z1415 u32 32),(R (R Z5627 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2346 u110 110),(R Z6606 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),(R (R Z7161 u104 104) u116 116),(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨Z833,(R (R (R Z5209 u32 32) u87 87) u96 96),Z833,Z833⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5729 u103 103) u124 124),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2670,Z6798,Z2670,Z2670⟩,⟨Z3577,Z7267,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3789,(R Z7457 u110 110),(R u68 Z173 68)⟩,⟨Z1113,Z5388,Z1113,Z1113⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨(R u64 Z2877 64),(R Z6955 u110 110),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4324,Z7670,(R u65 Z421 65)⟩,⟨Z1311,(R (R Z5539 u103 103) u124 124),Z1311,Z1311⟩,⟨(R Z2187 u110 110),Z6362,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3040 121),Z7065,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4724 u124 124),(R Z7799 u110 110),(R Z651 u79 79)⟩,⟨Z1455,(R (R Z5649 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u15 Z2420 15),(R Z6682 u116 116),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3359,Z7192,Z3359,Z3359⟩⟩,⟨⟨Z899,(R (R (R Z5238 u32 32) u87 87) u96 96),Z899,Z899⟩,⟨Z1735,(R Z5765 u124 124),Z1735,Z1735⟩,⟨(R u53 Z2724 53),(R Z6837 u116 116),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3603,Z7299,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7314 u104 104),(R u1 Z12 1)⟩,⟨Z911,(R (R (R (R Z5244 u32 32) u87 87) u96 96) u124 124),Z911,Z911⟩,⟨Z1744,(R Z5780 u124 124),Z1744,Z1744⟩,⟨(R u53 Z2729 53),Z6845,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3797,(R Z7464 u110 110),(R u1 Z181 1)⟩,⟨Z1119,Z5408,Z1119,Z1119⟩,⟨(R (R Z1974 u104 104) u110 110),Z6102,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6965 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4392,(R (R Z7676 u104 104) u116 116),(R u65 Z430 65)⟩,⟨Z1328,Z5557,Z1328,Z1328⟩,⟨Z2196,Z6402,Z2196,Z2196⟩,⟨(R u64 Z3069 64),(R Z7078 u110 110),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z5069 u87 87),(R (R Z7806 u104 104) u116 116),(R u78 Z684 78)⟩,⟨Z1472,(R Z5659 u103 103),Z1472,Z1472⟩,⟨Z2439,Z6716,Z2439,Z2439⟩,⟨Z3380,Z7199,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R Z7358 u110 110),(R u65 Z31 65)⟩,⟨Z970,(R Z5283 u87 87),Z970,Z970⟩,⟨Z1789,Z5828,Z1789,Z1789⟩,⟨(R u117 Z2749 117),Z6885,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z251,Z3854,(R Z7510 u116 116),Z251⟩,⟨Z1155,(R (R Z5433 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z2052 u48 48),(R Z6164 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2933 121),Z6989,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,(R (R Z4450 u32 32) u96 96),(R Z7706 u104 104),Z493⟩,⟨Z1364,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1364,Z1364⟩,⟨Z2236,Z6502,Z2236,Z2236⟩,⟨(R u64 Z3172 64),(R Z7116 u116 116),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5121 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1518,Z5686,Z1518,Z1518⟩,⟨Z2560,(R Z6742 u104 104),Z2560,Z2560⟩,⟨Z3472,(R Z7234 u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,(R Z7388 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z5336,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5871,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2782 117),Z6910,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z334,Z3885,(R (R Z7562 u110 110) u116 116),Z334⟩,⟨(R Z1234 u96 96),Z5473,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2123 121),Z6242,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R Z7010 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4472 u103 103),(R Z7737 u110 110),(R u4 Z560 4)⟩,⟨Z1388,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1388,Z1388⟩,⟨Z2295,(R Z6553 u110 110),Z2295,Z2295⟩,⟨Z3256,(R Z7139 u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z728 15),Z5161,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1568,(R Z5712 u103 103),Z1568,Z1568⟩,⟨Z2634,(R Z6762 u116 116),Z2634,Z2634⟩,⟨Z3538,Z7254,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3743,Z7435,(R u68 Z162 68)⟩,⟨Z1082,(R Z5368 u103 103),Z1082,Z1082⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z6935,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4244 u87 87) u124 124),(R (R Z7628 u110 110) u116 116),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,Z6314,Z2161,Z2161⟩,⟨(R u57 Z3002 57),Z7042,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4616,(R (R Z7764 u110 110) u116 116),(R u15 Z612 15)⟩,⟨Z1423,(R (R Z5638 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2365,(R Z6630 u104 104),Z2365,Z2365⟩,⟨Z3323,Z7176,Z3323,Z3323⟩⟩,⟨⟨Z864,(R Z5217 u87 87),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5743 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2678,(R Z6823 u104 104),Z2678,Z2678⟩,⟨Z3585,(R (R Z7279 u104 104) u110 110),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7339 u110 110),(R u1 Z18 1)⟩,⟨Z916,(R (R Z5255 u87 87) u124 124),Z916,Z916⟩,⟨Z1755,(R Z5786 u124 124),Z1755,Z1755⟩,⟨(R u53 Z2736 53),Z6856,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3803,(R Z7472 u116 116),(R u65 Z206 65)⟩,⟨Z1124,Z5414,Z1124,Z1124⟩,⟨Z1984,Z6118,Z1984,Z1984⟩,⟨(R u57 Z2916 57),Z6975,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z456,(R (R Z4422 u32 32) u96 96),(R Z7691 u104 104),Z456⟩,⟨Z1337,Z5579,Z1337,Z1337⟩,⟨Z2212,Z6430,Z2212,Z2212⟩,⟨Z3076,Z7086,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z692 78),Z5080,(R (R Z7821 u104 104) u116 116),(R u78 Z692 78)⟩,⟨Z1479,Z5667,Z1479,Z1479⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6722,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,⟨Z3417,(R Z7211 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R Z7364 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z5290 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z5833,Z1815,Z1815⟩,⟨(R u53 Z2754 53),Z6893,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3868,(R Z7518 u110 110),(R u78 Z268 78)⟩,⟨Z1198,(R (R Z5438 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2083,Z6186,Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R Z6995 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z535,(R (R Z4455 u32 32) u96 96),(R Z7712 u104 104),Z535⟩,⟨Z1370,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1370,Z1370⟩,⟨Z2242,(R Z6526 u116 116),Z2242,Z2242⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7122 u104 104),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5125 u32 32) u96 96),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u78 Z1532 78),Z5696,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2582,Z6749,Z2582,Z2582⟩,⟨Z3489,Z7239,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3725,Z7398,(R u4 Z145 4)⟩,⟨(R u53 Z1036 53),(R (R Z5342 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1859 68),Z5962,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),(R Z6915 u116 116),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3890,Z7578,(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5483,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,Z6254,Z2131,Z2131⟩,⟨(R u57 Z2955 57),(R Z7018 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4504 u124 124),(R Z7744 u110 110),(R u4 Z566 4)⟩,⟨Z1392,(R (R Z5619 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2319,(R Z6561 u116 116),Z2319,Z2319⟩,⟨(R Z3260 u128 128),(R Z7143 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z758,Z5185,Z758,Z758⟩,⟨(R u15 Z1572 15),(R Z5720 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2660 u116 116),Z6776,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3546,(R Z7259 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R Z7442 u116 116),(R u68 Z166 68)⟩,⟨Z1093,Z5373,Z1093,Z1093⟩,⟨Z1939,Z6061,Z1939,Z1939⟩,⟨(R u117 Z2833 117),(R Z6940 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4264 u32 32) u96 96),(R Z7641 u116 116),(R u1 Z392 1)⟩,⟨Z1294,(R (R Z5520 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2176,Z6330,Z2176,Z2176⟩,⟨(R u57 Z3012 57),(R Z7047 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z619,Z4688,(R Z7778 u110 110),Z619⟩,⟨(R Z1444 u124 124),(R (R Z5642 u32 32) u96 96),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2413,(R Z6646 u116 116),Z2413,Z2413⟩,⟨Z3339,Z7180,Z3339,Z3339⟩⟩,⟨⟨Z885,(R (R Z5224 u87 87) u103 103),Z885,Z885⟩,⟨Z1706,(R Z5749 u103 103),Z1706,Z1706⟩,⟨Z2684,Z6829,Z2684,Z2684⟩,⟨Z3591,(R Z7287 u110 110),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7347 u104 104),(R u65 Z23 65)⟩,⟨Z941,(R (R (R Z5265 u87 87) u103 103) u124 124),Z941,Z941⟩,⟨Z1763,Z5795,Z1763,Z1763⟩,⟨(R u117 Z2740 117),(R Z6861 u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3809,(R Z7483 u110 110),(R u65 Z213 65)⟩,⟨Z1128,(R Z5420 u103 103),Z1128,Z1128⟩,⟨Z1995,Z6130,Z1995,Z1995⟩,⟨(R u57 Z2922 57),Z6979,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4429 u32 32) u96 96),(R Z7695 u116 116),(R Z466 u14 14)⟩,⟨Z1341,Z5586,Z1341,Z1341⟩,⟨Z2219,Z6454,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7093 u116 116),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5104 u103 103),(R (R Z7837 u104 104) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1496,Z5671,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6728,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,Z7220,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,(R Z7371 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5310 u87 87) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),(R Z5854 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),Z6902,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z3876,(R Z7527 u110 110),Z281⟩,⟨(R Z1208 u32 32),(R (R Z5442 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2097 57),Z6197,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2943 121),Z7001,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z7720 u104 104),(R Z544 u79 79)⟩,⟨Z1375,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1375,Z1375⟩,⟨Z2266,Z6537,Z2266,Z2266⟩,⟨(R Z3209 u110 110),Z7128,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u15 Z718 15),(R Z5135 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u78 Z1545 78),Z5700,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2608 u116 116),Z6753,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3498,(R Z7244 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3730,Z7412,(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R (R Z5347 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),Z5990,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2805,Z6922,Z2805,Z2805⟩⟩,⟨⟨(R u4 Z351 4),Z4182,(R Z7584 u110 110),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),(R Z5506 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2147,Z6274,Z2147,Z2147⟩,⟨(R u121 Z2979 121),(R (R Z7025 u104 104) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4524 u103 103),Z7751,(R u68 Z581 68)⟩,⟨Z1398,(R (R Z5623 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2342 u110 110),Z6589,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u64 Z3266 64),(R Z7158 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5204 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5724 u103 103),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2667,(R Z6787 u104 104),Z2667,Z2667⟩,⟨Z3568,(R Z7263 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3782,(R Z7447 u104 104),(R u68 Z170 68)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨Z1945,Z6070,Z1945,Z1945⟩,⟨Z2865,(R Z6944 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z404 1),Z4311,(R Z7663 u110 110),(R u1 Z404 1)⟩,⟨Z1305,(R Z5534 u103 103),Z1305,Z1305⟩,⟨(R Z2184 u110 110),Z6350,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z3036 121),Z7060,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4709 u124 124),(R Z7789 u116 116),(R u78 Z634 78)⟩,⟨Z1450,(R (R Z5646 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u15 Z2417 15),(R Z6662 u104 104),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3353,(R Z7186 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z894,(R (R (R Z5235 u32 32) u87 87) u96 96),Z894,Z894⟩,⟨Z1726,Z5757,Z1726,Z1726⟩,⟨Z2692,Z6834,Z2692,Z2692⟩,⟨Z3596,Z7296,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7351 u116 116),(R u65 Z27 65)⟩,⟨(R Z966 u87 87),(R Z5277 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1776,Z5812,Z1776,Z1776⟩,⟨(R u117 Z2744 117),(R (R Z6872 u104 104) u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,Z3835,(R Z7495 u104 104),Z225⟩,⟨Z1150,Z5429,Z1150,Z1150⟩,⟨Z2033,(R Z6146 u104 104),Z2033,Z2033⟩,⟨(R u57 Z2929 57),Z6985,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4438 u32 32) u96 96),Z7700,(R u78 Z479 78)⟩,⟨Z1349,(R (R Z5590 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2224,(R Z6486 u116 116),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7111,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5116 u32 32) u96 96) u103 103),(R (R Z7849 u110 110) u116 116),(R u15 Z706 15)⟩,⟨Z1500,Z5682,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6734,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3465,Z7229,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,(R Z7381 u116 116),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z5326,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5864,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),Z6906,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3881,(R (R Z7553 u104 104) u110 110),(R (R Z328 u79 79) u87 87)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5456 u103 103),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u121 Z2115 121),(R Z6218 u110 110),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),(R Z7005 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4463 u32 32) u96 96),(R (R Z7728 u110 110) u116 116),(R u4 Z551 4)⟩,⟨Z1381,(R (R Z5608 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u112 Z2273 112),(R Z6545 u104 104),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3228,(R Z7133 u110 110),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z722 15),(R Z5143 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1564,Z5704,Z1564,Z1564⟩,⟨Z2613,Z6757,Z2613,Z2613⟩,⟨Z3506,Z7250,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,Z7423,(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R Z6022 u116 116),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R Z6928 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4212 u87 87) u103 103),Z7600,(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),(R (R Z5511 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2154,Z6302,Z2154,Z2154⟩,⟨(R Z2998 u124 124),(R Z7034 u116 116),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4556,(R (R Z7757 u104 104) u116 116),(R u68 Z589 68)⟩,⟨Z1418,(R (R Z5628 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2347,Z6610,Z2347,Z2347⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),(R Z7163 u110 110),(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5210 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5730 u103 103),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2671,(R Z6802 u110 110),Z2671,Z2671⟩,⟨Z3578,(R Z7268 u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3791,Z7458,(R u68 Z174 68)⟩,⟨Z1114,Z5395,Z1114,Z1114⟩,⟨Z1969,(R Z6085 u110 110),Z1969,Z1969⟩,⟨Z2878,(R Z6957 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4370 u32 32) u96 96),(R Z7671 u116 116),(R u65 Z422 65)⟩,⟨Z1313,(R Z5540 u103 103),Z1313,Z1313⟩,⟨(R Z2188 u110 110),Z6370,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3041 121),(R Z7066 u116 116),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4731,Z7800,(R u78 Z679 78)⟩,⟨Z1458,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1458,Z1458⟩,⟨(R u15 Z2421 15),(R (R Z6694 u110 110) u116 116),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3372,Z7193,Z3372,Z3372⟩⟩,⟨⟨Z901,(R (R (R Z5239 u32 32) u87 87) u96 96),Z901,Z901⟩,⟨Z1736,Z5774,Z1736,Z1736⟩,⟨(R u53 Z2725 53),Z6839,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,(R Z7301 u104 104),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31667 ok31667)
