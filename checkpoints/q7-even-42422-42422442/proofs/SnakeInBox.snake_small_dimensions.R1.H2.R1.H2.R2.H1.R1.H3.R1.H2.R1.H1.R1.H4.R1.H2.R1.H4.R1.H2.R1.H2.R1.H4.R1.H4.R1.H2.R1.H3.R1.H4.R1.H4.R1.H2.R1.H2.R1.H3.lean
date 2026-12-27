import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s12445 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906513101) (lf 70927023841393) (lf 105561572507702)) (node (lf 126455515504802) (lf 15101305045) (lf 3309929) (lf 9445525689442251440164)) (node (lf 131403384971407) (lf 7315742763) (lf 1008913531800387648) (lf 9445669817824467091516)) (node (lf 16980091067) (lf 111225898279994892218925104) (lf 1080987063388209182) (lf 16980091067))) (node (node (lf 13624500363) (lf 130855776895118) (lf 1157563658807279808) (lf 1008911878103760960)) (node (lf 90068884478223274941366282) (lf 15101296848) (lf 3219847) (lf 846767993437749286)) (node (lf 62126769446957) (lf 62129722466349) (lf 131954482593904) (lf 62126769446957)) (node (lf 69823350956079) (lf 9445818464107209818288) (lf 1080969471201902632) (lf 69823350956079))) (node (node (lf 5436219407) (lf 16174948559) (lf 3244331) (lf 1135039055949430896)) (node (lf 59927477723173) (lf 1597603) (lf 107214866432030) (lf 7674692304856976687146)) (node (lf 16443138213) (lf 1957999) (lf 927836086473162782) (lf 16443138213)) (node (lf 96718788228421268288241712) (lf 17181868264) (lf 1008900880973873196) (lf 96718788228421268288241712))) (node (node (lf 303139) (lf 1007691) (lf 3375437) (lf 1153024867290284052)) (node (lf 61026049810471) (lf 7449944167) (lf 918841537910636588) (lf 9445579739234849751088)) (node (lf 138001528610987) (lf 1974385) (lf 864793387331960862) (lf 138001528610987)) (node (lf 1712325) (lf 68727329366077) (lf 8265006131814288850990) (lf 1712325)))) (node (node (node (lf 13020446858) (lf 8707854109071898132676) (lf 70927023743041) (lf 8855301948771138011194)) (node (lf 31338833174565) (lf 16980353237) (lf 3342701) (lf 7674692301558441803812)) (node (lf 8781505959783715651726) (lf 15906726091) (lf 954875282128011340) (lf 8781713131959281877052)) (node (lf 12953559213) (lf 132507192074449) (lf 131949851967518) (lf 12953559213))) (node (node (lf 13691617418) (lf 5436465229) (lf 3408159) (lf 8265069198701746569292)) (node (lf 8633859947400709554314) (lf 843877) (lf 3473789) (lf 8707709970787567370278)) (node (lf 7583703081) (lf 139104127639757) (lf 3624206366) (lf 7583703081)) (node (lf 34638576082975) (lf 16443662515) (lf 1008918473160097832) (lf 34638576082975))) (node (node (lf 3959676955) (lf 1080987069898670284) (lf 3391803) (lf 6936741461720796839950)) (node (lf 15906218155) (lf 7047258149) (lf 113262784528414) (lf 9445579735936314867754)) (node (lf 16376021156) (lf 69826438094895) (lf 1135001672419213342) (lf 16376021156)) (node (lf 140750441922748) (lf 2097384) (lf 7822284272944942678060) (lf 140750441922748))) (node (node (lf 1368227) (lf 2056413) (lf 3457359) (lf 6936723459416915230756)) (node (lf 91277957943850287122137102) (lf 15638257831) (lf 1135014320024813612) (lf 9445588747533616136242)) (node (lf 9224218816401005428890) (lf 62129856946225) (lf 918839882200645662) (lf 9224218816401005428890)) (node (lf 5302231115) (lf 139105067245805) (lf 8855355985369596788782) (lf 5302231115)))) (node (node (node (lf 2617368583) (lf 100948774286038799349235726) (lf 70926889394241) (lf 7822338327135587500096)) (node (lf 57728185999399) (lf 2072797) (lf 3342703) (lf 9445579732637779984420)) (node (lf 3288719405) (lf 16040943787) (lf 1135019269370642508) (lf 8781532989073698357310)) (node (lf 16980091053) (lf 132507191877809) (lf 864786790262095912) (lf 16980091053))) (node (node (lf 43433863667727) (lf 62128917192781) (lf 3195173) (lf 9298167931624653324364)) (node (lf 33538393350187) (lf 1990885) (lf 3473791) (lf 9445669805729839185958)) (node (lf 132504104607919) (lf 132507057627309) (lf 123151745089566) (lf 132504104607919)) (node (lf 69823216672799) (lf 16443662549) (lf 1080987063388209192) (lf 69823216672799))) (node (node (lf 1548443) (lf 16376365269) (lf 3522881) (lf 8560136005003482988558)) (node (lf 15906218149) (lf 15906709733) (lf 131954482479134) (lf 9445795908718429044778)) (node (lf 34638710399027) (lf 132507192090831) (lf 1135002771930857502) (lf 34638710399027)) (node (lf 1614019) (lf 8523833403) (lf 8265060173910305767468) (lf 1614019))) (node (node (lf 88255274378863047984037892) (lf 2056347) (lf 3375457) (lf 7010528450110397169700)) (node (lf 131403519221931) (lf 1621357445551800420) (lf 107215269134390) (lf 1153024867290284088)) (node (lf 68723839311917) (lf 70926084202577) (lf 1080969471201902622) (lf 68723839311917)) (node (lf 1679437) (lf 9335178535360133824700) (lf 1008901982499110958) (lf 1679437)))) (node (node (node (lf 1269899) (lf 130855844045002) (lf 17249050817) (lf 918839885556187200)) (node (lf 57728186064937) (lf 778271) (lf 3482023) (lf 6936741474914936373286)) (node (lf 62126769446959) (lf 1941613) (lf 1135030264486920288) (lf 9445804936808404729936)) (node (lf 69823350956091) (lf 132507057660081) (lf 123151745204264) (lf 69823350956091))) (node (node (lf 113261375774858) (lf 14027448525) (lf 3211559) (lf 8855446074954330406990)) (node (lf 59927477723179) (lf 1990891) (lf 107213926793246) (lf 9445525692740786323498)) (node (lf 131954281685166) (lf 9298240007368016167084) (lf 94561624227870) (lf 131954281685166)) (node (lf 12886466734) (lf 2007253) (lf 131949851967528) (lf 12886466734))) (node (node (lf 10551960982613777399822) (lf 974919) (lf 3227973) (lf 8781505941087655018510)) (node (lf 26941189349391) (lf 15906676901) (lf 13087260702) (lf 7674692308155511570480)) (node (lf 94902964506261946789871642) (lf 132507191861423) (lf 123151745204254) (lf 94902964506261946789871642)) (node (lf 11953940565910645915652) (lf 16846315707) (lf 9298167914032467279916) (lf 11953940565910645915652))) (node (node (lf 30239724216359) (lf 8389402717) (lf 3514795) (lf 6936768495413189017636)) (node (lf 105015240155279) (lf 16175145191) (lf 1080971125435793466) (lf 9445615774628938547260)) (node (lf 12953559227) (lf 70926084186193) (lf 1008918473160097822) (lf 12953559227)) (node (lf 12249124504285802504260) (lf 115457138711704186097745982) (lf 102263037575222) (lf 12249124504285802504260))))) (node (node (node (node (lf 90119) (lf 14832738501) (lf 70927023841377) (lf 1080987063388209206)) (node (lf 15436406946) (lf 15101305037) (lf 3342697) (lf 846766893926121508)) (node (lf 131403384938639) (lf 7449960491) (lf 1080971125838446656) (lf 8707908141265799938108)) (node (lf 12953559213) (lf 132507192107241) (lf 1135030259721961502) (lf 12953559213))) (node (node (lf 1417355) (lf 1712209) (lf 3252619) (lf 9298239982621621616704)) (node (lf 90068884532267569981440010) (lf 17181712604) (lf 3375485) (lf 1044926379994841126)) (node (lf 7583703085) (lf 59930162339885) (lf 138551552360572) (lf 7583703085)) (node (lf 69823350956063) (lf 9445818464106941382832) (lf 1135012667535654952) (lf 69823350956063))) (node (node (lf 663601) (lf 15101206733) (lf 3260715) (lf 6936714440123032567822)) (node (lf 97318390292645) (lf 8929278100447367282850) (lf 105564055535646) (lf 8560136020396645777450)) (node (lf 16443220133) (lf 69826572574799) (lf 954857684640038942) (lf 16443220133)) (node (lf 141300197744817) (lf 17181868264) (lf 7084387488397454164012) (lf 141300197744817))) (node (node (lf 319523) (lf 1007643) (lf 3391821) (lf 1071961172301299732)) (node (lf 61027123585067) (lf 7047274535) (lf 1008900885470511148) (lf 8707718983484380266544)) (node (lf 7010609527555859234970) (lf 62129856946281) (lf 1008908577555300382) (lf 7010609527555859234970)) (node (lf 1908933) (lf 114852675792889672658419804) (lf 8855301942174068244526) (lf 1908933)))) (node (node (node (lf 2483200005) (lf 1695823) (lf 70927023611969) (lf 864793391492759610)) (node (lf 57727112241189) (lf 1810645) (lf 3162479) (lf 8560136017098110894116)) (node (lf 8781505959783715618958) (lf 15906726059) (lf 954875284275494988) (lf 9445795918614033694780)) (node (lf 16980123837) (lf 132507192074417) (lf 138546921832478) (lf 16980123837))) (node (node (lf 3154370575) (lf 62128917192783) (lf 3473695) (lf 8855365009061525962828)) (node (lf 8633913990596238000266) (lf 876647) (lf 3359103) (lf 8781496947082539794470)) (node (lf 7583834161) (lf 132507057823949) (lf 105557411561502) (lf 7583834161)) (node (lf 69823216705583) (lf 16846315699) (lf 1080976068271767592) (lf 69823216705583))) (node (node (lf 1269899) (lf 696403) (lf 3277117) (lf 7674638246268285353998)) (node (lf 11879686309) (lf 7315693605) (lf 116561319460894) (lf 8707718980185845383210)) (node (lf 16376103076) (lf 110620845065368920025317422) (lf 94566456066078) (lf 16376103076)) (node (lf 140750441922736) (lf 2056315) (lf 8265006130714777223212) (lf 140750441922736))) (node (node (lf 1400995) (lf 1810587) (lf 3391835) (lf 8560036937906308562980)) (node (lf 97318524510375) (lf 16040911015) (lf 1008901984982138926) (lf 936852081955274808)) (node (lf 1548349) (lf 70926084202601) (lf 927847081589604382) (lf 1548349)) (node (lf 13893214411) (lf 9445872513900345131196) (lf 9298086850338686091310) (lf 13893214411)))) (node (node (node (lf 1138699) (lf 100949364644900102929465358) (lf 70926084087873) (lf 8265060184905422045248)) (node (lf 31339370061861) (lf 794719) (lf 3375473) (lf 8707718976887310499876)) (node (lf 35737416622121) (lf 16846250155) (lf 1008919579315667022) (lf 9445669818923978719294)) (node (lf 1564735) (lf 132507057856721) (lf 918829986595848232) (lf 1564735))) (node (node (lf 113811198697611) (lf 6510223437) (lf 3227941) (lf 1008918475173527628)) (node (lf 59926672416811) (lf 1876163) (lf 3506559) (lf 6936768498711723900970)) (node (lf 132504104607917) (lf 139104127590605) (lf 131948911853598) (lf 132504104607917)) (node (lf 69823216607263) (lf 16980549845) (lf 1135030259721961512) (lf 69823216607263))) (node (node (lf 1810621) (lf 729159) (lf 3547567) (lf 8707709957593427836942)) (node (lf 8707709976289488486564) (lf 15638241445) (lf 138549404860446) (lf 846773490995888176)) (node (lf 34638710399019) (lf 132507192090799) (lf 95665967710238) (lf 34638710399019)) (node (lf 1663171) (lf 16980599027) (lf 8265069181109560524844) (lf 1663171))) (node (node (lf 10773348921001831055364) (lf 137453719077018) (lf 3408225) (lf 8707628904894762926116)) (node (lf 105015240155303) (lf 13282160193960349040680) (lf 123156241842230) (lf 1153025966801928248)) (node (lf 1423172670715281452) (lf 70926084186217) (lf 1135012667535654942) (lf 1423172670715281452)) (node (lf 59928820162629) (lf 9445872510601273245884) (lf 1080959576537169966) (lf 59928820162629)))) (node (node (node (lf 1400971) (lf 114363102478478) (lf 17248952545) (lf 8265096213702441074752)) (node (lf 1400875) (lf 1843297) (lf 3506545) (lf 792724797640802342)) (node (lf 7583703087) (lf 59930564993069) (lf 123156242088032) (lf 7583703087)) (node (lf 35738356211743) (lf 141303419314353) (lf 918839882200645672) (lf 35738356211743))) (node (node (lf 113261375774858) (lf 123709085573325) (lf 3227943) (lf 9298240000213807661152)) (node (lf 33538393350181) (lf 1925315) (lf 107214061027358) (lf 9445534699940041080874)) (node (lf 131954281685164) (lf 8855504637150434525356) (lf 837764092583575582) (lf 131954281685164)) (node (lf 12819316910) (lf 16980549861) (lf 138546921832488) (lf 12819316910))) (node (node (lf 532511) (lf 6510288981) (lf 3260741) (lf 8707800029585975410702)) (node (lf 61026184060971) (lf 16443547845) (lf 123158389325864) (lf 8560136023695180660784)) (node (lf 94905178124558541550665770) (lf 1080995317913796814) (lf 131948911968286) (lf 94905178124558541550665770)) (node (lf 97926681115943859833552900) (lf 16846250171) (lf 1008900882987483180) (lf 97926681115943859833552900))) (node (node (lf 88859811084653856798556166) (lf 6241820749) (lf 3178857) (lf 7010555471708161441828)) (node (lf 131404458762415) (lf 16175145191) (lf 918841539252813888) (lf 8560226102284798001212)) (node (lf 1548475) (lf 62129454063665) (lf 1080976068271767582) (lf 1548475)) (node (lf 14027432139) (lf 115457138711701987074490430) (lf 927847081589604406) (lf 14027432139))))) (node (node (node (node (lf 1335435) (lf 15906480325) (lf 70927023841345) (lf 123153758814262)) (node (lf 126455515504802) (lf 16980386013) (lf 3178861) (lf 1044925280483213348)) (node (lf 131404458745999) (lf 7181262891) (lf 1135014321366990912) (lf 8781695117560772362300)) (node (lf 1581245) (lf 132507192107217) (lf 123153758814238) (lf 1581245))) (node (node (lf 1679499) (lf 53331750412365) (lf 3350935) (lf 1080969472141819968)) (node (lf 102816082665643) (lf 140752589652176) (lf 3391869) (lf 7674692302657953431590)) (node (lf 4362477609) (lf 68726792233005) (lf 94560953106462) (lf 4362477609)) (node (lf 34638576148511) (lf 9445818463007429755056) (lf 105561572507688) (lf 34638576148511))) (node (node (lf 151738241949700) (lf 16174948557) (lf 3326251) (lf 6936723447322287325198)) (node (lf 11879686315) (lf 1876069) (lf 107215269134366) (lf 8707709972986590625834)) (node (lf 12617924772) (lf 69826572574767) (lf 1008900880973791262) (lf 12617924772)) (node (lf 106115624304816) (lf 2097396) (lf 7527136367765052981292) (lf 106115624304816))) (node (node (lf 352291) (lf 104576584825608356753915930) (lf 3490125) (lf 6494001601647080685604)) (node (lf 61026049810447) (lf 7449927719) (lf 1008913530458210348) (lf 9445588746434104508464)) (node (lf 9224227824150620029098) (lf 70926084202605) (lf 1135009369000722462) (lf 9224227824150620029098)) (node (lf 1908945) (lf 114852675792889672658288700) (lf 9298023799943902789678) (lf 1908945)))) (node (node (node (lf 4630683653) (lf 61028331806735) (lf 70926889525345) (lf 8855446063959214129210)) (node (lf 31339370061863) (lf 16980353229) (lf 3244399) (lf 8707709969688055742500)) (node (lf 8781505959233624260750) (lf 16846282987) (lf 1008918479804039244) (lf 9445804925813288452156)) (node (lf 1548461) (lf 141303419363537) (lf 864785690750451752) (lf 1548461))) (node (node (lf 5301854223) (lf 6510223439) (lf 3522847) (lf 8265096220299510841420)) (node (lf 1417261) (lf 1892581) (lf 3383707) (lf 9445579733737291612198)) (node (lf 106114751783085) (lf 139104396091597) (lf 112155286634526) (lf 106114751783085)) (node (lf 69823216705567) (lf 2007157) (lf 1008919572671741992) (lf 69823216705567))) (node (node (lf 1532059) (lf 64327135043605) (lf 3350935) (lf 8707655914397899292686)) (node (lf 130304007577765) (lf 7852564549) (lf 123156241842206) (lf 9445588743135569625130)) (node (lf 35737953558569) (lf 110621361578709332567638062) (lf 864786790262095902) (lf 35737953558569)) (node (lf 140750441906352) (lf 8523849851) (lf 9298023798844391161900) (lf 140750441906352))) (node (node (lf 1466531) (lf 2056395) (lf 3490139) (lf 6494019616045590200356)) (node (lf 105015240155307) (lf 130857454854310) (lf 1008913530592428078) (lf 1044938474622779448)) (node (lf 68723839311931) (lf 62129856913489) (lf 954868679756480542) (lf 68723839311931)) (node (lf 15772278987) (lf 9445872513900345000124) (lf 8855446057362144362542) (lf 15772278987)))) (node (node (node (lf 2885804043) (lf 100949364644900102929432590) (lf 17249050865) (lf 8855355995265201438784)) (node (lf 57727649128485) (lf 778319) (lf 3408241) (lf 9445669804630327558180)) (node (lf 3288719401) (lf 15772246187) (lf 1080987068958376032) (lf 9445795919713545322558)) (node (lf 35738356244535) (lf 132507057856689) (lf 1008901980485435432) (lf 35738356244535))) (node (node (lf 11678113930) (lf 7583965261) (lf 3326245) (lf 1080976069211586636)) (node (lf 33538124898341) (lf 1925351) (lf 3539327) (lf 7010555475006696325162)) (node (lf 105564995961004) (lf 139104127393965) (lf 8456044574) (lf 105564995961004)) (node (lf 106115691405487) (lf 2072821) (lf 123153758814248) (lf 106115691405487))) (node (node (lf 14765490330) (lf 974937) (lf 3178821) (lf 8781496933888400261134)) (node (lf 1433647) (lf 16443613413) (lf 138551552344094) (lf 855780690384846896)) (node (lf 33539064487979) (lf 132507192058063) (lf 102258474139678) (lf 33539064487979)) (node (lf 1613893) (lf 16980599019) (lf 8265096202707324796972) (lf 1613893))) (node (node (lf 10773348923200854310916) (lf 6510321749) (lf 3473761) (lf 9445498667844487168036)) (node (lf 97318524477583) (lf 1621357445551800360) (lf 123158389325878) (lf 9445588753031174275132)) (node (lf 12953559227) (lf 62129722695761) (lf 105561572507678) (lf 12953559227)) (node (lf 12249124497688531386436) (lf 115457138711704186634747998) (lf 1135002772065714222) (lf 12249124497688531386436)))) (node (node (node (lf 1663115) (lf 1071971074416656526) (lf 17248952513) (lf 8855446067257749012544)) (node (lf 32438747504683) (lf 106390194929471084095537232) (lf 3252619) (lf 6936768496512700645414)) (node (lf 3288703017) (lf 68727060930637) (lf 123158389571680) (lf 3288703017)) (node (lf 69823350956087) (lf 9445818464107210014928) (lf 927847081589604392) (lf 69823350956087))) (node (node (lf 401423) (lf 132505178595533) (lf 3326247) (lf 1080987064327864416)) (node (lf 59926672416805) (lf 1925283) (lf 10939187230) (lf 846770192461004842)) (node (lf 1466419) (lf 9298240007368015970476) (lf 864785690750451742) (lf 1466419)) (node (lf 1581121) (lf 8523800631) (lf 8264925065921484406828) (lf 1581121))) (node (node (lf 794655) (lf 761931) (lf 3293509) (lf 8781587005880947834894)) (node (lf 26941189316623) (lf 16443547813) (lf 864785697394393132) (lf 8707709976285125509168)) (node (lf 94905178124558541550600218) (lf 1080995317913796782) (lf 138546787041310) (lf 94905178124558541550600218)) (node (lf 15369609413) (lf 1135045111048913082) (lf 1135001672554086444) (lf 15369609413))) (node (node (lf 11678310562) (lf 8389369941) (lf 3211625) (lf 8560081973902582349860)) (node (lf 131403519221903) (lf 1974505) (lf 927848738507571264) (lf 8707800054874742849596)) (node (lf 12685107373) (lf 70926083956785) (lf 1008922871206674462) (lf 12685107373)) (node (lf 15906480331) (lf 115457101795695841518534718) (lf 1008911876090232886) (lf 15906480331))))) (node (node (node (node (lf 1597579) (lf 15906611405) (lf 70927023743073) (lf 8265006138411358617658)) (node (lf 26940786663461) (lf 1843421) (lf 3244397) (lf 7231970443788607258660)) (node (lf 8781442908838841073806) (lf 16040960235) (lf 107215269642304) (lf 9445777904215524180028)) (node (lf 16980123837) (lf 132507192107185) (lf 1135039055815114782) (lf 16980123837))) (node (node (lf 1679533) (lf 62127843434573) (lf 3277077) (lf 1135012667670364224)) (node (lf 6862972516324592599178) (lf 17181712592) (lf 3416479) (lf 8560136018197622521894)) (node (lf 62126769446953) (lf 110016382146554406048989228) (lf 95660598951966) (lf 62126769446953)) (node (lf 69823216705591) (lf 16846332147) (lf 927853678659469352) (lf 69823216705591))) (node (node (lf 1269787) (lf 132506252353741) (lf 3457327) (lf 8781397854696597929998)) (node (lf 11611234469) (lf 7315726437) (lf 112163272884254) (lf 8781496949281563050026)) (node (lf 16376103090) (lf 62129856700463) (lf 1080958476085461022) (lf 16376103090)) (node (lf 1153027620231151792) (lf 1999080) (lf 7600923344060025405484) (lf 1153027620231151792))) (node (node (lf 1351843) (lf 1810635) (lf 3359055) (lf 747687701855387684)) (node (lf 61026049777679) (lf 16040927463) (lf 1080971124496269356) (lf 9445579740334361378866)) (node (lf 9224227824150619963546) (lf 62129856946257) (lf 102263037575198) (lf 9224227824150619963546)) (node (lf 15570960580) (lf 114852675792889672121417788) (lf 864786794422992942) (lf 15570960580)))) (node (node (node (lf 4630814725) (lf 100949364644900102929465414) (lf 70926889525313) (lf 1008908579568877626)) (node (lf 57727649128487) (lf 1810637) (lf 3285391) (lf 8781496945983028166692)) (node (lf 1450033) (lf 16040943819) (lf 1080976073842098252) (lf 9445831947411052724284)) (node (lf 2072765) (lf 141303419363505) (lf 1008900880973791272) (lf 2072765))) (node (node (lf 5301985295) (lf 7583965263) (lf 3178789) (lf 8855446073854818779212)) (node (lf 26941055131685) (lf 1925349) (lf 3408255) (lf 9445588740936546369574)) (node (lf 132503030849709) (lf 139104396091565) (lf 116553870016542) (lf 132503030849709)) (node (lf 69823216672815) (lf 16980549875) (lf 1080977167783411752) (lf 69823216672815))) (node (node (lf 12550627467) (lf 14765695172) (lf 3408193) (lf 846754799298215950)) (node (lf 15906250925) (lf 6778560549) (lf 123158389325854) (lf 9445669807928862441514)) (node (lf 1531963) (lf 110621361578709332299202606) (lf 1008901980485435422) (lf 1531963)) (node (lf 565315) (lf 8389615675) (lf 864785694911365164) (lf 565315))) (node (node (lf 10773348923201055662114) (lf 1663131) (lf 3318163) (lf 6936741473815424745508)) (node (lf 97318524510351) (lf 1908841) (lf 107214061682734) (lf 1062952873400696888)) (node (lf 68723570860077) (lf 62129856913457) (lf 1008911876090232862) (lf 68723570860077)) (node (lf 13893197963) (lf 9445872513899808129212) (lf 9298167915131978907694) (lf 13893197963)))) (node (node (node (lf 1171595) (lf 131405666967695) (lf 17249050849) (lf 9298077853035035983936)) (node (lf 57728185999397) (lf 1040479) (lf 3457393) (lf 9445795905419894161444)) (node (lf 4362477615) (lf 9224444023324234301610) (lf 1135030262339436640) (lf 9445777915210640457808)) (node (lf 35738356244511) (lf 141303419347121) (lf 95665967710248) (lf 35738356244511))) (node (node (lf 13825597578) (lf 7584096337) (lf 3162407) (lf 1135019264740130892)) (node (lf 59926403964965) (lf 1892547) (lf 94568939094046) (lf 8707655929791062081578)) (node (lf 131953275027628) (lf 9298240007368016167116) (lf 783720896249823262) (lf 131953275027628)) (node (lf 12886466746) (lf 2007269) (lf 1135039055815114792) (lf 12886466746))) (node (node (lf 4228112399) (lf 680007) (lf 3195205) (lf 9445579720543152078862)) (node (lf 26941189349415) (lf 15906676933) (lf 10939777054) (lf 1044931877552980016)) (node (lf 34638576115755) (lf 132507192058031) (lf 105557411676190) (lf 34638576115755)) (node (lf 11953940561512599404548) (lf 16980598971) (lf 8855446056262632734764) (lf 11953940561512599404548))) (node (node (lf 125355869642914) (lf 6510321741) (lf 3490145) (lf 792723698129174564)) (node (lf 131403519221927) (lf 1621357445551783976) (lf 1008913531397734458) (lf 8707746011679214305340)) (node (lf 106115557187757) (lf 62129722695729) (lf 954875276826345502) (lf 106115557187757)) (node (lf 12249124504285802504266) (lf 115457138711704186634616894) (lf 864793387331960886) (lf 12249124504285802504266)))) (node (node (node (lf 11476787339) (lf 130855844044942) (lf 17248821441) (lf 9298167925027583557696)) (node (lf 90068884532267570048622626) (lf 141302345474257) (lf 3187075) (lf 8560081975002093977638)) (node (lf 4362477613) (lf 68727060930605) (lf 1135039060579942512) (lf 4362477613)) (node (lf 35738356146207) (lf 9445818464107210014896) (lf 1008911876090232872) (lf 35738356146207))) (node (node (lf 663567) (lf 15101206735) (lf 3162411) (lf 1135030259856408672)) (node (lf 59927477755949) (lf 1990851) (lf 13086670878) (lf 7231970447087142141994)) (node (lf 133053390676130) (lf 9298240007367613317292) (lf 918828887084204062) (lf 133053390676130)) (node (lf 4362592317) (lf 17248985321) (lf 864785690750533676) (lf 4362592317))) (node (node (lf 794689) (lf 1007709) (lf 3342661) (lf 9445669792535699652622)) (node (lf 25841409253391) (lf 15369543845) (lf 878307491996762156) (lf 8781496952580097933360)) (node (lf 105015911211163) (lf 1076488969238724782) (lf 8456159262) (lf 105015911211163)) (node (lf 1026937276964839618) (lf 2072701) (lf 8264979110216524578862) (lf 1026937276964839618))) (node (node (lf 126455515504802) (lf 8389369933) (lf 3228009) (lf 8707655926492527198244)) (node (lf 131403384971431) (lf 7449976939) (lf 1008911880586788928) (lf 8781587031169715273788)) (node (lf 139100906021037) (lf 111225898279995991998988336) (lf 1135023662652096542) (lf 139100906021037)) (node (lf 14027432133) (lf 2105473) (lf 1080969471201902646) (lf 14027432133))))))
set_option maxRecDepth 524288 in
private def p12445 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14723d2c2c30a3a10041aa85188f4706140e4474984b60a4a245c23509150a0612081e684c70a04127415b880a1d220acc15b04c605621bfc12301530c7c1bf401f803e0c4405444978036125c0da873a86a70d5c1a982c28f4301742ba479f8036125a3cec17b00a917762ec840b0bb90ad615a833a8c831904205863a8f370bac0414799818e041a3bfc77f0ae91e5e0d685f68f2b0ba40414793860202823c8c61f0f1f01742b9478d85fe0c9a3c5c20d06651e2620884050be11e1e2f084030bcd1e16174807e893b12743bc4555834606740cc85548f0702940b447818362069c2b0477f834a182a31fc4130812103c31f436f86de1df617082f28ef3004407387788ef70c54037477985ca01ea3bbc07b05e61dd6241843c8ee70bac03f40a9820202a21aac419095908ae1aa8218841f08ac1a1825307ea095412c8293094e083a129c4b1096611a423b820f04a60a4a3b8c2d705b60faa3b7c08b011e19e23b6c2d90e611dae13b8292846309dc11882928ed30a2c2e4426b84d209ac0b34767802e00e23b2c3d107dd117e14883ed88be0fb2338c0bd0ce11cd613281ce8b9f085c12445cd83d2084a15cc2b906751726026817900a9171e19283e68b8b02bc05e80bb0d89170e05a80b70db916fe1fd874d0525019603280af00e114f605a80bb0d7112ae196832f00510fbe1f78292892f032424b44a1814a059a22fc27100a91096212832687df12ac238433f876a0f0a14ec01b0151087611e821c853310743a941c7836a071a03ac07504cb117c21a404787de114c02383ef0502093c0f0833e808f128429e80470b99092e14e81f6808f172439a85c507de0a1c1508047047e171a023c1e904f6092c1f78287008e16fc2e78299079a09943b04047808e012402a817b0b85172e14784df85ea0152104c23d0411123e1de848e89bb0b7c0ef44a189ba137c25043ef87de172a39ac4dd09be0092253c46908e9128617a858e87df017429e426184c207da184c74b08ce0f341a183f504b2085216ac30706750606026818107ae0fbc1f6827305aa0c2419d449f879a0fd21a8c019005107b60f6835104310096012800889230b6c0ef426584ca12ca247c3cd052d122e18e837e85df0bbc1e3447983d60862230c28705410fde0f4820e87cb0d140d783fa87bf0eb41f1429d88ce11820ebc3df07c9029e03580a680e30b3c038406380c61cd203dc06300f5028603280a08147019405141cf839e075a0ecc1cf03b101be030806e84230a54108429385260a7214bc29707ed016614c805887f30a5c1fc43f5852e0fd21fec29707f9085614a8214841f0a541074213852a084a132c47904c9115e250845688631284218446b894e11aa231c4a708c51136226849089071134241445f889a117a213c48f084d11b624f848a84cb11b4132446b88d609921fdc29707f5076e00681da8e73019439c446f80d611ba394c06b0e51020e034808280ff01a403f407d80d201f2055c06b015502a603580a8827f01b409f473b80d61cea010c06b004101de061807687b70a1c1ed425185160ee412843e587fe0f3421083e505fa0eb41e34459889210a21f9c3f308b1119623c84648e9f01e435642438506090c15044ad876a0f121f8c26b04e20fc2255c4ad052e12ac1fb449987a20a5c0d383bd07ed119e2568466892f01ac3a743bb8932125a1d9c3bb07e10a261d982888ec7090410f44478932111a227c4a5089d112625384488ec30f343a3475f851601523aec04d00a91d46026858e88a70ffc3a2445188a611422c7c291031e01522c6c4b108d312642344285850a0a8a292c5250ea2163c3a1805b0b191d6e00c800885130a24128442d88a610b23acc29107ae06041f6475785a20ce223bc47908ed1d5614380548ea70bf41e4475180ba14923a7c30b01511d36238874b895a12aa3a4c297077a06741fb4747852e0ef40d883f68e7f0ef40ce873e8e8b0a1c15144a5894e12923a1c287083f107c151473f852e0f34202873f07ee129425384ae8e471c8c2524741850a105c151473f880a1cf61e683e480e3003c0384729803603fc3944085857a0212039c06100e51cee185801b019202aa39cc30301ca0054050444b891e112a39bc2e706b91cd600a80df014111be00f873488bb11bc22e473581de02a224ec423085d01d60308074891307f4103827288ff073c12681d8810b0ad4042409f8606027a21dc49d08fd013e0278008851b0a341f644378882020439243f3893a121a0edc1cf059a09340ed43eb87d609a41f941df83a2077a212c4250911108e24f84368103108c21d407780ce03ac03b82ad01011cce16e80cb0e63019c03b472f81961cb603382d300ed10fe24f843e8e57127422c443380ce0b7c03b4315893a10ca010c315004202aa394c31101511c9e193843f093e121219fc28105410cf619e82af067d1c96032801101be01ea1edc41b05450bde17b835a861f0f6c1ec82c285ef0c3c186827285eb012c00442a985ee0aa417a4723894e11ca0f7c1ef04411c860f5823904351c7e1eb80a502fe059a38ec23f0435154e1eb83f0841307ac1044165836a154a053c0a701520134189831504e5058e0b2827102c50cce170830306950ca619483330585038e1b683670e05006600c801d04e5027e03280e302a6027a38dc06100e1) (ReplayFast.packedGroup 6 0x72a1dfc343077a0fd214ac1ad00ba130212bc3d1034e0fba125c6c90dc202cc385424780b6133a01cc1030071085602e84d4835b06b40c281ad042a053c15f813f028a051c3968733077e1eb210ac1ad029e0afc09f82bb000e0adc159821506b60f1c01b8185028a1efc0e281bb01061e643984215883a0f220d6c1ad04960846262805d0a0106b612582ab0e8613140d687410a0906b6278802d00b210ac234842900920f3c0d684fb03d208a413f8210835b0f3c278802d00b2091c281822f0a0e10b425a842b08d20d0c0d683fd0429092e02d824a824f053409381c08497017c267874100be133c1ed80070f0206540a7874902da092c26580070e9209f42688781037a0aac0e882bb056e13641ad81b706861cfc388824d0cc5084614a846b04ae08421a7c3d106860fe21a6c04d036d0aae15584fd00b61322155c7430a260174264424b83a2093a113c34d05560d3a109c31d04fe07a411384650496084a232c31d04fe00f4245846503ed030e0618730895b022436b41fb84e607ec1a844538a92114c02e85d888a71d0c023805b0a91090e3a1845304861d0402382870abe12b402d854a895b0f4c095805b0a920a0c2a04243808e090c02d853e88a7011c1ed805b0a8d0f4e22983d307bb0ffc25643d387ba011c0c283d30d46138c1ff84e507ba011c39681750f39072e0da81ca8d470ffc1e443d38d46100c146c05d0a9507e61e9828d03f11a8e02e85488d371a8c04a869a8bbb06140ae43dd8bba104420285da87570e9c1ee83ab029117ce18383870675178e2f185ed081617ca3bac48305511d6607b87728c070b8c17987750e4917fe236834a88ff005c07e8037047200a2213c00d08fd0f5604582e300221dda132c2e30eed0116213804480330cf419d829107aa00620ecc2cf03b2099403041f5864a07d22aac1e90aa905be0c1816e8bbf07941e4455b8bbe17fc02d855a8bbf156c3a1805d0c05048e20384010b65000e172830301c2000a031c423087e1c941558062823f1b0c35380df0ca1045638686c901c21ab2074c11501d1047608f8047023a048c2d045bd8b7a1d643a1804681c7177c07186fb06c61bf22efc6ff0e0a0dd4384450f8bbe171428786b28bbf19e434680b30cdd13ae3e185df038613b427581748f87053c0dd47c18de21a4404486ac8f7f1ccc0a244678d4a0224344407580ea073a141c343045e0f342458493047b119c3a583f704b20fd2090c283024105d60ba87a3039a06d40048299004604da0b7c12d038902761e7816f013908ae011800884131c2c34880b70d9107b611e820903da08ac19582c28c470edc16883c2886f10dc031449d8c46187431084010c3d01ce24e80728f7b0d9c3c647bb859201ca21ec43d088a000e03d800301411ee620283e68b9b089c2e643ed800e00a2002c005005105de0da817680b301240d2805883bb0a3c0ee431388ae10e2055c3130155062e0c583ff05220ed41f6468580ba1342074c07901d119de33b8685011e199a0bbc12d02ee07123acc05b0a6d1cf60028034892b09e420687ae852f125414b4181852206021fec25907f90f9e1e683e68c4f0eb439e4625876a1d62311c6230c4e10343124623880e100c31147b78e4203f411c41d783ae1d4a22dc2790e790576036815c884f109c22d47af879e0c7c3d7421d83d60872288c1eb0a211ed622b847c847307ac11c821883bb08f40f5822b061e0cac0ee8208861f0c3c13947b3836617821d9c1df07660b5c0ef47b1889a10f224ac1a30929058e036806b02c51ebe0b783e68bd700b42f542a1851e170a123c283048e0a8211dc2870b85048611d82a08153048405444a9877612a23cbc1b10f2d1ea609285b08c0b031c2b345c784fe05c42e3419b815e1a4208cc1a303361812089c1130bda049c2ca4113822604642d8419f8346067c2f8460f8bfa06c43104197832e181c0d1860e832f065c0d686208f070afc15d81d30f510d7615b82bb03a60d721c6c221071a086a15cc241006d0ac600b803484bb06140e641f985620ae20fac1f504ba07e21d3c3a707b9084601682108d7303142b345f9819e0cf22b3c01b005106a60d481ad0366177a0d4c60f035217c205dc6c90d7202ec33a426f84ce09bc02a4555864a07da288c2410f5d05760338144813b02740ae449b831a137a24ac19b032e17e214bc5550a22159a08fc125023e14920c8c191009a0f5c3c142618e961d1a12fc493092a1d2c231829704be0982232c46509351ade035801b0011128633f850f0d6d05f6026817d094114460cb85108f5f0d6410c45cd868616361fd858d0b991e760a58145075204fa019c03303dd1e0625e84bf00111d2626984d50011170e026879c8abf08fc150451f863a0c942a34511832a06642af420f880e083a184c401061106760ce878087cb0ef41f2450f815e170a0adc2750e9101c61e6815a80c3018403844e9876a0faa273c41d0399138627084e90a220c8428f44e189c20c7419284e689c3143c18f84e0849f0a2c12747ad830607323d5c0fb03911ea61ee827286bb0d7411044ef85661cc21a3c347068613ba3d2c419076a062c1f580cf0399057e0af82728a470a440e9804d07ae09ca22fc18f07d5061e1ff82c30f4a103420984070a46141c1da818708bd1e9e02e84d88f4b0b0c3d285010812)) (q (ReplayFast.packedGroup 6 0x1d6432b86ad00af022c031842f00c100b63a280b3022600b414286e0805b015c098812b005a046437a402d81aa0d840a780f901f603b407986570e1a1b24356801506060b940518445089a00b41a5412b80ae04c42b785310ab20534378405780ae06e40cf405787d6015c32b81610e7a05d2089c0b303021b84089812982561874094859e822706040e3811283030604089804d025a0ae437a871f0232160c1b480cf0e15046608c860e85730ae402680f901f60884133805482270f941f686e10226187408d85e0833f1bd41f7819f0f6618821f7c19f0add0fb609c83e5839a0604054807d01961f020c0c18107c90f6e056813a8573092438082b90c5e08a431c42b984921c0411a83da81670fbc3a280b2850b010c01e87010cae005c15c40b3850a02cc09881cc816702cc0dd86f487d714c42ac854f00fa1d3a02bc0570dea00f401584eb0dc10a161fc828507ee0fb41f543f787f20fdc148858f04e20d421fcc3ef0e8a0f941fbc1cd039204b40dd43ef87de1d141f5c5850ade158c0cc83ea87df1d141f6c19707d706dc37a43e5867a0c8438543db849218a4117870087ab09fc1f343cf807a195a1dcc7590f810da62c0831d0af10c861b4863b064218c21b4c3690bae0c742e843818aca12642ae4369863e0c943174349835e123a017c349045200bc2c641a18266139a0cfc19f03421612160c2c705810d0e1b6836883db0d0c24e4019804600620f5c1eb03d90dfe16483d483f307e41f5436981ca1e2a141c20d01ce0a0a1a3c1d3068d0d7e1dc83c4825704ac3d441a3843600c20d0c1a10346153a140c2fd05010bbe37d868901161a920cac2ef0701049e0ca8126868718fc3208411080a18f20bfc17f06850d76043868886870d0c2a943218642114a12fc25f09150a9e11f82a686af088412442d385a60b741e343538f3e02c21a3c22100610d0e0a080d2853f15dc14f805d0c590a7e2bb87450686118414f850b0a12126a1a1c05b0c220cde0c2802900961d520cdc6bd01be193a05dc5a50806167a058c0bb0162066c37040b18a7a02c434042fb83a6086401840bf8a1e0bec19b80b1017e19ca19bc67f017219b217dc50f0b8a030425041ab86ae0bec1d141a986b200c41a940b3816606a42a781ab0b0902ce0d48562815f02bc05942e9860e0e0c39b40b38cf61b8c05b86b4815f02cc34980af0d9502ce059867083071494054c183025a04cc08782e90196009c054879c85d30a1c0c185c301961e72054c2e9015216c402e853285d3149c02e859481531da405485310a5214d4297852d046e101c12d876b0e9a0f92054c05d05d216d42d48337031602a219bc34500ba0f9425883bb0ea2122c2d94309846e08cc2d542e980ba1662166c40d0b750b061b1878c85770c0c07080a0856b0ab415a41578dea1b9c0ab86c885671c8c1f140dd80220b8c06e87768477037c07286aa837b06f429282b3029a0f6c08e813b047606f414b81b70da90ace02d853885570b2404582e305e50a8e21c84310f750a5602f8046852710841da83c685070b943bc87b106950586003803482bf05840af4263805617aa12cc3950bf100e600b8217007109561c885ce8367003c0d9403b84fe00ea0ecc00f03b104260598108848f0b34213423d86ba00c2068c0d10ed9045e08b8111008d075e14c81d6844b100c22d421583461e5a109c2e90791077e147828b03bd06ce167873500c106c60818772835b0b2c38d410981b200543c940a98b62048c2da4079815201e433b808d012219f2054c0a90d36024c04b869e8153199c33280990cd501e6043808b095900ee1148554806300c43a1803b035a130401882ab07b6136429184d509a213142048343045e04ac14184c70a46135420481d104c6009c26584b904fa05c418f80a909521ee201dc05b0076141c3a18030807700c4143805b00620aac01d807907fe105c20d85050a060d0c016822f0612124c1094079854600c201dc41f0063042428e8109099e0aac15d8007056e089401d835b006200b401b8659036213d2018c2bf05820acc15d82b7021200ec28a8187042a140426781ad09ee0aac0c981b509da13d401883bd0b9a0a84286403b844a042410a8501035a13dc26782ab0576001c15b81b3036a13b401d835f09ea01fc018864700f2136a0d9c109042a140411281ad09ee133c15582bb000e0adc01b802d039613b41af81b30cb1089608482150a0206b427b82ab000e0d041a183490a2a13b40da83cf026200dc08542158212091a109c37f008e009c10984fa841f089413b825504b20a4c25383f682130a540d682ab000e00dc107834702120d04155822d00ba131c26a84d908060f3411e4109842a1e9c02e83cd080608b426384c1047a0d2425d83ed025e042211ec27703d2094c11e83f508e209541494109814a04240da8336868f083c0d6805d09821054312420f8556083c1a3829b0492001c01b82ab045a0aec15b868506b619741a187a6868f00b419bc05f0989083e14d8249000e00dc15582bb056e0fbc1ad8337005a131c26884d9041e135219bc2b305760cdc116865b0cba1384342834706d204b432543ef853609240038037055608b40d682bb057e0b0415b82b30832148c26084f9005a061c32f43cf856e020a107c27703d20f34107429585420a520e5c131083a) (ReplayFast.packedGroup 6 0x86c1ad4039819e0e1c07e8136803f002c001800d01e21e7a00ac0150017000c00680010e16002c383801f0eb200e200fc01f0d22032c00e86c9058e07c43ac86ad05c6012c09b83610c060ac432b404b819610cc37c87330e1e1d64356801d0d9211fc32b87250872115c025401f83e21d64356808b0eb21ab4171801d0d9202dc18082c7086e195c07e8767042e1c041ba83270ef6121a005c003001a002c356870b0e5e0ee43978691003a1b2405b801f0cae018c217806103c61be200fc38b01fa060c09c401d81e20c4400f400b800600341c5800101ee009c09b400380060344001870d00021a440058707003a1ab410080450e0211741b684810555011616481f1040a1be400781ce803b1c3400587070d220b24001800d000207c400e86c90402081438086f9001e073c22a846d068600b432b401d803a000a005c00b00061c340068001072a1e5410082070e0211e409b87c108fe195c10682a50b5e08dc2d6401d801a03ac3cf400b8006033c00640038e1a0034000870b000602b400586c9016e1a4439787310e0e0ab4162801d010600e601c86ac803b1c2c386870701061ab408a801d0022195c11c847f0ecd002e056870b00161cb439880770e0e0abc16286ad08de195c00880e7003a00e604886f0803b0d8c132400b8e161a4414780ad0036029c07586ad01de195c3e082cb05fe007437c800b03fe0d9c380401d801e01ca005c1ff00161c041418656801703bc00d8203014d000e386870b05fe003400081f1003a1c1c170836305821214243843f08da1cac001800b0d5a00e436481150e720aec1a586570026082c01b403981860b7416f870f00961be2005c0770d921ce432b80f500f9000e386800103e20b04242843f08460034348800b0d921ce432b802d0d5a022c001402d81ea08e43b3400b800207c41608487062a1a4401686ad011606b40058660805b00340758085003f031414e401d801a1cbc385870d00021a440f882cb03ca078c38086f90f7a003c1f981ce803302b4398400d80320344006401980720064380800d0dc21a44016870706f6007405680b10e52007c3cf86ad0cae03541bf402d8d22003401c830700020b9c1c1802d015a02c400f872106b500e600c800d00020bec01c80ad0eda02b438686e103e21a4405882050df2003c16780410e0e02540e787b506dd010610381fd0e76057c185806b0f3e006c10287950216013c24483d707b21d5c0f5803680730034068801d801a1b8400081f10d2200e43838095003900e6348802d8dc2003400081f10f2a1ab4043801d840a06cc37c4019802a003601c87010e16003438382c70dc20ddc05e800103e2006400e86ad011e0b8c01680ad0496007c12a402d808200b432b86c9018e007a00ec70b0dc206c4175865700fe03fc364824b0039006601c82fb0dc202f40338019002e002201cc00d017a00043858707058e1b841bb81f103fe00e402280ad04961ca400f86ad0cae023c06e404b83b61982022c2c70dc20ddc0f8879b0d5a023c171802d0d92031c29240398df21c1c386839f0e161b8401c80ad039a047201cc2c70582121c395812a801b02f4006872c805b0c0406b84250879007618087270211006612a8700802b0804000400d804e0006016800d000200540898690802b0004067802900321c1c00e801700961ae4364801500720e1c2fc82b50522086c17b403985921c0432b870d06da08340728333091a10ec059877c80330e541688018802b00040678029002e195c00e86b90d920a6c1cc81e5030200e42fc82490e0e1dc411086f90eb2003c35682e305461c92000c0d1002a1c0437080010052005c12a4001802a1c0434886e1015a032436480650e0e0dec04a80450df2074416b81df000201d43564001812a035c000407580d2137a000c2c905c60aac23d847d084610c403d80010e350196056809303c61be4022c2330365005634886e10632088c0f28707012a00542b380290d9202c40098017008a195c38680d9070a0b5419e877100c9005614d81e50e0e02541118319015a032436480450e1a0e142e7865703c2036400a80658df201940ec81b3085e09d40ad843f08e60284231830503ed01160f28707059202540f0836f0df211f421880648073033c1cc801900510036016803900ea032c39984330e1e1be4330824d048e003402240758e161a4404c80db0d22060438086b90d9202dc16581e30df2003c0f980748303079406dc7070167025c37840998e161ae436480b705960a6c04c870101b61c1c1ba8309073a1d6435682ab08fa10c403740998d721b2405b82cb03ca1c1c0f086f90166018438684350906060201cc02d0dc202f401c8099037104ae0e7800d0cc102660f2870701321bc201cc29b00721c0430286c902560e94184412b8e021b8438581e30df20c240f983a1025608b42c983590b4d00e637086050496079401c83ce817b1b8434880bd0127024c37840bd8e161b8434880bd038d09560208656838f1b840dcc0430e0102f605e81e103ca1be4383806106ee067e3ba843481b7078c37c81f3036500e63858707058e1b841bb80170052031c3648301033e1ab401c870d073e0dbc17080db049211ec10585fe833f035c17182f3090610f20c0c3630ef904ae06c80d70cae06c4356411385b2033439840b384aa))) (q (q (ReplayFast.packedGroup 6 0x5340e040378e96123a01ac143015d00b6016877f0c0100b610a819d0aad005613e87ae80270c741ea4011831a011a005c27f053d00061e487950002002c0e64001801600dc000802d002600540f6400b8002004401c8035060e00dc01e8045001500f616c80cd067e0ce201ac037006900e601b800100220c1c16882e905ce0d6c3db80cf0be500de008800107060f22019c017006d007e0e981a280230f2400f80110002125c0e4401f8002007c0648010803f0bf400082d10022007c15b803305a20c2c020833a80670bf409d401f83da0c2c035833b003e012c1944011802200b60688000803f0ebc0fc40118022007c0e6400b8316002a00fc01f005a00e4005402d80020e541e4401f805a007c00080cf026e011401c8259040200ca01cc18b002100ce23f80b3007e191432180890c9d007e00f802d839a004200fc001072a0112008c01f0026004400f81ed0002005601681e5007200cc094811d06fa08cc19a801480671a740198678803f004401e801f010a00041978073022e1a7435980e10dbd00f600f80850022041c00b84ab0001007e0088001005a0e4c00f80398db20d74352402d809e1a743b786da803f004411182fd074500460008011019e04d2008c035002204bc23f401180f6004400f85e3005a104c20485f0803f000400f832f0269004e0098039082610242da40398b62102c2dc4011802200d600080cf027500460008395025e004432286430ca2022c042832d05220d441f483c0802300041cc839506c201ec01a803900221aac382837f0d1d00461b0807b00220d84106803d0ec616b201ec20d0816089c246843b01020aa43bc86a680730d8403d859f0072004635286890df600441648264807308cc116859b043a167201ac001072a0e6401f82ee8067022404386d2805b179c20385e0802b18d430a840b0c5d002e0058014802716842cf84070b49002e09182cd0b6900060058027007a000401c8759000201a4005828f007200b41a384de800300e40058027002604dc2748013000200e40378061003a01d401a803280c301bc030803909d20004005802700261eac1e98077006a01d6022801480df018401c806f01da0722037c03900de1eac030406f8016000401c802707a601bc23f810c80df03e404881e500e900ce38183650e09002e019800b0072032c00981368067002c01c80cb002601bc124802902760264019406f8072002c06584330e5e079a01ac36b06e61c22005c03500fa002a01ac039006a004c00580f701ea028201ac0390002002c030807d025a03ac07a808f07a5002e01c80610146002c01a81e5012900d601c8001015202cc1bc868d00fe1aa2005c0610072028c05480a70072028c0498013018a008c059800b006a02cc0378083011200fc322400b801617a2059c4670dd5028e0498013026e00e2049c061002600e40968093049200a43d58032814309bc1ab4093814200e403080010f56024a050c0a1002600040518015014f079402240a380720184096800107a611fc35c808e814301840c58000813303ec3d14095808a02a2030c01300c1024e04986ff06ca1bf2049c37106f21c22047c09100e9004e01c801307160f22009c013048a0bf41ce4045811e011437680890d1501be0cd86a0802701bc00980390e660e2c1e1406f800200e4009806f02660e4400e83d300ea0f4c0148017012300fc053406f800200e4037801280ef0284381406f8eb213a400e838b00ee0d84158806e810b025405d8411080a16d2037c135015a007c08f8083008a0b240cf806e80ef13a41c583c301fa007409783d3014e001406a838b07220d8404281a90762124403b408581aa0d8416d807780ee0262041c66f0cd2037c3214045808a023a03ac0750df901ce2c8859708161652009c4e900250116048808b0d05004e00980390e5e1ccc1e14013800200e4042809305fa04bc1e9813101aa0d84022847f014e020c0868029002606dc0a7809900e60c9418d8323012a028417182f1011611ec337843f0145028634580b70d850266381868d06fe1aa2041c2130105024e04280010072028404c82fd073a024c1e980a7048201f40e4807b037613ac059840300ba0592059c2630aa1029e3298643016e1922050c039026602660428001012601f403d801e812b16cc2dd840b0b45007e00f87890bde102c2fa409385fa0e741208766811f1a9c33480970d41021635c803880ff0224377407b80f61aac34c80e50c8901ee03d823b01c2195203bc12f02620f4c022807503e601da03dc6c701ce192203bc687016e1afa03ac6c1016e1a22039c669016e1a62030c061000100e627480388097061c025404f809e021c047868a809f19a404a86a6807b1cb40274039800200e401e406584a21372027c73105ba0f0a01cc039009e0bf41d240638b3e0174295404f87120f2201cc745009e00e4000406189d207b201cc4e90071012e281852108161452022c04b0089013e17e839e802b16dc00a85b08097012c31984050c61012e208840b0c6d011630b86190806184a01ec1cd0e8a07b201cc1cd03d9007e3c385e4802b100c2dc400d815a159a005c2330bd9000e01e86528003002c0688003001a0ee40058003001a000400a801f0d921d64356869103fa00e432b804b0e0e0b8c02283130e49012e183838705ce) (ReplayFast.packedGroup 6 0x8c3968141078d00be2ee8059005e09a401e402f801601f4029802e80ab0a4402a80d10e620b741f8400180021c2a003c007011101f6003875a80f7001c1874075800e172a02cc00705e9014600382c28013001c00440238052002c0118012806b014401a8229045a18ba028c22f046a08dc31440358c7208cc3154031865e004a013c027002500a606980bf0025008e0e18080803f008c009401582fa004a003c2bf000e0a3c00a85c3027d005600382a1000e009c00f828f0f0601442778044800f00c400a82fb047e001c014800b0422016c02f84ce803f0ed402c4015800e00a400a8031057e007c07e82170206041408080350a460ed403a403580620d642308011001610840f6807b00fa00d203dc6e50d5e1bcc3898129011a0c2200fc01f0062074c38e801500620d6400380290016177c0f2829280eb04fc02c401580620744140807a8027004c1468014808f0a2c01ec01100a9004e00982510105004e009804700be0052012c25b04ea0212009c01500ba023c23a83bb08e61294238874b004a0ef401e8179002a09d41e9875108a60f342478349093e064c29b834100ea072c0e28547021e0efc2a082390a7e147c009808707c5023e1e9801502b600f403ac01500ba08dc119822d009a150425b84b90a8e077429f403d802a01d401283bd007a005412d827507a6069c3b2822d002a01742a0801504ea096c1de83d3034e1d94119805d0a7e151c00a827504b60ef41e981a70eca00fc02e84990962111c11c83410a2214940748536804b009400a403d802a009401e801500eb017429d403d877a005412d827507a60252012c05d0a71005600a803d008e0094143805504e201d42ee812100621d6a03ac015007a0cdc023403d837a005600a8011005f1e741698730802b13941e980150b82023c0da85bd0bb60ef415085c30ea21744158826708a600bc03a85d30bae0e3401e408f82f20a842e1856704d5005600a8046810f0eb41f081948107020c02d85428107011c04187430ba9020e02e8542810308240408697017219d2040c0b501821b42005c7a5001501de026816680eb0c7411a81af02360d141de825e805f06bc017400b80160186143855f0062018402482f48017002c03a84f509e608aa03ac00b00ba12f425f822a801701d400585190a2e08aa005c189034201d4013808700161334267822a801701d403b83cd025a06240bb81cd07fe1d8425784a504a2002c2ee822b057e1454286813f063a0f7c02c40778a3a146c115407580ee01740c4858b09a613540d0858700ea08dc0408381096611dc0ad80890afd02061de8769004e05dc2bf80810aa2096c047407780ba02440c481a1077a100c128827901261774043816f0456009c0c984c1099601dc0414095846e095a049c177010d024602e84d709b208aa047c345035e16fa044c2f50ebd021e0c485dd0342008c03d8008810b0c7415982308107096c3b2408184ee09d414f4077846601da03fc6e902aa1b3203ec26b0eb901ee0b0823c80ef08dc2bd407580ea162c203858680eb1034201858880e71c4c0a986ce80df00443ce4061804a1d5202cc011028d013e008814a809300440ae40458b861e7201ec5dd02e900e60088144805b00441d9400187fe0002008c18f00220094024805f002206143c74011804a00b401c8011008900e6008802d004a0614310401580b61512008c02d030a004400a805b00b100460c2814f004a00b401e801100720ffc3a9403984a2013c02d802502d6156424c84b508a200e4298404f804a05ac2fe861b093209f425784a503ad00f60cb81990add00b60bd805f005a01740c28560805b06340168185052900b60c2802d00ba017c2ba402d815a053c0c2803d036e00440b5804f00ba00b2027c40304f2069c24c84af0892129411283e7075a0c641e283c7029204f40ac839b013602ba016c05f0aad0046012802d002201260c2861f00b6160a008c025005a00440c28621004a011602d8584802300b40128185002200de2c0805b0c39004601681850022009421081ed006e016c00ac025009100460168185004a10840f68037002a016c0084015805a02b40278025030a10841af802d03da005201bc02500b201141af857d04fa1ebc251874b006d0166012817b0ac500de24c8558802b00542fe84a3034e00da00ac047002a186a016c185005a017c3c7402d80be0614016806f005a00940f68059079a09e40b5818d00c2011c18f83e709461d2c3a3817b0ac101be0bd860880c305ec2fb405982f6182a016c185029e09e4012816b084207b40db802d0f42063402c85710ab61d8425783c5094a189a02cc047092a0c7c25187150e960cf4311833909320d3c18382390bf5013e02d840f04a200940b580450afa14c413e85590f5e113c093404b80ba1582024c17b0c0d0116012818d0a8901060d280490056027422c8058802710040094025804a1d1201ac297005900960c28041004a11840bd841b082e0a1c2af81e5006206dc0168034801709f40054041883606140c7817b08c2010414b81b7006200940f28034804b063c0bd802500830a1c090818d008100f60a1803c808300a41a8801703de0c341d383ab007b1cb41e34035830a063419e824302761adc01a83c6804b00c40c6846100a20a1c0fd802500ce0af41d54039824a)) (q (ReplayFast.packedGroup 6 0x5a003c0150016003c0308047000e005e0108092800f004c003806100920f3413f801f00220f8c01184a300a6098404140138026016c02f8061002d004e03080190025008602e80768033017400c400580420012011c0250009007e18e80048033014404e401780a215e2009c0510135003611a8004800f1004002400180a200140138000800b0144030801b000a004c0038049001a15e42c28559079a01c425784a50b8e0282003c061001a001c2c1401380be0012006c05b000b018400280830152014c030801b00ae001c046848f095e1294052800d00230eb40278019078d0036028806100ae001c04683cd013609fc052801b07c60c94050400580ba0184002800700dd001600884710e96001403a801b00ce0d2403d400580ba0034002401180a2027411980a70036056c0018076801b0144006806f013a08cc00d825100ee056c239846303ea00ec0ea8041012d0016028805d013a08cc00d8005049e01dc0ad84710e96004403d849900cd0046028801b00ba02741198005049e01dc0ad84710e9600fc01b80670022064c03d848f00de007c1488017002500460118010800b014404e823304ee018400d8029000a025c1a081e9041e094c03383f507f60f2c1e88193002100a6030803d0009006e030801a80430d8402c4007800e0082013c3610059007e0158020802f00a401840158ea200c2009c02f0061004600a8030801f0134018400b80c2007a002c1e100aa0014010800f046a08dc00580f903c6009c01a809b043200e4044826d0c6200cc00a8042801f006c0088055000a011400780848023015400580ef01f2078400b87190e2601cc367809f0886112c00881728017012c02a800500c20194005801b03c20114009808503c601a2009c027002501a634a86b101161c5a032c06100aa001401081e1046a08bc11b821f004e18a202cc2890109015602281e3001601e4025c069014101160138064807f0014010401d80da01ac00e8031007e01140a981510d750116036806b003a00c403f803e806f00dc018404382da00c201cc01303cd00c601c806100610106140802080730a6c02f8038807b0d640104031810e016c2b1402f801a0242016c00d008100ae00680308053003404a402180c20154015805d0101004e148803d04e20a24016400d808a0084009800c80430344007401f8086016c0254007876a105400d845f00620344022800680370ffc1e482fd005d003600d80990542003200dc099001a0a3c00d802900b20082004c01f00920022031c0590079006604780a08017018400c800a80030c7c000400b8016018a051c00b014500e600580388157002c1a640a980160462053c00b0985029600584fe813b002c2b4409b8016184a04bc00b0ad5024e005861a811b002c30f40878016181a042c00b0841020e005856e8103002c2b8407b8016155a03bc00b0ad901d6005854c80df002c2b94067801615d202bc00b0c41014e00585fc80a30124037400182e20002022c00b008900be1ee802e8087002c3c8402f801607b2011c26904e200f2005c299005e002c0118083036a0272008c01100a100a6008802880270044009403f8022055a019c01101c500760088162802f0044380400f876a013a003c01101620034008807701621cec103820103fa0d4c1958011016201ac0d5804d00f5000e00880068003004400086dd0006004400b800f0e12085c01940178022010c000c053008a004400b86a9001e1c2400e86fd007e194c07e876700ae0e3c153800080af004400b86a9001e1c2400e86fd007e194c07e8138803b0044046868d001e1c2400e86c500ce194c00881e503c21c0c02b86f680cf03f410b8766802f004400787590e11003e008800f0dba005c001400f80ea003a00bc00f00ce005a03ac053008a0232021c0430df9003e0248017001d01be0088074801f004400780030db9003e00886530d1a01bc04386c50e72110418a80810dfa079438181e10dde0b2437b8097001e1c6a040c01100de194c04386c50e72111422680e5060608341a1870301020d84002834b0f0a0b94354408180de0d040138061013501be02280538022014c3a280008047008c12e40518e2606fc38040218042024a021c0430db9012e02f8582808b021400283da8053019c03580288073012c3034005800a0b4c00283b7009d006602d805f0a6100160408019008a0204002806f0022013c01c83a90b8609a413381a9014a1ae418b826b00a203cc17c82ec808b020400c8044814b0e541cb83c881471e8431040a1803e002204ec011013a014c0e4409d80220712011c41d00450266008802880a7107404c80528137088c10f8034813304c40114045851e0112049c09304e500962068024808b00440224017802e002202ac05f0055004e05680548017002c009409582fe004a049c0ad01550016056800481230644009408f815a1cb2010c0ad0041023606580128113033c0094087818a004a042c0ad0269020e0568136810304bc00940778662004a020c0ad067900de05280128057156c0158037008206d401187a2808300bc01b402b806e002c00985ed022201dc31d82b10b020104015860d05420cf419081370c9901f602c858e80ef0d5401b4053801604da011c41900160ffc2ee802f02f201342e4807504d20cf42b3816900ee) (q (ReplayFast.packedGroup 2 0x133403140018002002a002c05b0005000600180010011000e03080a3003601840038003008e0014055801c800f004c006801b000e003c00a8061014a01f4009800f04f6018400d800707a2012400b808d003e014c24c84af094a00441f140178026003400d8007002b01740ad84710e96126403d400f80c2) (ReplayFast.packedGroup 0 0x500020a44001806100be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12445 : (runProg 5 (evenMask 217) (s12445,get4 s12445 0) p12445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h76 h78 h84 h90 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u124 (R u90 (R u76 Z1455 76) 90) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u75 := (R (R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92) u108 108)
  have u105 := (R u107 (R u75 Z2234 75) 107)
  have u111 := (R u107 (R u75 Z2237 75) 107)
  have u99 := (R u107 (R u75 Z2239 75) 107)
  have u123 := (R u107 (R u75 Z2240 75) 107)
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have u100 := (R (R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72) u84 84)
  have u11 := (R u75 Z512 75)
  have u73 := (R u107 (R u76 (R u75 Z542 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z545 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z548 75) 76) 107)
  have u36 := (R u100 Z1837 100)
  have good : Claims4 f s12445 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u70 Z1985 70),Z3266,(R (R Z5671 u91 91) u127 127)⟩,⟨(R (R Z985 u67 67) u84 84),(R u109 Z2356 109),Z3799,Z7433⟩,⟨Z1190,(R u49 Z2688 49),Z4572,Z7786⟩,⟨(R u78 Z1555 78),Z2866,(R Z5303 u79 79),(R u78 Z1555 78)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2048 u99 99) u111 111),(R Z3314 u127 127),(R Z5782 u127 127)⟩,⟨Z1065,(R (R (R Z2483 u80 80) u108 108) u111 111),Z3868,(R Z7522 u92 92)⟩,⟨Z1216,Z2750,(R Z4720 u127 127),Z1216⟩,⟨Z1581,Z2890,(R Z5378 u84 84),Z1581⟩⟩,⟨⟨(R u8 Z363 8),(R u100 Z2081 100),Z3521,(R Z5871 u127 127)⟩,⟨Z1113,(R u113 Z2520 113),(R Z4212 u79 79),Z7599⟩,⟨(R u90 Z1342 90),Z2787,(R Z5215 u79 79),(R u90 Z1342 90)⟩,⟨Z1647,(R u124 (R (R Z3099 u108 108) u123 123) 124),(R Z5449 u91 91),Z1647⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2309 45),Z3671,(R Z7264 u74 74)⟩,⟨Z1161,(R u49 Z2576 49),Z4340,Z7659⟩,⟨Z1507,Z2840,(R Z5258 u79 79),Z1507⟩,⟨(R u100 (R u68 Z1876 68) 100),Z3176,Z5546,(R u100 (R u68 Z1876 68) 100)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z1990,Z3273,Z5713⟩,⟨Z991,(R u109 Z2361 109),Z3817,Z7455⟩,⟨Z1198,(R u113 Z2713 113),Z4626,Z7791⟩,⟨(R u78 Z1559 78),Z2872,(R (R Z5309 u79 79) u127 127),(R u78 Z1559 78)⟩⟩,⟨⟨(R (R u70 (R Z296 u66 66) 70) u72 72),(R u8 Z2053 8),Z3462,Z5818⟩,⟨Z1091,(R u49 Z2490 49),Z3877,Z7535⟩,⟨(R u8 Z1220 8),Z2768,(R (R (R Z5196 u79 79) u84 84) u91 91),(R u8 Z1220 8)⟩,⟨Z1586,(R u113 Z2928 113),(R Z5392 u84 84),Z1586⟩⟩,⟨⟨(R u45 Z634 45),(R Z2099 u72 72),Z3591,Z7098⟩,⟨(R u70 Z1131 70),(R u49 Z2526 49),(R Z4228 u79 79),Z7604⟩,⟨(R (R u90 (R Z1357 u74 74) 90) u92 92),Z2807,(R Z5220 u79 79),(R (R u90 (R Z1357 u74 74) 90) u92 92)⟩,⟨(R (R Z1674 u80 80) u92 92),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),Z5467,(R (R Z1674 u80 80) u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2316 109),Z3684,Z7402⟩,⟨Z1173,(R u113 Z2605 113),Z4364,Z7711⟩,⟨Z1517,Z2844,(R Z5269 u79 79),Z1517⟩,⟨(R u45 Z1892 45),Z3189,Z5562,(R u45 Z1892 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2018,Z3280,Z5762⟩,⟨Z998,(R u109 (R u78 Z2365 78) 109),Z3825,Z7460⟩,⟨(R u8 Z1204 8),(R u113 Z2720 113),Z4644,Z7800⟩,⟨(R u78 Z1565 78),Z2876,(R Z5330 u84 84),(R u78 Z1565 78)⟩⟩,⟨⟨Z320,Z2063,Z3489,Z5830⟩,⟨Z1097,(R u113 Z2508 113),Z3884,Z7556⟩,⟨Z1236,Z2776,(R (R Z5203 u79 79) u84 84),Z1236⟩,⟨Z1591,(R u124 Z2975 124),(R Z5408 u84 84),Z1591⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (R Z2204 u74 74) u105 105) u108 108),Z3619,Z7140⟩,⟨(R u70 Z1140 70),(R u113 Z2549 113),(R Z4240 u79 79),Z7629⟩,⟨Z1467,Z2816,(R Z5233 u79 79),Z1467⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u45 Z3121 45),Z5483,(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨Z906,(R u109 Z2327 109),Z3758,Z7415⟩,⟨Z1178,(R (R Z2649 u36 36) u60 60),(R Z4476 u91 91),(R Z7740 u92 92)⟩,⟨Z1534,Z2848,(R Z5273 u79 79),Z1534⟩,⟨Z1943,Z3209,(R Z5580 u127 127),Z1943⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z2043 u99 99) u111 111),(R u124 Z3303 124),(R Z5767 u127 127)⟩,⟨Z1007,(R u45 (R u43 Z2395 43) 45),Z3830,Z7492⟩,⟨Z1210,Z2734,Z4704,Z7841⟩,⟨Z1576,Z2882,(R (R Z5358 u84 84) u91 91),Z1576⟩⟩,⟨⟨(R (R Z349 u67 67) u72 72),(R u100 Z2076 100),Z3500,Z5843⟩,⟨Z1104,(R u113 Z2515 113),(R Z4196 u79 79),Z7577⟩,⟨(R (R Z1252 u72 72) u84 84),Z2782,(R (R Z5210 u79 79) u91 91),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R (R Z1623 u79 79) u91 91) u127 127),(R u124 (R u90 Z2988 90) 124),(R (R Z5414 u84 84) u127 127),(R (R (R Z1623 u79 79) u91 91) u127 127)⟩⟩,⟨⟨(R Z750 u11 11),(R u43 Z2222 43),Z3635,Z7149⟩,⟨Z1151,(R u113 Z2555 113),(R (R Z4252 u79 79) u127 127),Z7654⟩,⟨Z1487,Z2823,(R (R Z5253 u79 79) u91 91),Z1487⟩,⟨(R Z1755 u36 36),(R u109 Z3150 109),Z5501,(R Z1755 u36 36)⟩⟩,⟨⟨Z941,(R u45 Z2332 45),Z3763,Z7425⟩,⟨Z1182,(R u124 Z2659 124),Z4540,Z7781⟩,⟨(R u78 Z1548 78),Z2854,(R Z5287 u79 79),(R u78 Z1548 78)⟩,⟨(R Z1969 u6 6),Z3235,(R (R Z5662 u91 91) u127 127),(R Z1969 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u70 Z1987 70),Z3267,(R Z5698 u91 91)⟩,⟨(R (R (R Z986 u67 67) u84 84) u91 91),(R u109 Z2357 109),Z3800,(R Z7444 u92 92)⟩,⟨Z1193,(R u49 Z2694 49),Z4576,Z7787⟩,⟨(R u90 Z1556 90),Z2867,(R Z5305 u79 79),(R u90 Z1556 90)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z2049,Z3322,Z5784⟩,⟨Z1068,(R (R (R Z2484 u80 80) u108 108) u111 111),Z3873,(R Z7526 u92 92)⟩,⟨(R u8 Z1217 8),Z2753,(R Z4732 u127 127),(R u8 Z1217 8)⟩,⟨Z1582,Z2891,(R Z5380 u84 84),Z1582⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R u100 Z2086 100),Z3522,Z7073⟩,⟨Z1122,(R u113 Z2521 113),(R Z4214 u79 79),Z7600⟩,⟨(R u90 Z1351 90),Z2795,(R Z5216 u79 79),(R u90 Z1351 90)⟩,⟨Z1660,(R u124 (R (R Z3100 u92 92) u123 123) 124),Z5454,Z1660⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2311 45),Z3672,(R Z7269 u74 74)⟩,⟨Z1163,(R u49 Z2579 49),Z4350,Z7663⟩,⟨Z1513,Z2841,(R Z5263 u79 79),Z1513⟩,⟨(R u100 (R u68 Z1879 68) 100),Z3179,Z5547,(R u100 (R u68 Z1879 68) 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1996,Z3274,(R Z5716 u127 127)⟩,⟨Z993,(R u109 (R u78 Z2362 78) 109),Z3818,Z7456⟩,⟨Z1199,(R u113 Z2714 113),Z4628,Z7793⟩,⟨(R u78 Z1561 78),Z2873,(R (R Z5312 u79 79) u127 127),(R u78 Z1561 78)⟩⟩,⟨⟨(R u8 Z308 8),Z2057,Z3464,Z5819⟩,⟨Z1093,(R u49 Z2495 49),Z3880,Z7536⟩,⟨(R u8 Z1221 8),Z2772,(R (R Z5198 u79 79) u84 84),(R u8 Z1221 8)⟩,⟨Z1587,(R u113 Z2937 113),(R Z5393 u84 84),Z1587⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R u45 (R u43 Z2103 43) 45),Z3602,Z7112⟩,⟨(R u70 Z1133 70),(R u49 Z2529 49),(R Z4232 u79 79),Z7608⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u92 92),Z2810,(R (R Z5221 u79 79) u127 127),(R (R u90 (R Z1359 u74 74) 90) u92 92)⟩,⟨(R (R Z1676 u80 80) u92 92),Z3105,Z5468,(R (R Z1676 u80 80) u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2317 109),Z3735,Z7406⟩,⟨Z1175,(R u113 Z2614 113),Z4402,(R Z7735 u92 92)⟩,⟨Z1519,Z2845,(R Z5270 u79 79),Z1519⟩,⟨(R u109 Z1918 109),Z3206,Z5570,(R u109 Z1918 109)⟩⟩⟩,⟨⟨⟨Z194,Z2020,Z3284,Z5763⟩,⟨Z1000,(R u45 (R u43 Z2383 43) 45),Z3826,Z7464⟩,⟨Z1206,(R u113 Z2725 113),Z4656,Z7807⟩,⟨Z1572,Z2878,(R Z5332 u84 84),Z1572⟩⟩,⟨⟨Z342,(R u8 Z2064 8),Z3491,(R Z5831 u127 127)⟩,⟨Z1099,(R u113 Z2509 113),Z3885,Z7569⟩,⟨Z1242,Z2777,(R (R Z5204 u79 79) u84 84),Z1242⟩,⟨Z1592,(R u124 Z2984 124),(R Z5410 u84 84),Z1592⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R u43 Z2212 43),Z3620,Z7141⟩,⟨Z1143,(R u113 Z2552 113),(R Z4246 u79 79),(R Z7643 u92 92)⟩,⟨Z1468,Z2817,(R (R Z5234 u79 79) u127 127),Z1468⟩,⟨(R u113 (R u65 Z1723 65) 113),(R u109 Z3137 109),Z5489,(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R Z907 u26 26),(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3759,Z7419⟩,⟨Z1179,(R Z2651 u36 36),(R Z4494 u91 91),(R Z7747 u92 92)⟩,⟨(R (R Z1540 u14 14) u26 26),Z2851,(R Z5275 u79 79),(R (R Z1540 u14 14) u26 26)⟩,⟨Z1955,Z3210,(R Z5583 u127 127),Z1955⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z2044 u99 99) u111 111),(R u124 Z3307 124),Z5774⟩,⟨Z1042,Z2435,Z3831,(R Z7502 u92 92)⟩,⟨(R u8 Z1211 8),Z2744,(R Z4706 u127 127),(R u8 Z1211 8)⟩,⟨Z1578,Z2884,(R Z5374 u84 84),Z1578⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),Z2077,Z3501,Z5864⟩,⟨Z1106,(R u113 Z2516 113),(R Z4200 u79 79),Z7587⟩,⟨(R (R Z1253 u72 72) u84 84),Z2783,(R Z5211 u79 79),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R (R Z1624 u79 79) u91 91) u127 127),(R u90 Z2990 90),(R (R Z5417 u84 84) u127 127),(R (R (R Z1624 u79 79) u91 91) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R u43 Z2243 43),Z3637,Z7159⟩,⟨Z1152,(R u113 Z2556 113),(R Z4296 u84 84),Z7655⟩,⟨Z1488,(R Z2834 u127 127),(R (R Z5254 u79 79) u91 91),Z1488⟩,⟨Z1756,(R u109 Z3151 109),(R Z5502 u127 127),Z1756⟩⟩,⟨⟨Z959,(R u45 Z2334 45),Z3793,Z7426⟩,⟨Z1183,(R u100 Z2660 100),Z4560,Z7782⟩,⟨(R u90 (R u78 Z1551 78) 90),Z2859,(R Z5288 u79 79),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u70 Z1973 70),Z3236,(R Z5665 u91 91),(R u70 Z1973 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u70 Z1988 70),Z3268,(R (R Z5701 u91 91) u127 127)⟩,⟨(R (R Z988 u67 67) u91 91),(R u109 Z2358 109),Z3810,(R Z7448 u92 92)⟩,⟨Z1194,(R u49 Z2700 49),Z4584,Z7788⟩,⟨(R u90 (R u78 Z1557 78) 90),Z2869,(R (R Z5306 u79 79) u127 127),(R u90 (R u78 Z1557 78) 90)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z2051,Z3328,(R Z5785 u127 127)⟩,⟨Z1070,(R (R Z2485 u80 80) u111 111),Z3874,Z7533⟩,⟨(R u8 Z1218 8),Z2754,(R (R Z5193 u79 79) u84 84),(R u8 Z1218 8)⟩,⟨Z1584,Z2892,(R (R Z5381 u84 84) u127 127),Z1584⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R u100 Z2087 100),Z3525,Z7086⟩,⟨(R u70 Z1124 70),Z2522,(R Z4216 u79 79),Z7601⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u92 92),Z2796,(R Z5217 u79 79),(R (R u90 (R Z1354 u74 74) 90) u92 92)⟩,⟨(R (R Z1672 u80 80) u92 92),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),Z5465,(R (R Z1672 u80 80) u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2312 45),Z3677,Z7399⟩,⟨Z1164,(R u49 Z2588 49),Z4352,Z7666⟩,⟨Z1514,Z2842,(R Z5266 u79 79),Z1514⟩,⟨(R u100 (R u68 Z1882 68) 100),Z3181,Z5549,(R u100 (R u68 Z1882 68) 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2006,Z3278,Z5743⟩,⟨Z994,(R u109 Z2363 109),Z3821,Z7457⟩,⟨Z1200,(R u113 Z2718 113),Z4632,Z7795⟩,⟨(R u90 (R u78 Z1562 78) 90),Z2874,(R Z5317 u84 84),(R u90 (R u78 Z1562 78) 90)⟩⟩,⟨⟨(R u8 Z309 8),(R u8 Z2058 8),Z3467,Z5823⟩,⟨Z1095,(R u113 Z2506 113),Z3881,Z7538⟩,⟨Z1229,Z2774,(R (R Z5200 u79 79) u84 84),Z1229⟩,⟨Z1588,Z2946,(R Z5398 u84 84),Z1588⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z2175,Z3613,Z7114⟩,⟨Z1134,(R u49 Z2530 49),(R Z4234 u79 79),Z7611⟩,⟨Z1418,Z2811,(R Z5225 u79 79),Z1418⟩,⟨(R (R Z1677 u80 80) u92 92),(R u45 Z3108 45),Z5471,(R (R Z1677 u80 80) u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2325 109),Z3739,Z7411⟩,⟨Z1176,(R (R Z2626 u99 99) u123 123),Z4404,(R Z7736 u92 92)⟩,⟨Z1523,Z2846,(R Z5271 u79 79),Z1523⟩,⟨(R u109 Z1930 109),Z3207,Z5577,(R u109 Z1930 109)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z2021,(R u124 Z3301 124),Z5764⟩,⟨Z1002,(R u45 (R u43 Z2393 43) 45),Z3827,Z7478⟩,⟨(R u8 Z1207 8),(R u113 Z2726 113),Z4696,Z7814⟩,⟨Z1573,Z2879,(R Z5335 u84 84),Z1573⟩⟩,⟨⟨(R (R (R Z347 u67 67) u72 72) u79 79),(R u8 Z2065 8),Z3496,(R Z5834 u127 127)⟩,⟨Z1100,(R u113 Z2511 113),Z3886,Z7570⟩,⟨(R (R Z1248 u72 72) u84 84),Z2780,(R (R (R Z5207 u79 79) u84 84) u127 127),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1600,(R u124 (R u90 Z2985 90) 124),(R (R Z5411 u84 84) u127 127),Z1600⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R u43 Z2213 43),Z3632,Z7142⟩,⟨Z1148,(R u113 Z2553 113),(R Z4248 u79 79),(R Z7644 u92 92)⟩,⟨Z1471,Z2819,(R (R Z5247 u79 79) u91 91),Z1471⟩,⟨Z1731,(R u109 Z3139 109),Z5494,Z1731⟩⟩,⟨⟨(R Z908 u26 26),(R u45 Z2330 45),Z3761,Z7422⟩,⟨Z1180,(R (R Z2653 u36 36) u60 60),(R Z4496 u91 91),Z7775⟩,⟨(R u90 Z1546 90),Z2852,(R (R Z5276 u79 79) u127 127),(R u90 Z1546 90)⟩,⟨(R Z1966 u6 6),Z3232,(R Z5586 u127 127),(R Z1966 u6 6)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z2046 u111 111),(R u124 Z3308 124),Z5779⟩,⟨Z1044,Z2456,Z3854,Z7503⟩,⟨(R u8 Z1213 8),Z2748,(R Z4708 u127 127),(R u8 Z1213 8)⟩,⟨Z1579,Z2887,(R Z5375 u84 84),Z1579⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z2078,Z3506,(R Z5865 u127 127)⟩,⟨Z1108,(R u113 Z2517 113),(R (R Z4206 u79 79) u91 91),(R Z7588 u92 92)⟩,⟨Z1254,Z2784,(R Z5212 u79 79),Z1254⟩,⟨Z1625,(R u43 Z3018 43),Z5426,Z1625⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R u45 Z2299 45),Z3639,Z7160⟩,⟨Z1154,(R u113 Z2557 113),Z4330,Z7656⟩,⟨Z1490,(R Z2835 u127 127),(R (R Z5256 u79 79) u91 91),Z1490⟩,⟨(R u100 Z1769 100),(R Z3153 u127 127),(R Z5508 u127 127),(R u100 Z1769 100)⟩⟩,⟨⟨(R (R (R Z983 u67 67) u84 84) u91 91),(R u45 Z2335 45),Z3794,Z7429⟩,⟨Z1184,(R u124 (R u100 Z2671 100) 124),Z4564,Z7783⟩,⟨(R u78 Z1553 78),Z2860,(R Z5298 u79 79),(R u78 Z1553 78)⟩,⟨(R u70 Z1979 70),Z3237,(R Z5667 u91 91),(R u70 Z1979 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u70 Z1989 70),Z3272,Z5712⟩,⟨Z990,(R u109 (R u78 Z2359 78) 109),Z3813,Z7454⟩,⟨Z1197,(R u113 Z2708 113),(R Z4588 u127 127),Z7790⟩,⟨(R u90 Z1558 90),Z2870,(R Z5308 u79 79),(R u90 Z1558 90)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z2052,Z3417,(R Z5788 u127 127)⟩,⟨Z1089,(R (R (R Z2486 u80 80) u108 108) u111 111),Z3875,Z7534⟩,⟨Z1219,Z2757,(R (R Z5194 u79 79) u84 84),Z1219⟩,⟨Z1585,(R u113 Z2924 113),(R Z5390 u84 84),Z1585⟩⟩,⟨⟨Z618,Z2089,Z3540,Z7092⟩,⟨(R u70 Z1127 70),(R u49 Z2523 49),(R Z4224 u79 79),Z7602⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u92 92),Z2797,(R Z5218 u79 79),(R (R u90 (R Z1356 u74 74) 90) u92 92)⟩,⟨(R Z1673 u92 92),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),Z5466,(R Z1673 u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2315 109),Z3680,(R Z7401 u92 92)⟩,⟨Z1167,(R u113 Z2602 113),Z4356,Z7704⟩,⟨Z1516,Z2843,(R (R Z5267 u79 79) u127 127),Z1516⟩,⟨(R (R u100 (R Z1884 u99 99) 100) u108 108),Z3182,(R Z5550 u127 127),(R (R u100 (R Z1884 u99 99) 100) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2017,Z3279,(R Z5746 u127 127)⟩,⟨Z996,(R u109 (R u78 Z2364 78) 109),Z3823,Z7458⟩,⟨Z1201,(R u113 Z2719 113),Z4636,Z7796⟩,⟨(R u90 (R u78 Z1564 78) 90),Z2875,(R Z5322 u84 84),(R u90 (R u78 Z1564 78) 90)⟩⟩,⟨⟨(R u8 Z310 8),(R u8 Z2059 8),Z3488,Z5828⟩,⟨Z1096,(R u113 Z2507 113),Z3882,Z7545⟩,⟨Z1231,Z2775,(R (R Z5202 u79 79) u84 84),Z1231⟩,⟨Z1590,(R u124 Z2973 124),(R Z5399 u84 84),Z1590⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z2203 u74 74) u105 105) u108 108),Z3615,(R Z7128 u92 92)⟩,⟨(R u70 Z1137 70),(R u49 Z2532 49),(R Z4236 u79 79),Z7622⟩,⟨Z1466,Z2812,(R Z5230 u79 79),Z1466⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u45 Z3115 45),(R Z5472 u127 127),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R Z905 u26 26),(R u109 Z2326 109),Z3756,Z7414⟩,⟨Z1177,Z2628,(R Z4420 u127 127),(R Z7737 u92 92)⟩,⟨Z1528,Z2847,(R Z5272 u79 79),Z1528⟩,⟨(R u109 Z1931 109),Z3208,Z5579,(R u109 Z1931 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z2032,(R u124 Z3302 124),Z5766⟩,⟨Z1004,(R u45 (R u43 Z2394 43) 45),Z3829,Z7485⟩,⟨(R u8 Z1209 8),Z2731,Z4702,Z7836⟩,⟨Z1575,Z2881,(R (R Z5339 u84 84) u127 127),Z1575⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u79 79),(R u8 Z2069 8),Z3498,(R Z5837 u127 127)⟩,⟨Z1102,(R u113 Z2513 113),(R Z4194 u79 79),Z7574⟩,⟨(R (R Z1250 u72 72) u84 84),Z2781,(R Z5208 u79 79),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R (R Z1621 u79 79) u91 91) u127 127),(R u124 (R u90 Z2987 90) 124),(R Z5413 u84 84),(R (R (R Z1621 u79 79) u91 91) u127 127)⟩⟩,⟨⟨(R u16 Z732 16),(R u43 Z2216 43),Z3633,Z7144⟩,⟨Z1149,(R u113 Z2554 113),(R (R Z4250 u79 79) u127 127),(R Z7647 u92 92)⟩,⟨Z1477,Z2820,(R (R Z5248 u79 79) u91 91),Z1477⟩,⟨(R Z1754 u36 36),(R u109 Z3141 109),Z5499,(R Z1754 u36 36)⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R u45 Z2331 45),Z3762,(R Z7424 u92 92)⟩,⟨Z1181,(R (R Z2654 u36 36) u60 60),Z4536,Z7778⟩,⟨Z1547,Z2853,(R Z5286 u79 79),Z1547⟩,⟨(R Z1967 u6 6),Z3234,(R Z5653 u91 91),(R Z1967 u6 6)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z2047 u99 99) u111 111),(R u124 Z3309 124),Z5781⟩,⟨Z1064,Z2475,Z3866,Z7507⟩,⟨(R u8 Z1215 8),Z2749,Z4716,(R u8 Z1215 8)⟩,⟨Z1580,Z2888,(R Z5377 u84 84),Z1580⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R u100 Z2080 100),Z3517,(R Z5868 u127 127)⟩,⟨Z1110,(R u113 Z2518 113),(R (R Z4208 u79 79) u91 91),Z7598⟩,⟨(R (R Z1306 u73 73) u91 91),Z2786,(R Z5214 u79 79),(R (R Z1306 u73 73) u91 91)⟩,⟨(R u16 Z1628 16),(R u124 Z3089 124),(R Z5444 u91 91),(R u16 Z1628 16)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R u45 Z2300 45),Z3641,Z7162⟩,⟨Z1160,(R u113 Z2558 113),Z4332,Z7657⟩,⟨Z1506,(R Z2839 u127 127),(R (R (R Z5257 u79 79) u91 91) u127 127),Z1506⟩,⟨(R Z1782 u66 66),Z3158,Z5537,(R Z1782 u66 66)⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R u45 Z2337 45),Z3795,Z7430⟩,⟨Z1187,(R u49 Z2682 49),Z4570,Z7784⟩,⟨Z1554,Z2864,(R Z5301 u79 79),Z1554⟩,⟨(R u70 Z1982 70),Z3264,(R Z5668 u91 91),(R u70 Z1982 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12445 ok12445)
