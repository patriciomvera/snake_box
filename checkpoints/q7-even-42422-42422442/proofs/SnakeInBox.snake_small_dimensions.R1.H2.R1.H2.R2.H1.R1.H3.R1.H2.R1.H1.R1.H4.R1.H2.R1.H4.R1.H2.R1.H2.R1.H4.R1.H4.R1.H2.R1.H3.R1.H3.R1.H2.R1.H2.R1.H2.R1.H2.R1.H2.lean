import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s32428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034753) (lf 8560090987698906873904) (lf 57349)) (node (lf 352291) (lf 1116987276527599660) (lf 352291) (lf 352291)) (node (lf 31339772813353) (lf 810734797835190300) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777877) (lf 7822347327737772490804) (lf 1777877) (lf 1777877))) (node (node (lf 92919001325703) (lf 3162419) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289445) (lf 1144050655733727352) (lf 128104984289445) (lf 128104984289445)) (node (lf 34638576148511) (lf 1144027563506122780) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258149) (lf 950352989393338382) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955783) (lf 3260771) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026184060943) (lf 7379481334988652527632) (lf 61026184060943) (lf 61026184060943)) (node (lf 1026930679425286276) (lf 9372062969021915398174) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307833233580) (lf 8781695088973470040072) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 107212584484888) (lf 1237015) (lf 1237015)) (node (lf 32439150206995) (lf 6420223625954293252120) (lf 32439150206995) (lf 32439150206995)) (node (lf 1071971074416656582) (lf 7822284272944942678060) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16712130791) (lf 8707628896098669903892) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1062947375842525234) (lf 1597579)) (node (lf 125906229469349) (lf 954870335466537012) (lf 125906229469349) (lf 125906229469349)) (node (lf 66524816023593) (lf 783720896249823260) (lf 66524816023593) (lf 66524816023593)) (node (lf 679963) (lf 9371846809433940754486) (lf 679963) (lf 679963))) (node (node (lf 7379454317793767399556) (lf 3391803) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90068884478223274941366282) (lf 711647907975233552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200686117047) (lf 7379472335485979164702) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 1098994318964588586) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 3178869) (lf 3288473609) (lf 3288473609)) (node (lf 97318524477583) (lf 7822239221555506102288) (lf 97318524477583) (lf 97318524477583)) (node (lf 40136939708425) (lf 7084360464600666636328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712428351662) (lf 738667308461096972) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1677893641) (lf 94568939094044) (lf 1677893641) (lf 1677893641)) (node (lf 8929061901273685835922) (lf 9150359763266782461976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027448465) (lf 7822230230848925761582) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445145505848) (lf 9445795896623801139220) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 11074084997) (lf 3375385) (lf 8560226106682844512324) (lf 11074084997)) (node (lf 100617059377319) (lf 927848738104918074) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819325107) (lf 1116988373152940060) (lf 12819325107) (lf 12819325107)) (node (lf 778271) (lf 9371873833230728282170) (lf 778271) (lf 778271))) (node (node (lf 1155085) (lf 3424585) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 6641539514444890226704) (lf 59926403964941) (lf 59926403964941)) (node (lf 9371810785588751548574) (lf 7379508364282998194206) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8121032745) (lf 8707493781512778776584) (lf 8121032745) (lf 8121032745))) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959783715651750) (lf 9371846788543219826704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906181) (lf 7822347321140702724136) (lf 128107668906181) (lf 128107668906181)) (node (lf 13577380159482921353264) (lf 8707655913298387664908) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10671579275) (lf 116559171977244) (lf 10671579275) (lf 10671579275)) (node (lf 16443154611) (lf 7822230218754297856024) (lf 16443154611) (lf 16443154611)) (node (lf 134704470204565) (lf 7822284274044454305838) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 8781442902787499622436) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 1116999922857476160) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581237) (lf 900822184887795740) (lf 1581237) (lf 1581237)) (node (lf 1892581) (lf 9371873840927309676616) (lf 1892581) (lf 1892581))) (node (node (lf 43433863553039) (lf 3473749) (lf 43433863553039) (lf 43433863553039)) (node (lf 15906250925) (lf 7822176171160722800656) (lf 15906250925) (lf 15906250925)) (node (lf 140750441922736) (lf 9150422816960100646942) (lf 140750441922736) (lf 140750441922736)) (node (lf 7181262891) (lf 8781415865796572561416) (lf 7181262891) (lf 7181262891))) (node (node (lf 83418980840614172431630340) (lf 810737552788455440) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362477585) (lf 927825091356753944) (lf 4362477585) (lf 4362477585)) (node (lf 7315431437) (lf 7084360466799689891884) (lf 7315431437) (lf 7315431437)) (node (lf 13724904574675183108148) (lf 9003074034455920082956) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 104464276209806) (lf 878296496611885096) (lf 104464276209806) (lf 104464276209806)) (node (lf 93696104730989123407855638) (lf 7600923333064909127704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 9150404814656219037748) (lf 1777875) (lf 1777875)) (node (lf 70927023726655) (lf 8781695105466144456742) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 155655) (lf 17249067257) (lf 1098975073886732336) (lf 155655)) (node (lf 1400995) (lf 837765199141748782) (lf 1400995) (lf 1400995)) (node (lf 35737953558553) (lf 900806791724777500) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777865) (lf 9372062981116543303732) (lf 1777865) (lf 1777865))) (node (node (lf 92918464454789) (lf 3391797) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915957412) (lf 6198790635077291409424) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 69823216705567) (lf 6346436652957855711262) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564517) (lf 950352990869733412) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770743823) (lf 6715425569931664982032) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302198343) (lf 6862963506918730334248) (lf 5302198343) (lf 5302198343)) (node (lf 7449927759) (lf 8707502790911056789516) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893331) (lf 878301993096364056) (lf 10268893331) (lf 10268893331)) (node (lf 92487031301390908245950482) (lf 7379454317788934766616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071970524325265550) (lf 7822320301741961707564) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114783927) (lf 801722101290909716) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3482023) (lf 882809985133166648) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1144021519816441908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 94300641436780481776877608) (lf 864785690750451740) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 104576584825608356753915930) (lf 9371900852629469298742) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2885804043) (lf 3375425) (lf 2885804043) (lf 2885804043)) (node (lf 96218878664843) (lf 810727101253779472) (lf 96218878664843) (lf 96218878664843)) (node (lf 105015911309487) (lf 9371720695450234617886) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118569510) (lf 127550328823864) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 82209907429028706310520840) (lf 3252619) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 131403519221903) (lf 7379535378184181071888) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 9150404808059149271080) (lf 57729259970569) (lf 57729259970569)) (node (lf 8657952873) (lf 9445471633052583362572) (lf 8657952873) (lf 8657952873))) (node (node (lf 84628054252196339615170568) (lf 107214463729692) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 64325255864371) (lf 6862972505321892069400) (lf 64325255864371) (lf 64325255864371)) (node (lf 942163) (lf 7084369475098456277038) (lf 942163) (lf 942163)) (node (lf 136905641238745) (lf 747687701855387684) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 8781695128555888640080) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 1144021520219095098) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12550824091) (lf 864790088797028380) (lf 12550824091) (lf 12550824091)) (node (lf 2097368) (lf 7600959383852160712768) (lf 2097368) (lf 2097368))) (node (node (lf 3020136461) (lf 3391821) (lf 3020136461) (lf 3020136461)) (node (lf 59926403915789) (lf 7379409277394614468624) (lf 59926403915789) (lf 59926403915789)) (node (lf 35738356228145) (lf 9371756724247253647390) (lf 35738356228145) (lf 35738356228145)) (node (lf 136904835915945) (lf 8707529810309797806088) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 9150539902853831098384) (lf 1450033) (lf 1450033)) (node (lf 7969930299079227113608) (lf 9372062974519473537064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852679219) (lf 801717703244398604) (lf 7852679219) (lf 7852679219))) (node (node (lf 837756402512576650) (lf 139648916504604) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12148056213) (lf 7379517368183718068248) (lf 12148056213) (lf 12148056213)) (node (lf 9002984002601856041108) (lf 7822320302841473335342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816699) (lf 1071946878650089508) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 1144021520621748288) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564735) (lf 1144016568389681180) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 9150539936938691559502) (lf 1925351) (lf 1925351))) (node (node (lf 81604190059559036492267526) (lf 3424599) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15906218125) (lf 6641602564839673528336) (lf 15906218125) (lf 15906218125)) (node (lf 1614019) (lf 7822284265248361283614) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 855758700152291336) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 878304191582781456) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524493969) (lf 6346391613663047041048) (lf 97318524493969) (lf 97318524493969)) (node (lf 12249124504285802479628) (lf 7084369473998944649260) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16712114389) (lf 8707601871202370748430) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080612369) (lf 878307491728326696) (lf 2080612369) (lf 2080612369)) (node (lf 105015642841239) (lf 7600959361861928157208) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 7822257255745224917044) (lf 1728711) (lf 1728711)) (node (lf 115457138711701987074490430) (lf 8560081977201117233194) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1138821) (lf 2105537) (lf 8781532981377116962864) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 900827139535339566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 66524279136281) (lf 1144001175226662940) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564270233) (lf 9371783759039157452854) (lf 14564270233) (lf 14564270233))) (node (node (lf 92919001391241) (lf 3408183) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915941000) (lf 6715299469142098378768) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 69823216607263) (lf 7600815249972386922526) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241477) (lf 116009885696042) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3342697) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123585063) (lf 7600869285471334072336) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302181895) (lf 7822194198753371848744) (lf 5302181895) (lf 5302181895)) (node (lf 69826438324303) (lf 8559955859918876213260) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546515) (lf 900827138058944536) (lf 10671546515) (lf 10671546515)) (node (lf 102816485367955) (lf 6420241640352802766872) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465225) (lf 9371873825534146887724) (lf 5436465225) (lf 5436465225)) (node (lf 70926621122665) (lf 1044916484390191124) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 1071971067906097208) (lf 4630585349)) (node (lf 1368103) (lf 954863187500105782) (lf 1368103) (lf 1368103)) (node (lf 34638576115755) (lf 1116987273641295900) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 7822284280641524072506) (lf 1663131) (lf 1663131))) (node (node (lf 11476770955) (lf 3506497) (lf 11476770955) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 900799095143366672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200551866543) (lf 7379481342685233922078) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257831) (lf 1071984262045827155) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015049) (lf 3449251) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015105904783) (lf 9371783738148436525072) (lf 105015105904783) (lf 105015105904783)) (node (lf 99135754527527676485877768) (lf 7379562412976084877352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8657936489) (lf 765688906225369100) (lf 8657936489) (lf 8657936489))) (node (node (lf 972861642219094152) (lf 107214866432028) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64325255864357) (lf 7822203197156533583896) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 9150404811357684154414) (lf 1990867) (lf 1990867)) (node (lf 1121531563521933528) (lf 6494019616045590200356) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 9003083092232709718120) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 900827140743299136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911276715) (lf 1144013269854748700) (lf 105015911276715) (lf 105015911276715)) (node (lf 876645) (lf 7822347334334842257472) (lf 876645) (lf 876645))) (node (node (lf 774698310208405636) (lf 3359055) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234469) (lf 9371657637358869921808) (lf 11611234469) (lf 11611234469)) (node (lf 4362543153) (lf 7600878300367170224158) (lf 4362543153) (lf 4362543153)) (node (lf 1049465172316979368) (lf 6272640657369000624136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013756563) (lf 711647908310794256) (lf 12013756563) (lf 12013756563)) (node (lf 4362477615) (lf 756688302966538264) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 7084333445201925619756) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 8707718963693170966540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 1098977826827436180) (lf 9371765728147973521432) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974937) (lf 9150512897748741242926) (lf 974937) (lf 974937)) (node (lf 2056437) (lf 8781695104366632828964) (lf 2056437) (lf 2056437)))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728186064937) (lf 1144024267454660680) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823350956091) (lf 1116998268757737500) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990891) (lf 950352988990685192) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387271) (lf 3391835) (lf 96216999387271) (lf 96216999387271)) (node (lf 34637904994347) (lf 7379472327789397770256) (lf 34637904994347) (lf 34637904994347)) (node (lf 5704851525) (lf 7822320294045380313118) (lf 5704851525) (lf 5704851525)) (node (lf 15772246187) (lf 7674701293364533772296) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136316053) (lf 900827137522073616) (lf 117110136316053) (lf 117110136316053)) (node (lf 7084346957107568115856) (lf 6862900447727854010392) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 100948774286038799349235726) (lf 9371765739143089799212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443416757) (lf 8781695092272004923406) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362330129) (lf 954870334661230632) (lf 4362330129) (lf 4362330129)) (node (lf 135802505322663) (lf 7822347312344609701912) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004269683425430) (lf 7600923348458071916596) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1153061709118619886) (lf 1044928579018096682) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 9445777897618454413360) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 864790088797028387) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 31339638497305) (lf 900812289282998300) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 9150449851752004452406) (lf 761931) (lf 761931))) (node (node (lf 6198790635083801870468) (lf 3178809) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 7600743184681767469072) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691405471) (lf 6420241643651337650206) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676901) (lf 1044928579018317866) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473615) (lf 3441009) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155307) (lf 6863008529720864587792) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893165191) (lf 7084333443002902364200) (lf 13893165191) (lf 13893165191)) (node (lf 1144045712696983758) (lf 9445399575458545303564) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 1253401) (lf 1253401)) (node (lf 6863008549520194945170) (lf 7084324427007554584600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 663569) (lf 6715425586424339398702) (lf 663569) (lf 663569)) (node (lf 113643749955258445950943320) (lf 1153002877057695764) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 1153052355081388088) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 878307492936286266) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11585104751532957909034) (lf 864786790262095900) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820701) (lf 9150485882748046737466) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 1143993478645252112) (lf 26941055131661) (lf 26941055131661)) (node (lf 140200551833759) (lf 9371729702649489375262) (lf 140200551833759) (lf 140200551833759)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841))) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (node (lf 131404458746023) (lf 9150449830861283524624) (lf 131404458746023) (lf 131404458746023)) (node (lf 110514274869385) (lf 9371810772940340330536) (lf 110514274869385) (lf 110514274869385)) (node (lf 8657903697) (lf 9445498654650347634700) (lf 8657903697) (lf 8657903697))) (node (node (lf 2080612379) (lf 109955995164700) (lf 2080612379) (lf 2080612379)) (node (lf 11363716797751741530132) (lf 6862999526919656341528) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762974726248130400632900) (lf 7822257252446690033710) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523833459) (lf 792723698129174564) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 9445831973799331790956) (lf 2617368583)) (node (lf 22542605918217) (lf 927848738507571264) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581243) (lf 927841584031383580) (lf 1581243) (lf 1581243)) (node (lf 942183) (lf 9371900858127027437632) (lf 942183) (lf 942183))) (node (node (lf 94567463469188) (lf 3490127) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879686309) (lf 6715371526736136437776) (lf 11879686309) (lf 11879686309)) (node (lf 12953575601) (lf 7084387480700872769566) (lf 12953575601) (lf 12953575601)) (node (lf 1925227) (lf 8781397851398063046664) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 756694357259911184) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477613) (lf 819738698689249304) (lf 4362477613) (lf 4362477613)) (node (lf 5033730061) (lf 9150368781461153497132) (lf 5033730061) (lf 5033730061)) (node (lf 66528306044981) (lf 8707800028486463782924) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 105014032031887) (lf 954870333990141982) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638441930791) (lf 7822257240352062128152) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 9372062977818008420398) (lf 974919) (lf 974919)) (node (lf 2105581) (lf 8560081975002093977638) (lf 2105581) (lf 2105581)))) (node (node (node (lf 79791760605869320014209030) (lf 3391789) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318121824393) (lf 1144027565989544014) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356146207) (lf 1117002666804314140) (lf 35738356146207) (lf 35738356146207)) (node (lf 8929278100447367282850) (lf 950352989259120652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911371) (lf 3514795) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 6641611572038928285712) (lf 26941189316623) (lf 26941189316623)) (node (lf 125908377215173) (lf 9150512888952648220702) (lf 125908377215173) (lf 125908377215173)) (node (lf 893029) (lf 8707800026287440527368) (lf 893029) (lf 893029))) (node (node (lf 954862087250813074) (lf 1116982327450206224) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 864788446778294416) (lf 7822131139562495524888) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858300559) (lf 9150422824656682041388) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 9002749779680795328532) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362280977) (lf 864785690750451747) (lf 4362280977) (lf 4362280977)) (node (lf 1107986125593821334) (lf 9371900836136794882072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385241) (lf 7600959377255090946100) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 9445588743135569625130) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155653) (lf 17249067257) (lf 855780690384846896) (lf 155653)) (node (lf 417827) (lf 1116999921515298860) (lf 417827) (lf 417827)) (node (lf 31339772813337) (lf 819741997224149020) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368585) (lf 9150512901047276126260) (lf 14564368585) (lf 14564368585))) (node (node (lf 110511187370119) (lf 3195187) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 1144050657881211000) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216705591) (lf 1117009263874179100) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852630117) (lf 1044913185855528974) (lf 7852630117) (lf 7852630117))) (node (node (lf 113811198697607) (lf 3309923) (lf 113811198697607) (lf 113811198697607)) (node (lf 34637770743847) (lf 7822203192758487072784) (lf 34637770743847) (lf 34637770743847)) (node (lf 8412670170696942895236) (lf 6420241649148895789096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 8781713103371979554824) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 878288798956634136) (lf 2080579607) (lf 2080579607)) (node (lf 63225878470707) (lf 6641584554839210524696) (lf 63225878470707) (lf 63225878470707)) (node (lf 936862535504150670) (lf 9150449846254446313516) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16712130743) (lf 792714902036152340) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335443) (lf 3293443) (lf 1153019369732112434) (lf 1335443)) (node (lf 99517413499013) (lf 1116991674574110772) (lf 99517413499013) (lf 99517413499013)) (node (lf 66524816023577) (lf 810742494416699420) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007691) (lf 7822347328837284118582) (lf 1007691) (lf 1007691))) (node (node (lf 1138699) (lf 3440955) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 756683904920027152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115691307167) (lf 7600833264370896437278) (lf 106115691307167) (lf 106115691307167)) (node (lf 7449944167) (lf 1153037514493132842) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957257) (lf 3195253) (lf 5435957257) (lf 5435957257)) (node (lf 131403519221927) (lf 9150404794865009737744) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259986953) (lf 7600869298665473605672) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976937) (lf 7010501415318493364236) (lf 7449976937) (lf 7449976937))) (node (node (lf 3825410069) (lf 107213926793244) (lf 3825410069) (lf 3825410069)) (node (lf 1482805) (lf 9371720692151699734552) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 9150395804158429397038) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955257345633878072) (lf 9445804903823055896596) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 8707908145663846449220) (lf 13221568645)) (node (lf 96218610196615) (lf 954870335869190202) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819325099) (lf 1144009971319816220) (lf 12819325099) (lf 12819325099)) (node (lf 17248755921) (lf 9150539925943575281722) (lf 17248755921) (lf 17248755921))) (node (node (lf 24740957921293) (lf 3457353) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 6715326490739862650896) (lf 26941055082509) (lf 26941055082509)) (node (lf 9371810785588751483038) (lf 7600869293167915466782) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047028777) (lf 9445363544462503018504) (lf 7047028777) (lf 7047028777))) (node (node (lf 936845489248256136) (lf 3408255) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781442908838841073806) (lf 7822347307946563190800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 9150512894450206359592) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380159482652917808) (lf 8781442889593360089100) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 12550660251) (lf 116561319460892) (lf 12550660251) (lf 12550660251)) (node (lf 99517816152213) (lf 9150395792063801491480) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070630109380) (lf 9150449847353957941294) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056435) (lf 9445534696641506197540) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 1144019866924613667) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581229) (lf 927843783054671900) (lf 1581229) (lf 1581229)) (node (lf 1925349) (lf 9150539933640156676168) (lf 1925349) (lf 1925349))) (node (node (lf 43432789794827) (lf 3490133) (lf 43432789794827) (lf 43432789794827)) (node (lf 11611185293) (lf 9150341744470226436112) (lf 11611185293) (lf 11611185293)) (node (lf 565315) (lf 9371783745845017919518) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 7010555456314998652936) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 878300893047848976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 91880723694654925561987088) (lf 954846689523630104) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12249124504285802479684) (lf 7822230229749414133804) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 13724918087123332661300) (lf 9445795892225754628108) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 104464276177038) (lf 810740296400142376) (lf 104464276177038) (lf 104464276177038)) (node (lf 93696104703966975552176150) (lf 7822284261949826400280) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777863) (lf 7084387492795500675124) (lf 1777863) (lf 1777863)) (node (lf 115457138711704186634747998) (lf 9445804913718660546598) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 548875) (lf 17249067201) (lf 1153018270220484656) (lf 548875)) (node (lf 1466531) (lf 878304193596047406) (lf 1466531) (lf 1466531)) (node (lf 66524816023607) (lf 927828389891653660) (lf 66524816023607) (lf 66524816023607)) (node (lf 2040025) (lf 7084387493895012302902) (lf 2040025) (lf 2040025))) (node (node (lf 92919001325701) (lf 3506485) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 6346364587667236257808) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 34638307647519) (lf 6715371534432717832222) (lf 34638307647519) (lf 34638307647519)) (node (lf 6778560549) (lf 950352991003951142) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600842271574581174410) (lf 3211625) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61027123585067) (lf 6862999522521609830416) (lf 61027123585067) (lf 61027123585067)) (node (lf 6912811079) (lf 7084324435803647606824) (lf 6912811079) (lf 6912811079)) (node (lf 8523735119) (lf 6493920523659648335884) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671562903) (lf 878304192119652376) (lf 10671562903) (lf 10671562903)) (node (lf 92487031319405306755432466) (lf 7600815246673852039192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1712209) (lf 9150485875051465343020) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 9002812830075578630164) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3514795) (lf 1062953972912341048) (lf 872488965)) (node (lf 8412490009117514285188) (lf 864791194952532022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 94300641405253634983526424) (lf 900814488306286620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1728715) (lf 9372062982216054931510) (lf 1728715) (lf 1728715))) (node (node (lf 5033517067) (lf 3408193) (lf 5033517067) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 819734300642738192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 105015911309471) (lf 6715398556030482104350) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040927463) (lf 129756532932664) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 3375481) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015105904807) (lf 7600896307069098344464) (lf 105015105904807) (lf 105015105904807)) (node (lf 57729796874249) (lf 7084387486198430908456) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944113) (lf 6494001588452941152268) (lf 7449944113) (lf 7449944113))) (node (node (lf 84122707067016) (lf 100066497314844) (lf 84122707067016) (lf 84122707067016)) (node (lf 29140480991253) (lf 7084333434206809341976) (lf 29140480991253) (lf 29140480991253)) (node (lf 679955) (lf 7379517380278345973806) (lf 679955) (lf 679955)) (node (lf 9445854497302812360920) (lf 8560036937906308562980) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 9445777915210640457808) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 900825483422728227) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16845856947) (lf 900818886352863260) (lf 16845856947) (lf 16845856947)) (node (lf 2097360) (lf 7822320312737077985344) (lf 2097360) (lf 2097360))) (node (node (lf 80999653353768227677749252) (lf 3440973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292748) (lf 7600770206279531741200) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 4362592313) (lf 6863008537417445982238) (lf 4362592313) (lf 4362592313)) (node (lf 136904835899561) (lf 9445399573259522048008) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 3288719405) (lf 9371900831738748370960) (lf 3288719405) (lf 3288719405)) (node (lf 8560226109437932765320) (lf 6641611587432091074604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443662515) (lf 8707664920497642422284) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944730714125) (lf 139646432993308) (lf 15944730714125) (lf 15944730714125)) (node (lf 16443154597) (lf 7600878297068635340824) (lf 16443154597) (lf 16443154597)) (node (lf 1098995421161226388) (lf 9150485876150976970798) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315707) (lf 1153011673150717988) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7305658333200028598407) (lf 3260711) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 927851487487967304) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356244535) (lf 900825483422728220) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990887) (lf 9371900865823608832078) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 3473751) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707655931444491223180) (lf 6715389541134645952528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1630403) (lf 9150449838557864919070) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 936823494652919816) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136283283) (lf 864780748316999696) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783057) (lf 6420178589958019465240) (lf 106114751783057) (lf 106114751783057)) (node (lf 12249124504285802430476) (lf 7600878308063751618604) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16712114357) (lf 8560081961807954444302) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362330141) (lf 900812295390167080) (lf 4362330141) (lf 4362330141)) (node (lf 100617327796375) (lf 7822320290746845429784) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023635) (lf 9150422829054728552500) (lf 2023635) (lf 2023635)) (node (lf 115457101795695841518534718) (lf 8707655929791062081578) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 17249018049) (lf 9445669811227397324848) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 954870335063883822) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35737953542185) (lf 774711497837576220) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711884953) (lf 7379562420672666271798) (lf 16711884953) (lf 16711884953))) (node (node (lf 110511187435657) (lf 3424567) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 6862873421732043227152) (lf 1400875) (lf 1400875)) (node (lf 96111964126363120197550110) (lf 7822176178857304195102) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15638241445) (lf 950363986388828202) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973581) (lf 3285391) (lf 1140973581) (lf 1140973581)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893181639) (lf 9150359772062875484200) (lf 13893181639) (lf 13893181639)) (node (lf 69826438094895) (lf 8707529812508821061644) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 12282159251) (lf 12282159251)) (node (lf 133603213615283) (lf 6641602569237720039448) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465169) (lf 9150539918246993887276) (lf 5436465169) (lf 5436465169)) (node (lf 70926621122617) (lf 1062930883168108564) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 1071984262045827128) (lf 1409392645)) (node (lf 30239724216359) (lf 1116992774085738550) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576050203) (lf 1144008871808172060) (lf 34638576050203) (lf 34638576050203)) (node (lf 2056347) (lf 9150449853951027707962) (lf 2056347) (lf 2056347))) (node (node (lf 13624254603) (lf 3522881) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 927820693310242832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200551866527) (lf 7600842271570151194654) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911015) (lf 1153049056546455635) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 3473785) (lf 114908697059465) (lf 114908697059465)) (node (lf 131404458746027) (lf 7379562399781945344016) (lf 131404458746027) (lf 131404458746027)) (node (lf 99135754527527676485861384) (lf 7600923341861002149928) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726417) (lf 7010528436916257636364) (lf 7315726417) (lf 7315726417))) (node (node (lf 118757524684936) (lf 105564055535644) (lf 118757524684936) (lf 118757524684936)) (node (lf 64325255864341) (lf 9150368770466037219352) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 7084387489496965791790) (lf 1728659) (lf 1728659)) (node (lf 1153058410315186392) (lf 765702100364902436) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1105927) (lf 3473695) (lf 9445804950002544263272) (lf 1105927)) (node (lf 1384489) (lf 927847081589604387) (lf 1384489) (lf 1384489)) (node (lf 9224227823600260169882) (lf 837769590141796380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 9150512907644345892928) (lf 942181) (lf 942181))) (node (node (lf 79174300680324) (lf 3408207) (lf 79174300680324) (lf 79174300680324)) (node (lf 11611234445) (lf 6346436645261274316816) (lf 11611234445) (lf 11611234445)) (node (lf 70922862534705) (lf 7822239229252087496734) (lf 70922862534705) (lf 70922862534705)) (node (lf 9150634525732254580904) (lf 6494001586253917896712) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 734173610343907344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719377) (lf 774702701744455704) (lf 3288719377) (lf 3288719377)) (node (lf 647243) (lf 7379481350381815316524) (lf 647243) (lf 647243)) (node (lf 2007157) (lf 9445588726642895208460) (lf 2007157) (lf 2007157))) (node (node (lf 2080563215) (lf 900827138461597726) (lf 2080563215) (lf 2080563215)) (node (lf 1499191) (lf 7084387477402337886232) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 9371873826633658515502) (lf 729111) (lf 729111)) (node (lf 2056429) (lf 9445804912619148918820) (lf 2056429) (lf 2056429)))) (node (node (node (lf 79790579942186610048679940) (lf 3260715) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 1144024269602144328) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356211759) (lf 1144019866924613660) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925315) (lf 936823494854443016) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 3490139) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189349391) (lf 7600833256674315042832) (lf 26941189349391) (lf 26941189349391)) (node (lf 6778593349) (lf 9150485867354883948574) (lf 6778593349) (lf 6778593349)) (node (lf 9224444023324234301610) (lf 7674728314962298044424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283269) (lf 927848735286345744) (lf 117110136283269) (lf 117110136283269)) (node (lf 864788446912544936) (lf 7084261376612771282968) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100949364644900102929465358) (lf 7084387488397454164012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150688575524852891828) (lf 6272631656766815633428) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1946361873) (lf 1116985077504344104) (lf 1946361873) (lf 1946361873)) (node (lf 855784546461073558) (lf 9150512885654113337368) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 7822284277342989189172) (lf 1777753) (lf 1777753)) (node (lf 1153061709118619838) (lf 1062942977796014122) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 8781713125362212110384) (lf 1204359)) (node (lf 99517413531813) (lf 864790095440904244) (lf 99517413531813) (lf 99517413531813)) (node (lf 66524279119913) (lf 927833887449874460) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007709) (lf 9371810780636921724982) (lf 1007709) (lf 1007709))) (node (node (lf 7379382255801213173892) (lf 3211577) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831861259) (lf 7822104113566684741648) (lf 58827831861259) (lf 58827831861259)) (node (lf 140200686117051) (lf 6641602572536254922782) (lf 140200686117051) (lf 140200686117051)) (node (lf 16443547845) (lf 1044951123436044330) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 97318524510351) (lf 7084369458605781860368) (lf 97318524510351) (lf 97318524510351)) (node (lf 8486430125394151096454) (lf 7379481348182792060968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1144045712696983726) (lf 6125057699778824273932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677910025) (lf 89620801110044) (lf 1677910025) (lf 1677910025)) (node (lf 8929061901273753084066) (lf 7379472332187444281368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436416017) (lf 7084360467899201519662) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950943288) (lf 9445615752638705991700) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 9445777905315035807806) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 900822190994817082) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11585104751532957909018) (lf 900815587817930780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761885) (lf 9371846811632964010042) (lf 761885) (lf 761885))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416811) (lf 6198817656675055681552) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200551768223) (lf 6715425577628246376478) (lf 140200551768223) (lf 140200551768223)) (node (lf 8121032807) (lf 6051162634893771505672) (lf 8121032807) (lf 8121032807))) (node (node (lf 114910844559501) (lf 3219847) (lf 114910844559501) (lf 114910844559501)) (node (lf 131403384938639) (lf 9371810759746200797200) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614601) (lf 7822320299542938452008) (lf 114912455614601) (lf 114912455614601)) (node (lf 8657903665) (lf 792710503989641228) (lf 8657903665) (lf 8657903665))) (node (node (lf 3959660571) (lf 109964249595932) (lf 3959660571) (lf 3959660571)) (node (lf 11363716797751741415444) (lf 7084360455804573614104) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 102762089264516544363790356) (lf 9150422825756193669166) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523833451) (lf 7010555471708161441828) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 9445831974898843418734) (lf 9597689991)) (node (lf 57727112241189) (lf 954868685058244672) (lf 57727112241189) (lf 57727112241189)) (node (lf 1532085) (lf 1116992771199516700) (lf 1532085) (lf 1532085)) (node (lf 843843) (lf 9372062987713613070400) (lf 843843) (lf 843843))) (node (node (lf 94567664820356) (lf 3375445) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390243469) (lf 6862945479326081286160) (lf 97318390243469) (lf 97318390243469)) (node (lf 17248559295) (lf 7379535385880762466334) (lf 17248559295) (lf 17248559295)) (node (lf 7449976939) (lf 6494019600652427411464) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 774708755769425936) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288702993) (lf 837753097467166744) (lf 3288702993) (lf 3288702993)) (node (lf 7315529797) (lf 9371729710346070769708) (lf 7315529797) (lf 7315529797)) (node (lf 66528305913909) (lf 8707908114877520871436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 105014031999119) (lf 1116999920575774750) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638307680295) (lf 9150422813661565763608) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 7084369478396991160372) (lf 581655) (lf 581655)) (node (lf 2007277) (lf 8707655927592038826022) (lf 2007277) (lf 2007277)))) (node (node (node (lf 79791760605869320014209028) (lf 3506477) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104984289447) (lf 1144027568137027662) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823350956079) (lf 1144024264971190300) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876069) (lf 950356287794053132) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955787) (lf 3162467) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026184060967) (lf 6715398548333900709904) (lf 61026184060967) (lf 61026184060967)) (node (lf 117111478853765) (lf 9371873817837565493278) (lf 117111478853765) (lf 117111478853765)) (node (lf 892973) (lf 8781587002582412951560) (lf 892973) (lf 892973))) (node (node (lf 7822230218758660702340) (lf 1116999919636250640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 9150296712871999160344) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 9371783753541599313964) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800631) (lf 9445471637450629873684) (lf 8523800631) (lf 8523800631))) (node (node (lf 10625612833327407104016) (lf 864785697394393132) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1107989974220062870) (lf 9372062965723380514840) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901705) (lf 7822320306140008218676) (lf 8120901705) (lf 8120901705)) (node (lf 8658083961) (lf 8781695107665167712298) (lf 8658083961) (lf 8658083961)))))) (node (node (node (node (node (lf 548869) (lf 2105599) (lf 1044931877552980016) (lf 548869)) (node (lf 1351843) (lf 1144008874291871788) (lf 1351843) (lf 1351843)) (node (lf 66524279136309) (lf 837756396002066460) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885013) (lf 9371873829932193398836) (lf 16711885013) (lf 16711885013))) (node (node (lf 110512261111943) (lf 3227955) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104984289417) (lf 684626310076760080) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638576082975) (lf 1144030862041055260) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315693605) (lf 950352989795991572) (lf 7315693605) (lf 7315693605))) (node (node (lf 113811198828687) (lf 3342691) (lf 113811198828687) (lf 113811198828687)) (node (lf 25841409253391) (lf 9150368766067990708240) (lf 25841409253391) (lf 25841409253391)) (node (lf 1026937276495052932) (lf 6641602578033813061672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960527) (lf 6124958620587021942796) (lf 7449960527) (lf 7449960527))) (node (node (lf 3691192343) (lf 878297595049787416) (lf 3691192343) (lf 3691192343)) (node (lf 92484965266054652776169490) (lf 6715371531134182948888) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071971074416656526) (lf 9371810775139363586092) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880247) (lf 8560081965106489327636) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8781505960878864318514) (lf 1597587)) (node (lf 125906229502117) (lf 1116999922052169780) (lf 125906229502117) (lf 125906229502117)) (node (lf 66524279021593) (lf 819749693805658140) (lf 66524279021593) (lf 66524279021593)) (node (lf 614427) (lf 9150512902146787754038) (lf 614427) (lf 614427))) (node (node (lf 1006739467) (lf 3162431) (lf 1006739467) (lf 1006739467)) (node (lf 90068884532267569981440010) (lf 774698303697944592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200686117039) (lf 7822194193255813709854) (lf 140200686117039) (lf 140200686117039)) (node (lf 7047274535) (lf 1044931877553201200) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398537) (lf 3277173) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015240155279) (lf 9371765723749927010320) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874309) (lf 9371756729744811786280) (lf 57729796874309) (lf 57729796874309)) (node (lf 8657952877) (lf 8707601870102859120652) (lf 8657952877) (lf 8657952877))) (node (node (lf 31337759285257) (lf 107214061027356) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638579237) (lf 6641611576436974796824) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912791167120) (lf 9371756733043346669614) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905775554793) (lf 9445831925420820168724) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 9445777908613570691140) (lf 10000375941)) (node (lf 100617059360903) (lf 1116994973108994106) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819325083) (lf 819754091852234780) (lf 12819325083) (lf 12819325083)) (node (lf 17181638864) (lf 9371900854828492554298) (lf 17181638864) (lf 17181638864))) (node (node (lf 1946296333) (lf 3539273) (lf 1946296333) (lf 1946296333)) (node (lf 59926672416805) (lf 6862900443329807499280) (lf 59926672416805) (lf 59926672416805)) (node (lf 9371810785588483047582) (lf 7822230222052832739358) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 66527500509225) (lf 7674485120582419595272) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 936845489248239752) (lf 3441023) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8781505959783715651726) (lf 9150512881256066826256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 9150539916047970631720) (lf 128107132035209) (lf 128107132035209)) (node (lf 13577380158383141290032) (lf 9002803818478277361676) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 12550627475) (lf 136350381572124) (lf 12550627475) (lf 12550627475)) (node (lf 134702322573477) (lf 9371756720948718764056) (lf 134702322573477) (lf 134702322573477)) (node (lf 972894631594852500) (lf 9371810776238875213870) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056427) (lf 1044925280483213348) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061861) (lf 1144019869408149568) (lf 31339370061861) (lf 31339370061861)) (node (lf 1482925) (lf 954865381221548060) (lf 1482925) (lf 1482925)) (node (lf 1990885) (lf 9371900862525073948744) (lf 1990885) (lf 1990885))) (node (node (lf 43432789794823) (lf 3539285) (lf 43432789794823) (lf 43432789794823)) (node (lf 15906218149) (lf 9371702673355143708688) (lf 15906218149) (lf 15906218149)) (node (lf 581699) (lf 7379562407478526738462) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 7674638242969750470664) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840616371656237060) (lf 819744752043212816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524526737) (lf 1116976278524887064) (lf 97318524526737) (lf 97318524526737)) (node (lf 12249052440094292082700) (lf 9150395803058917769260) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16443662549) (lf 9445831921022773657612) (lf 16443662549) (lf 16443662549))) (node (node (lf 855771350710796430) (lf 819747502097350696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 93696104730989123407757334) (lf 9150449835259330035736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 7379535397975390371892) (lf 2023641) (lf 2023641)) (node (lf 115457138711704186634616894) (lf 792726996664057898) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105593) (lf 8560145030894435418160) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 864786796906020910) (lf 1351717) (lf 1351717)) (node (lf 31339772715033) (lf 954849988058529820) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777817) (lf 7822257256844736544822) (lf 1777817) (lf 1777817))) (node (node (lf 110511187370117) (lf 3522869) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044928033423917192) (lf 6420151563962208682000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 69823216672815) (lf 7084306415907579953182) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906709733) (lf 950356289807319082) (lf 15906709733) (lf 15906709733))) (node (node (lf 7600842271574581174406) (lf 3260777) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026049810447) (lf 7084360451406527102992) (lf 61026049810447) (lf 61026049810447)) (node (lf 4899528711) (lf 7379472340983537303592) (lf 4899528711) (lf 4899528711)) (node (lf 8523735087) (lf 666609714423037964) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893319) (lf 864780748853870616) (lf 10268893319) (lf 10268893319)) (node (lf 102816619602099) (lf 7822176175558769311768) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465225) (lf 9371846803936382615596) (lf 5436465225) (lf 5436465225)) (node (lf 9372063017957968363702) (lf 9445534687845413175316) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1153025966801928248) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 878307492667850806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 94300641436780481642561560) (lf 927836086473162780) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2056403) (lf 7379562422871689527354) (lf 2056403) (lf 2056403))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695816810658) (lf 837748699420655632) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551866551) (lf 6862972508620426952734) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577798375) (lf 130849266360376) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015053) (lf 3408249) (lf 97316511015053) (lf 97316511015053)) (node (lf 96218744414351) (lf 7822257235954015617040) (lf 96218744414351) (lf 96218744414351)) (node (lf 99135754527527676485877828) (lf 7822257249148155150376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8657952817) (lf 8707610877302113878028) (lf 8657952817) (lf 8657952817))) (node (node (lf 972861642219094152) (lf 107214597963804) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64324987412517) (lf 7379481339386699038744) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 7600878309163263246382) (lf 1745107) (lf 1745107)) (node (lf 1153058410315284712) (lf 8707610890496253411364) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 9003074085033454960744) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 900825489529700416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12550758555) (lf 927840484519739420) (lf 12550758555) (lf 12550758555)) (node (lf 17181638864) (lf 9150485886046581620800) (lf 17181638864) (lf 17181638864))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532859376786243596) (lf 7822131135164449013776) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 70922862583865) (lf 7084369466302363254814) (lf 70922862583865) (lf 70922862583865)) (node (lf 1117020816129425608) (lf 7674584199774221926408) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403094675) (lf 878285499884830736) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622121) (lf 9372062961325334003728) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262138234951729288) (lf 6715398563727063498796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577880243) (lf 1062926485121597452) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329101) (lf 139651063988252) (lf 1946329101) (lf 1946329101)) (node (lf 16443154581) (lf 7822239225953552613400) (lf 16443154581) (lf 16443154581)) (node (lf 778329) (lf 9371846805035894243374) (lf 778329) (lf 778329)) (node (lf 16846250171) (lf 8707718976887310499876) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 954873085252239432) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356244527) (lf 927847081589604380) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892547) (lf 9372062995410194464846) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387275) (lf 3490135) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433647) (lf 6862963493724590800912) (lf 1433647) (lf 1433647)) (node (lf 1663171) (lf 9371810767442782191646) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1044909887320424456) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 878307490117713936) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318390276241) (lf 6641539518842936737816) (lf 97318390276241) (lf 97318390276241)) (node (lf 1695823) (lf 7822239236948668891180) (lf 1695823) (lf 1695823)) (node (lf 136905641205973) (lf 8707655914397899292686) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080579601) (lf 927833893154439208) (lf 2080579601) (lf 2080579601)) (node (lf 135801968418983) (lf 9150485864056349065240) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728663) (lf 9371783757939645825076) (lf 1728663) (lf 1728663)) (node (lf 141304358887615) (lf 9445525692740786323498) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 8707908134668730171440) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1116999921649516590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953542169) (lf 810740295393411100) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 7600923349557583544374) (lf 778333) (lf 778333))) (node (node (lf 110512261177481) (lf 3506487) (lf 110512261177481) (lf 110512261177481)) (node (lf 32438747504683) (lf 7084234350616960499728) (lf 32438747504683) (lf 32438747504683)) (node (lf 96114251527134608588390430) (lf 9150341752166807830558) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16443613413) (lf 950367284923760682) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 3375473) (lf 26939175854093) (lf 26939175854093)) (node (lf 61027123585039) (lf 9150395787665754980368) (lf 61027123585039) (lf 61027123585039)) (node (lf 15503794375) (lf 9371720700947792756776) (lf 15503794375) (lf 15503794375)) (node (lf 131407411798191) (lf 8781316788803793485836) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 10671546503) (lf 10671546503)) (node (lf 102816619585683) (lf 6715389545532692463640) (lf 102816619585683) (lf 102816619585683)) (node (lf 663625) (lf 9371900847131911159852) (lf 663625) (lf 663625)) (node (lf 66528306077753) (lf 1071938082557067284) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 1153049056546455608) (lf 2483134469)) (node (lf 56628540137479) (lf 1116999922186387510) (lf 56628540137479) (lf 56628540137479)) (node (lf 67624193450027) (lf 810743593928343580) (lf 67624193450027) (lf 67624193450027)) (node (lf 137453047988378) (lf 9371810782835944980538) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 10403045515) (lf 3547567) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 954842291477118992) (lf 1417261) (lf 1417261)) (node (lf 105015642808479) (lf 7822203200455068467230) (lf 105015642808479) (lf 105015642808479)) (node (lf 16577781927) (lf 1153049056546455647) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559503) (lf 3506553) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403384971407) (lf 7600923328666862616592) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614661) (lf 7822284270745919422504) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726385) (lf 8707628891700623392780) (lf 7315726385) (lf 7315726385))) (node (node (lf 118757524668552) (lf 107215269134364) (lf 118757524668552) (lf 118757524668552)) (node (lf 64324987297813) (lf 9371729699350954491928) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 7379535394676855488558) (lf 1744981) (lf 1744981)) (node (lf 1153058410180968664) (lf 7010528450110397169700) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 9445831971600308535400) (lf 1006706695)) (node (lf 26940786663461) (lf 927847087293972544) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953542837) (lf 864791188308672540) (lf 12953542837) (lf 12953542837)) (node (lf 827459) (lf 9371873836529263165504) (lf 827459) (lf 827459))) (node (node (lf 774698310208405636) (lf 3440975) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15906218155) (lf 6420223621556246741008) (lf 15906218155) (lf 15906218155)) (node (lf 8657575993) (lf 9150404802561591132190) (lf 8657575993) (lf 8657575993)) (node (lf 1117020816129196200) (lf 7010510420318724866056) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1220629) (lf 711647910458277904) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 783709901133414424) (lf 3288703017) (lf 3288703017)) (node (lf 13893197963) (lf 7600842279266732589100) (lf 13893197963) (lf 13893197963)) (node (lf 66528306159701) (lf 8707745985290935238668) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 4228112399) (lf 927831144039825438) (lf 4228112399) (lf 4228112399)) (node (lf 34638441930803) (lf 7379535382582227583000) (lf 34638441930803) (lf 34638441930803)) (node (lf 680007) (lf 9150539919346505515054) (lf 680007) (lf 680007)) (node (lf 17248985325) (lf 792724797640802342) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 79791760605864921497911300) (lf 3326251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 954876383787122766) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356211743) (lf 927851479636181020) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925283) (lf 950373879711924232) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3539291) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026184060971) (lf 9150359758868735950864) (lf 61026184060971) (lf 61026184060971)) (node (lf 4899512325) (lf 9371846796239801221150) (lf 4899512325) (lf 4899512325)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 954852740864573456) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 864788446912544912) (lf 7379409281792660979736) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100949364644900102929432590) (lf 7379535393577343860780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 6493992585651732906004) (lf 2023543) (lf 2023543))) (node (node (lf 4362313753) (lf 1116999921246863400) (lf 4362313753) (lf 4362313753)) (node (lf 1107989974220161190) (lf 9371873814539030609944) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385289) (lf 9150449850652492824628) (lf 5973385289) (lf 5973385289)) (node (lf 1153061709118554302) (lf 8560145027595900534826) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 9445804919216218685488) (lf 1597575)) (node (lf 95119098552453) (lf 864790088998453300) (lf 95119098552453) (lf 95119098552453)) (node (lf 66524279119897) (lf 1116985074618007580) (lf 66524279119897) (lf 66524279119897)) (node (lf 680011) (lf 7600959378354602573878) (lf 680011) (lf 680011))) (node (node (lf 7379454317793297612932) (lf 3277113) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90067113590792198824411146) (lf 9150269686876188377104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691372719) (lf 6715389548831227346974) (lf 106115691372719) (lf 106115691372719)) (node (lf 16443547813) (lf 1062965521945559082) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403519221931) (lf 7379517363785671557136) (lf 131403519221931) (lf 131403519221931)) (node (lf 1646665) (lf 9150368779262130241576) (lf 1646665) (lf 1646665)) (node (lf 1076488969238724782) (lf 6272631652368769122316) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3825410071) (lf 107212987154460) (lf 3825410071) (lf 3825410071)) (node (lf 8929043885775664726162) (lf 7600833261072361553944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027448521) (lf 7379508373079091216430) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950812216) (lf 8707908119275567382548) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9445795919713545322558) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 900827140340645946) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11585104751532957843482) (lf 927837185984806940) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778319) (lf 7822347331036307374138) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3375433) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 6346391609265000529936) (lf 24741897609229) (lf 24741897609229)) (node (lf 7084410014100092207262) (lf 6862999530218191224862) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8121032805) (lf 6272523563778688778248) (lf 8121032805) (lf 8121032805))) (node (node (lf 114910844559497) (lf 3416479) (lf 114910844559497) (lf 114910844559497)) (node (lf 131404458745999) (lf 7822320286348798918672) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107132035269) (lf 9150485872852442087464) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047094321) (lf 7231916387398939181068) (lf 7047094321) (lf 7047094321))) (node (node (lf 3959676955) (lf 113254932701212) (lf 3959676955) (lf 3959676955)) (node (lf 12148170917) (lf 7379508360984463310872) (lf 12148170917) (lf 12148170917)) (node (lf 102762974726248130400632852) (lf 7379562416274619760686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523833403) (lf 8560081973902582349860) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061863) (lf 954870336271843392) (lf 31339370061863) (lf 31339370061863)) (node (lf 1532077) (lf 1144014369366392860) (lf 1532077) (lf 1532077)) (node (lf 942187) (lf 7822347338732888768584) (lf 942187) (lf 942187))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 7084306408210998558736) (lf 130304007577765) (lf 130304007577765)) (node (lf 141300197744817) (lf 7600896314765679738910) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742763) (lf 7010528434717234380808) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 878296495001272336) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477609) (lf 864774695634042904) (lf 4362477609) (lf 4362477609)) (node (lf 5436383245) (lf 6715425585324827770924) (lf 5436383245) (lf 5436383245)) (node (lf 13724918087124272316468) (lf 9445777877827245113356) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 87421510402190) (lf 1144021518340046878) (lf 87421510402190) (lf 87421510402190)) (node (lf 93694038668630720082395158) (lf 9371783742546483036184) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974871) (lf 7600878312461798129716) (lf 974871) (lf 974871)) (node (lf 140754267570412) (lf 9445525690541763067942) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 84122371432583) (lf 3178801) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 1117009268907638868) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823350956063) (lf 954876376337989660) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852597349) (lf 1062965519932293132) (lf 7852597349) (lf 7852597349))) (node (node (lf 113811198697611) (lf 3195235) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637904994319) (lf 6862972500923845558288) (lf 34637904994319) (lf 34637904994319)) (node (lf 1026937276696404162) (lf 9150539910550412492830) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726061) (lf 9002947931467330224136) (lf 15906726061) (lf 15906726061))) (node (node (lf 954862087049461892) (lf 1144003925214478352) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32439284441139) (lf 9371657641756916432920) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 7379562415175108132908) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 6494019607249497178132) (lf 16712130803) (lf 16712130803))) (node (node (lf 303139) (lf 864785690951942188) (lf 303139) (lf 303139)) (node (lf 9076653868811560468630) (lf 774706000279355420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 9150485879449511854132) (lf 5973286937) (lf 5973286937)) (node (lf 70927023808577) (lf 9445804915917683802154) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 90119) (lf 17249067201) (lf 1062946276330897456) (lf 90119)) (node (lf 1368227) (lf 1144021519279570988) (lf 1368227) (lf 1368227)) (node (lf 35737953558569) (lf 864777994168942620) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368537) (lf 9371900851529957670964) (lf 14564368537) (lf 14564368537))) (node (node (lf 84122371432581) (lf 3277107) (lf 84122371432581) (lf 84122371432581)) (node (lf 792726454291169416) (lf 5829855753602429288464) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 69823216705583) (lf 1144050653250650140) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852564549) (lf 81370236256276) (lf 7852564549) (lf 7852564549))) (node (node (lf 6420178585566483398790) (lf 3424615) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049810471) (lf 9371729694952907980816) (lf 61026049810471) (lf 61026049810471)) (node (lf 1630279) (lf 6715389554328785485864) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 6493893502061884063756) (lf 8523735143) (lf 8523735143))) (node (node (lf 3691241495) (lf 878300893584719896) (lf 3691241495) (lf 3691241495)) (node (lf 92487031319406406334308386) (lf 7084306412609045069848) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071971074416623758) (lf 7600959372857044434988) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114783975) (lf 8707655917696434176020) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8707908135768241799218) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 1144013272338382900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 94298575369917379513745432) (lf 837764092583575580) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1007643) (lf 9150539923744552026166) (lf 1007643) (lf 1007643))) (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 102816082665643) (lf 783705503086903312) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117023) (lf 9150359766565317345310) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449927719) (lf 104459175182392) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219409) (lf 3309941) (lf 5436219409) (lf 5436219409)) (node (lf 131404458762415) (lf 7084387473004291375120) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535120437257) (lf 7084369471799921393704) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976881) (lf 8781388846397831544844) (lf 7449976881) (lf 7449976881))) (node (node (lf 3825410057) (lf 98966985670684) (lf 3825410057) (lf 3825410057)) (node (lf 31339638579221) (lf 6715398552731947221016) (lf 31339638579221) (lf 31339638579221)) (node (lf 696403) (lf 6863008546213539004462) (lf 696403) (lf 696403)) (node (lf 141303956283625) (lf 6494001601647080685604) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 8707908152260916215888) (lf 11074117765)) (node (lf 127005875364007) (lf 1116999922454822970) (lf 127005875364007) (lf 127005875364007)) (node (lf 12550824107) (lf 837768490630152220) (lf 12550824107) (lf 12550824107)) (node (lf 1769680) (lf 9372062984415078187066) (lf 1769680) (lf 1769680))) (node (node (lf 3020038157) (lf 3375437) (lf 3020038157) (lf 3020038157)) (node (lf 59926672416781) (lf 7084261372214724771856) (lf 59926672416781) (lf 59926672416781)) (node (lf 1581121) (lf 9150395795362336374814) (lf 1581121) (lf 1581121)) (node (lf 108807751456828358694338600) (lf 7674512142180183867400) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 9371873810140984098832) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769540) (lf 9371900844932887904296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990771) (lf 9445525676248111906828) (lf 1990771) (lf 1990771))) (node (node (lf 12550627467) (lf 136352529055772) (lf 12550627467) (lf 12550627467)) (node (lf 134702322573461) (lf 7084369463003828371480) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098997070630109332) (lf 7600959373956556062766) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056379) (lf 1062939679261130788) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128485) (lf 1144019866924638272) (lf 57727649128485) (lf 57727649128485)) (node (lf 105565599989932) (lf 1116994970222805020) (lf 105565599989932) (lf 105565599989932)) (node (lf 1876163) (lf 9372062992111659581512) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 3359063) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 6420241635954756255760) (lf 130303739076749) (lf 130303739076749)) (node (lf 614467) (lf 7600923336363444011038) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 7674647250169005228040) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 837759150552727568) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783081) (lf 1143997876691763224) (lf 106114751783081) (lf 106114751783081)) (node (lf 12249124497688330010636) (lf 9371756731943835041836) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16712114405) (lf 6493992582353198022670) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080612377) (lf 837761900606865448) (lf 2080612377) (lf 2080612377)) (node (lf 105015642841255) (lf 9371810764144247308312) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 7600896326860307644468) (lf 1777815) (lf 1777815)) (node (lf 115457138711704186097745982) (lf 7010555475006696325162) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1106053) (lf 17249018049) (lf 9445588746434104508464) (lf 1106053)) (node (lf 29140078370853) (lf 878307492130979886) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524279136297) (lf 1116979577059786780) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885001) (lf 9150422830154240180278) (lf 16711885001) (lf 16711885001))) (node (node (lf 110512261111941) (lf 3359031) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044931881915957384) (lf 6641512492847125954576) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 69823216672799) (lf 7379454321087469649950) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443580645) (lf 950357389318963242) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 34637770711055) (lf 7379508356586416799760) (lf 34637770711055) (lf 34637770711055)) (node (lf 6912860231) (lf 7600833269868454576168) (lf 6912860231) (lf 6912860231)) (node (lf 7449731119) (lf 7231790286609372577804) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282175639) (lf 878307490654584856) (lf 12282175639) (lf 12282175639)) (node (lf 100617462112403) (lf 9150341748868272947224) (lf 100617462112403) (lf 100617462112403)) (node (lf 663631) (lf 9150512896649229615148) (lf 663631) (lf 663631)) (node (lf 2039929) (lf 882786895388934164) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 1044949469739221048) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 927848737836482614) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1531963) (lf 954857684640038940) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 7600923351756606799930) (lf 1728667) (lf 1728667))) (node (node (lf 10403029131) (lf 3473729) (lf 10403029131) (lf 10403029131)) (node (lf 8633859947400709554314) (lf 864770297587531792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 105015911243935) (lf 7084333437505344225310) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257863) (lf 1044939574134595646) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059469) (lf 3424633) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384971431) (lf 9150422809263519252496) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135164195684672269221896) (lf 9150422822457658785832) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449747505) (lf 6494019602851450667020) (lf 7449747505) (lf 7449747505))) (node (node (lf 118757524684948) (lf 102265520603164) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339638464533) (lf 7600842268271616311320) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 1153058410315284696) (lf 9445480653445977653284) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 9445795942803289505896) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 900825483422752832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16845856939) (lf 1116991671687872540) (lf 16845856939) (lf 16845856939)) (node (lf 843877) (lf 9371846814931498893376) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 3490125) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686315) (lf 9150296708473952649232) (lf 11879686315) (lf 11879686315)) (node (lf 4362592305) (lf 7379517371482252951582) (lf 4362592305) (lf 4362592305)) (node (lf 1117020816129425576) (lf 8781388844198808289288) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12013707411) (lf 107212047613968) (lf 12013707411) (lf 12013707411)) (node (lf 3288719401) (lf 711652306021744664) (lf 3288719401) (lf 3288719401)) (node (lf 8560262142083443753096) (lf 6862972516317008347180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846315699) (lf 1152998479011184652) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164980977407000588) (lf 878304192522305566) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 134702322458773) (lf 9150404799263056248856) (lf 134702322458773) (lf 134702322458773)) (node (lf 729159) (lf 7822347324439237607470) (lf 729159) (lf 729159)) (node (lf 2105595) (lf 9445588739837034741796) (lf 2105595) (lf 2105595)))) (node (node (node (lf 40133852274697) (lf 3195179) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061833) (lf 1117002671837872200) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356244511) (lf 954868679756480540) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892515) (lf 9372062998708729348180) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365063) (lf 3359067) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189349415) (lf 7084324422609508073488) (lf 26941189349415) (lf 26941189349415)) (node (lf 1613893) (lf 7600959365160463040542) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 1062924286098341896) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 900809545336029200) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751733905) (lf 6715326495137909162008) (lf 106114751733905) (lf 106114751733905)) (node (lf 100949364644900102929465414) (lf 9150404810258172526636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443547861) (lf 1044913185855307790) (lf 16443547861) (lf 16443547861))) (node (node (lf 4362330137) (lf 954855490918711336) (lf 4362330137) (lf 4362330137)) (node (lf 105015642742935) (lf 9371846792941266337816) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 7379562419573154644020) (lf 2023575) (lf 2023575)) (node (lf 140204310388927) (lf 855777391849963562) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 8781695110963702595632) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 1144009973803499566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66524816023605) (lf 864783491727163420) (lf 66524816023605) (lf 66524816023605)) (node (lf 761939) (lf 7822284278442500816950) (lf 761939) (lf 761939))) (node (node (lf 110512261243017) (lf 3522871) (lf 110512261243017) (lf 110512261243017)) (node (lf 32438747488267) (lf 7379382255796850196496) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115691405495) (lf 9371702681051725103134) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906676933) (lf 950373881993625642) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973577) (lf 3408241) (lf 1140973577) (lf 1140973577)) (node (lf 97318524510375) (lf 9371756716550672252944) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490512007) (lf 6641611585233067819048) (lf 13490512007) (lf 13490512007)) (node (lf 140203773255855) (lf 9002677717688710758412) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282224791) (lf 1116999920173121560) (lf 12282224791) (lf 12282224791)) (node (lf 133603213631667) (lf 6862963498122637312024) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 9372062976718496792620) (lf 5436416017) (lf 5436416017)) (node (lf 70926621024313) (lf 1098959680723943444) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 1153051255569743928) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 864793393975787578) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11584834533905444192282) (lf 837765192095219740) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 761941) (lf 7822320309438543102010) (lf 761941) (lf 761941))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 1116971880478375952) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200551833775) (lf 9150368773764572102686) (lf 140200551833775) (lf 140200551833775)) (node (lf 15503777959) (lf 1153052355081388115) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316510998665) (lf 3539321) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015105872015) (lf 7822284257551779889168) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147973) (lf 9150449844055423057960) (lf 128106595147973) (lf 128106595147973)) (node (lf 8657936433) (lf 8781415867995595816972) (lf 8657936433) (lf 8657936433))) (node (node (lf 1269787) (lf 109955994902556) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 6715425574329711493144) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 64327135043605) (lf 7600896323561772761134) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 8707628904894762926116) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617319431) (lf 3211553) (lf 9003083094431732973676) (lf 2617319431)) (node (lf 31338833174565) (lf 927847081589628992) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953542829) (lf 900819985864507420) (lf 12953542829) (lf 12953542829)) (node (lf 876647) (lf 9150539929242110165056) (lf 876647) (lf 876647))) (node (node (lf 94567664820362) (lf 3457359) (lf 94567664820362) (lf 94567664820362)) (node (lf 130303739125901) (lf 6641584550441164013584) (lf 130303739125901) (lf 130303739125901)) (node (lf 11806492703664705568816) (lf 9371765731446508404766) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1117020815994978472) (lf 7674593206973476683784) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 29139004497941) (lf 878288798419763216) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605713) (lf 810731499300290584) (lf 35737416605713) (lf 35737416605713)) (node (lf 1053955576127045770) (lf 7822203208151649861676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528306045013) (lf 9445615748240659480588) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 86441664369572064459407374) (lf 927848736225869854) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772796967) (lf 7600896311467144855576) (lf 31339772796967) (lf 31339772796967)) (node (lf 974931) (lf 9371900848231422787630) (lf 974931) (lf 974931)) (node (lf 2105589) (lf 7010555472807673069606) (lf 2105589) (lf 2105589)))) (node (node (node (lf 79791760605869319544422404) (lf 3375405) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 1117005970372755534) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956087) (lf 954873077803057180) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990851) (lf 936823495659749384) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 3318163) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637904994343) (lf 9371720687753653223440) (lf 34637904994343) (lf 34637904994343)) (node (lf 97926681115941660810297348) (lf 7822347315643144585246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893035) (lf 8560226073697495678984) (lf 893035) (lf 893035))) (node (node (lf 954846693886673028) (lf 954870333050617872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 864788446912512144) (lf 7600770210677578252312) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 131405666967755) (lf 7600896322462261133356) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523817079) (lf 8707601874500905631764) (lf 8523817079) (lf 8523817079))) (node (node (lf 4362313745) (lf 810742495423397932) (lf 4362313745) (lf 4362313745)) (node (lf 1107989974220161174) (lf 9150539907251877609496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901717) (lf 9371810779537410097204) (lf 8120901717) (lf 8120901717)) (node (lf 1148555360443678910) (lf 8707718980185845383210) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1044932977064607794) (lf 1204363)) (node (lf 99517145063557) (lf 927848737702264884) (lf 99517145063557) (lf 99517145063557)) (node (lf 35737953443865) (lf 1144006672784883740) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007699) (lf 9150485880549023481910) (lf 1007699) (lf 1007699))) (node (node (lf 7379454317793767399558) (lf 3359035) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884532267570048622626) (lf 9371630615761105649680) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691372703) (lf 7084324430306089467934) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369543845) (lf 1071972721200316458) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473613) (lf 3506545) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155303) (lf 7600878292670588829712) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259987013) (lf 9371729708147047514152) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144045712696787118) (lf 6493992581253686394892) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 31337759301641) (lf 107213658325020) (lf 31337759301641) (lf 31337759301641)) (node (lf 8929061900174174208146) (lf 7822194189957278826520) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858284177) (lf 7600869301964008489006) (lf 114912858284177) (lf 114912858284177)) (node (lf 113643491687329514818043960) (lf 9445777882225291624468) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 10000343173) (lf 3293461) (lf 9445804926912800079934) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 927843788759089210) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 94905178124557991190806554) (lf 954858784151683100) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040479) (lf 9150512904345811009594) (lf 1040479) (lf 1040479))) (node (node (lf 7453250302387237781643) (lf 3408201) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 6420178585559972954128) (lf 59926403964965) (lf 59926403964965)) (node (lf 9371810785588751548590) (lf 7084360459103108497438) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8121032777) (lf 7674476113383164837896) (lf 8121032777) (lf 8121032777))) (node (node (lf 792713258540826760) (lf 3359103) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7010555477762724118670) (lf 9150485859658302554128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 9371846801737359360040) (lf 114912455598217) (lf 114912455598217)) (node (lf 13577380159482921549904) (lf 8560081960708442816524) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 10671579283) (lf 113262784528412) (lf 10671579283) (lf 10671579283)) (node (lf 12148170901) (lf 7600869289869380583448) (lf 12148170901) (lf 12148170901)) (node (lf 102762974708232082422267924) (lf 7600923345159537033262) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8255266875) (lf 8707655926492527198244) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 1116998271643877440) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953493677) (lf 864793387331960860) (lf 12953493677) (lf 12953493677)) (node (lf 106994141370981130044981282) (lf 9150512912042392404040) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789811215) (lf 3424597) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686285) (lf 7379454313390888255504) (lf 11879686285) (lf 11879686285)) (node (lf 17248559281) (lf 7822257243650597011486) (lf 17248559281) (lf 17248559281)) (node (lf 7449960491) (lf 7674611221371986198536) (lf 7449960491) (lf 7449960491))) (node (node (lf 83417800140907063963435012) (lf 878297594512916496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288670225) (lf 900803493189877784) (lf 3288670225) (lf 3288670225)) (node (lf 7315628101) (lf 6862999537914772619308) (lf 7315628101) (lf 7315628101)) (node (lf 112434528969722038816768052) (lf 8781713105571002810380) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 104464276209814) (lf 774711505823563816) (lf 104464276209814) (lf 104464276209814)) (node (lf 93696104730989123407855654) (lf 7379562404179991855128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038938879508502) (lf 7822239241346715402292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089087) (lf 1044926379994841126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92918464454791) (lf 3211569) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121808009) (lf 1144030866671910996) (lf 97318121808009) (lf 97318121808009)) (node (lf 34638576148527) (lf 1117005965339246620) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047258181) (lf 1071933684510777356) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3228003) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123601455) (lf 7084333429808762830864) (lf 61027123601455) (lf 61027123601455)) (node (lf 954873085387358340) (lf 9371900839435329765406) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676909) (lf 9445669789237164769288) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087250813060) (lf 1144021517400522768) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 63225610018867) (lf 6346436649659320827928) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405532684431) (lf 7600923344060025405484) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114800375) (lf 7010528441314304147476) (lf 17114800375) (lf 17114800375))) (node (node (lf 319523) (lf 878307491996762156) (lf 319523) (lf 319523)) (node (lf 35737953558581) (lf 783713199668314140) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901657) (lf 9371846808334429126708) (lf 8120901657) (lf 8120901657)) (node (lf 8658083905) (lf 801737494453698608) (lf 8658083905) (lf 8658083905)))))))
set_option maxRecDepth 524288 in
private def p32428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc8588ee71dbe3bf4129827505021d2c100869d1dae3bdc11786a50026011c85a839d1d7e10bc22083d31de2435c11c90db10ce152e49d886e870b03a476382d91dd608142a7827521563bcc85890e70a963bc418f83850456003c12682490d620f4c1f38ef71dce19fc0a483cb1dfa16dc3ca874921ca0e222a5c54f21ce09d485890e921910e160748ec70d3a3bf416c854f04ea42ac349854b219a3bac77b87950cf6198485e8edf21ce42c4779803909c60814125824d00a6018c76280a9070a438477883e71dce05243a4800d0ebe438c40a438587a603a4763869d1dfa0b642a7827521561a4c2a590cd1dd63bdc3ca867b21ce42c48648ef107ce0e1285ec275040a0c5c875822b0cc2198c85e50e784ea42c416c82050402080c76f8ee7062e43ac11586610cc6092c1c690e6a1d7003c008824d0cd20aba874c27521620b64102842f21c23b7c18b90e70556198c008822aa1c310c487050e7862e0ab2858c2d921563bcc10282292162089a1c2cee70e920e14872c75f1102438e49c8920a1933bac86483d521c30ef477350c981d20b642a7827521563bcc87083bd1d8e3bf42db80391dce05241c28881102e20ec86450e18a9e09d416c90df840a1a7486ec3cb04510e160a48384a1b7029c15286dd21b31f6c77c50d78606435c76f48219042221a86bc2ed06220c3c84a454f8a9e3bf486b8ef90d3a0b6410283cb045e011c02790b91d7d435e2a790d58fb63bf2869c429110242ee49c88988a9f3b5c16c8eeb21763b9c2a783d307b23bc4849c205077a424a868c4e9009e1a7c28050cfa0ca0592866c5b50b6e3bcc865c4e9009e1a7c28150c789d2013c34f8504a18b1ba4158490d85da043c1ba454f9dae03a47638eeb218a094c1408ef70cfa1e5435290c70b6a16dc77984e9009e1a7c281851d0d8e2434410889d0a9d431e76b80e9218a0a0477b8eeb0f2a19f4129854f1136206c49187628a9f153c77545c98c0a1722862c0e91d8e0b6477590ab1de61a1c2db90c51dee1e548638762a19341940b04825904a20fa863c2630d4a07fc4908923102e206c432889b047210a417684c706e542b675f90ad1de5431616c869321763b9c10283bd0451430e49c886ca17707fc0748ec705b23bac0a4874907ae0e244408817116e248485d90ab1de6138c34380390b6e1d7c27b878f0f2a147436a8ef6a1773bac1eb81ff0e9203a476381490712220440b889904a60a0477b87950a9f419421540e985b2081402580e91df21a64115822f05020e8c1e183cf1dee3b9c77e867d0a9d20de433893b110503a61e480e88a9f1d24101854f1dd503a685d8ebf00960b647758205045e089c332867b0d261a7413a8ef71dfa3b5c8618edf01d20ea4773814f20be0dbe0be8175031e181c0d940e98d4a3bf43ca8253218a431c12980d1021e0dbc0968ec501520c1402c9057186a366c43481eb103e20dc07450c78d4a007c0568ec520ae219440b892102fa16d43b150c586d2036a861c2d9040a012c11786931dee418485d8ebf01620abc18e90c18e463bea85dd0bb05b23bac1d183c3079e3b9c77e82030e921a0c85c90ab0a9f094c13a82811dae3bdc1eb87950eba248440b88651102153c85fc009071142f61268019055d42ee02582d9040a08bc34f90b98ac23bca85bcefd216b1d2c1cf50b386320aaa858c047215f3afc34c90ad8ac23be2855c205009e1a7c11550a987ae3baa853c685006e0862852c6f1017a0ac2851c14f0e964286223839ea137426c763909f9dd60e9c1d98ee71dfa111c84ec69d0e960e7c009822ea137012c11786650d3a3bac77e83a91dce111c0a7839ea13308bc34c90978e6a3be247fc81f11fe197a84acec51df602dc37782aea127110482dc3990736004c332822ea0b31804323505784020164182823aa0ab1aac8348efd0f263baa428c94110a1414634886cc821b1a5c3ee410b82160064086504d8e960f143b94b858842102c2118b849dbb103c2128bc68e533b74394904d0e4a4152823d0470f2a1e4481c5047a0a61e4c8194edd8e52414276dc5950d7e411a76ac7311df13b4e68986c31b151ca639487310e46416a394d0570e524162768ced31da23b6c17b8edc9da7424c76a82f11da5424e18182ef1dc5230e14782870d261b32421c0b70dd20aca415c92f126222b236bc6d7191e1b046794829926624d4414882b1186210c29885db0351424648e88c2a11f3b5c77282ef1dbd423630485a30c8d422e5ba86bf16f51b5e36186bf19291b5636b86610da915062d686010be114de2a085370be11f363e687cb0cf141b683681e521130704013454f8d4a08f22a5c54f0bc6152a843c4e90b821a6c28246eb8dda1bac31a50858c2206ca841c93d11b9420646f8931109541fe2a98564a0fb15542c4507b8e1625242b790799056236283bc5130b0d41d6289859d0b0541ce3e487f48e431bbc159471f8e4219a438f5071837610ea0dac6f10c6906ae0da85e7035541be22680bb056141b60c881bf03c941ae19d8250a0d31a3c36646ff8dfa1bfc33c50678386077a30ac37d07c117362d385cd0c2a16f26f0d0671bc238642018df4a0cf2f945e783ff1785378620a84091bc1419676381a31dd5418e77d8ef90e4e3b92059c0af016618d2830c6750cc6012c117505f829e0e7282ec1fd0429) (ReplayFast.packedGroup 6 0x432411c82370d4e016484a50d3a1ea02c405b90d2a1eb058413b8ef705a203a477282050e6a1cac77c8efb0dd20cbc15750d39d7e058413b8ef705a21a1c0748ee51d8a050417e8115221e2b9a1c9c87d21ea0584857822105a21a1c0748ee5040a434c4ff82251df2418c39a86ef1dee0ac43558679072609dc2348eeb1dae0f648858d68844b42bc1688205044943d6343816104a603a477280b1016e3afc76282fd022a0d8a869c0e921a643d443e8161215e087c168868704a603a47728205055e0bb41b19063021e0cd40688ec5022a3afa869c2d1040a1ba422c82b0a15f0b4477586870a9e03a47728205215e4444349822f008e444c19a83311de213246b090630dd2116486951139d7e1a1c2a780e91dca3b140a0811515d14446857816101d23b9477b828f221f0cbc49350af85a203a410290af055e443637490f4a15f0b4485750b1a16224163558904a2171e141fa50f983fe0f5c1c350f385da432402c8ef121f208ea857c011016242ba869c01105611f4e0ff82ed047208ec1ed80591de20cc476246879dd603a477286870d323be415d8edf0cc60ad410282c71d7e02c415884431de243cc773842f055e1a7477e86931dee0584129854f0f2a1f4c26483d521a543e635383331df5432617681ff07b208e411b86a700b23bec19a8ec4924f1cac77d47d384061d2486483868d0f0ad40748ee510763b1c343802900663afc3e98ef90576249c76f50c987aa0f5c778832b1dad1a1e15a80e91dca1a1c86450f58dde418a343c2b50d0e3afc3e9c0471cea03643e980b2a1b704647624687856a20ec763868721a920ee102804b079208ba343c753056a03a477282b91dbe0814374854f1cea055441d822f077a3b9c3438ef309d2141486886030b8d1d8640b888107111a1e0a487490d0e16dc0648760907703a477282b91dbe0ad42a782050022013c86d82b11de63b9c21785b704061d240a4838b1102205c41d80c902c505860748ee5040a058415a90f5045608a400880471d7e0ae41638edf1df208963748224a1eb058415a80e91dca1a64864cef9058e0aec75f8edf008e249e05880d8908b24e4440482d905a2112412c7ed097d1d863b08163104a249a856c5051de501a603485f0920b1fb438d48bb91761a0e48989248b9316d42db8ef3044713a42824161920a3bf40748ee5040a39d487a83c91d8e3bac0b0804705c608ac85586931de63bdc2db82710f2a34442e48d1282c343d41028ebf044642ac77981610ac23be434c86e904560044112c45b0561058675f822321563bcc4828efd0d0e43d41e48ec7006616dc2a783bd1dce3bac0a4874901d23b941028edf219242b434c822b001e089440b883b10fa24840b081630ebe0314212842306c5089605390f507923b1c1de8ee70292241477e874904063bac2a780e91dca0814436888121360a841c490e10dbe0f5c7788efb1dae1acc19c824c844743d41e48ec700660ef47738149120a3bf43a482031dd6153c16882e50446089476f90c91df21b740538683054221b44388817103e20ec49088850712158477984e90a0a16d43af841102c143d60748ee521ea440c779820504520b8c17290f8a213018c1265107927621fa882c2ed01d23b9410282fb05f2440677d8ec521d302dc39050dd8d623bda482c69d040a241486e50c99dbe03a4772908f05e643240318ec4a1933b7c0748ee5040a0bb484782f5049a42863598efa920b0b94880454f920a153c21783a3040a428477590e91dce427477e83b321914276102909ca1ff197c433893b11f94326763804b029e08bc332839ea0b7081482d50a19dd6428485ec2e51df142868508ee7120a153c21783a3217a3bf41d9836f1d8d428677583a921fd427e49c8864920b080476f82d104063b9c1008edf0746081484f8ec70096053c11786652141153e1d1854f040a241434c82e5045124161d1854f22063bcc1028ef92192241411650c99df203a477286932191440e102804f0d3e08b2482c04712094406074869d1df23b9439a873720c63bdc77f86ab0f4e1b3a2a7c54f1dce3bac1d490e921ff3bf41728ef9217b03a485e50fd8fae3bfa87dc81f10d142be102822f0d3e42bc77950f99df224162b08ebe90eb43bc36e882790ea197c4138904a1ef011c11750e9874608141d383a91d8e43a477e509785ca425a874c04b0d3a08ba2a7c3a301d23b94102854f1d8e012c874822f21eb1a4c34c90971ded43ce15d90f1888e3b7a877c6dd053d43b639d871b0fda3bfa372c6e50dce18d2874c45d21d143ae27b8ef2a1c70ad407490e31dc943a62a78ec707460dbe0a782050732012c1b750e790ca24e443e454f8a9e3b7c168909f840a0e8c84f50db808e3afc00880e91dca08141638ef9218b111c862454f8746153c1e990db21ca3bf41d98eeaa1cb081434e874b045e004c1ce454f8a9e436e86d8eeaa1c7426c14f8ebf0dba0b9c77c50db81d20ecc77e82e5217a3be2864c7351ded42f677287d721631cdc77f454f9dd60ecc2a78efca137029c15c829c8a9f094c1d180e91dca081434e874b045e004c00b8047009e42d41ce8ebf1de6110405382b91de20bc414e886f1036219c2a78ed704823bac26484591aa1153e11c86a10d4e19e477d8561070b1b8c77c40e9840a0b6477580e91d8e0e141d183a72136)) (q (ReplayFast.packedGroup 6 0x3b5c76f82010d0e0584129821b1de20f6411c8867103621bc10e82e305ca3afc77c80a70dba0a8210ec3bd02c2094c7758ed704363bc41ec854f01d23b9426481411dbe080484780330472219440b889908521e3c3438867103621bc45b828f0d2608144fb8d4b045e0d040148047009e012c3558ebf1de63b1c46180a721361474150842f0ca2427427b85b71df9086e0b080e9051e1a4c0a0908f0d0e153c102821b043a0ef46a5822f067a011c889421d843603a47758141211e1a1c2a7821d043d0a6e100886510da08ec11ac0070541087e1de90931a9612746b0421d81d23b942698eff0fb2418a10dc0331dd60504074908f1dae3b7c100868702c2094c772821b1df61b7c10e823b000e0a84436881710fa13440a0816101d2423c34382531dca0d8c83182e7023e3afa10ec1411dbe3bec36f82010d0e03a4433881b10de0a840538ebf05ce418a10dc161006603a41478eeb0282423c76b8edf04021a1c12986ab043a0f4c11c886510ce205c40d887d10de438c217821b1d8a02a484a421b87a6058410d814101d2423c2a78ee5040a0cf418084d11b36006c2508393073d08760748141211e3b7c100821d21c6087c14d82d0843f0504074908f1dbe0804857821d82c203a4147803302823b5c76f825310de206c43390571d8a0cf40b0821b01d23b9410282e508823be41cd8671216100ce0748eeb0282423c76b8edf0402195c32d821f043a0f4c1eb82351dce0b44438881f103a0b8c1b78ebf028e053c053800d00663b1a168c1411dbe080434382210541087610f81411dbe0874110c0a705c63afa10ec161043e086c10e8ed70d4e3bec350865b0cae193c7758221028203a48478edf04021a1c129854f1dca081485f82a11dce21b44378817103621f444c88b710ce08dc000805300b23b141808ef109920b4421484271d8e1e3c0cc814f02f6230c01385b50a3a13a4875430184420504074908f0d0e0584129854f1dca0cf46cc84d106c6366c087849f020d0b460aa814101d2423c76f820102c2094c3438657054221b440b88991dd6153c77284c908a1087e76b86a71df61a8432d86570c9e0584074828f0d263bac0a0908f1dbe080434382530a9e3b941688029008e013c025821f1d7e444c7798ec71a96029c19e90bf05423bc4773886d09920f6440b8899116e10a43c788c30a3a13dc2da85b7209a3bf2168c65902c203a414786930282423c76b8edf0402094c2a78205045e0c041de883b1dce3b1c85f8149000e0b42854c1ed084d0c06102816101d20a3c349822f06023b5a110d0a91dce088400880e902c208141478693077a08ba87acefb067a3b12854c22101460504074908f1dae3b7c10086870a9e42a4433881b10de220c150865d0dba3be434c883b1d8e3bac0a483d7071142a605190bf028203a484790a8a17f0504074908f1dae3b7c100868702c2094c2a786570cb20a8443788711036207c7758867110a42fa110c0a3028203a48478ed71dbe08040b082530a9e088477390bd10de21c440d881f10ce221487a86591dd642fe1eb90bf046d43d60a080e9211e028c1108ee7217a21bc40d886721533b5c76f820102c2094c8548238a1cf250449550bd82823b7c10090af8d0e425615086dd2179125e43890fb20ad08860b082210146007c0a080e9211e3b5c76f82010d0e094c77282e305ca3afc77c86dd054221b44378817103621f4433836f07a608e411b8eeb0d4e016477d8ec5067a3bc4264811f06c50dbe0b0821b01d23b5c2a78ee5040a0e6422b84411de23bac26483d91bb5088677581610442028c0a080e9211e3b5c76f82010d0e094c2a7836f1dce0f5c1728ef90dba0a8443788711036207c4338885047208dc32c90be86df08841b78496902b1b7c77d449782c2086c051801f028203a48478ed71dbe08043438253040a0b9477c86dd054221bc40d886704720f4c1ec839908823bc21b7c1610442086c051801f028203a48478edf04021a1c2a78ee50cae0a84436881711320dbc22b84411b361324778436f81d23b94102839906de0f4c268816104a6153c228d065084d0e4e338871a86030ef48548ee6844303a40a0908f04410b461c48837046d08861108ec50d0e03a4772811902862b9a112c815001908860568ebf02c21a1c2a78d4b044220ec76381cd184105060b082530a9e03a477282051dd60b44857822102821324778883b08860f2c1de8ec71dfa3b9c0a487490406089476b910507ae0e24441881b10ce08e411b86a700b23bec762833321d1089677580e91dca05042648ef108860b44102832b221a0ab20a0c2d10d0e03a4772820507263bc41128ed70656114400c80b1016e3afc0a08ec5022a2b9c57783011df61bbc35982ad092e0942228c22521ea3b5a112c3931de20b4477580e9040a08941eb8ee708a2425415582b10666434e3749062a12b0e4c7788eeb044a0f5c7738451220a0f4c0ff82d10d0e058412980e91dca081400f80b1016e0e8475f8ec50ce20454156836321ce43ca112c3931de20b4434380e91dca089405880b71d7e0504762811505f22b9c577849d15d508961c98ef101d24254199822520c542561c98ef105a21a1c0748ee5040a0aac15786ef1df60bec6a884971a990e4e1688eeb02c2094c0748ee5040a0e4c40b886521a63b5c0ff82f707b2) (ReplayFast.packedGroup 6 0x3b3412b823102820b3c76f82b5041607f426c83c7060e3bec40d8eff05c20b7c2208ef91d7e1a1401a821510b624ec44d81db09aa419441f814f077e0ec485b481b864a1fb4461844109850c1e775800b1d9a095c15a81fd0dbe0c1c353823910ce24ec43782a1014e206a461c325124d0f1e19284d90462050400583d3118624841e38efb124f24143f6828d0e3e03d422b43c79dd6002c7668257059e3b7c15a81fd0dbe0c1c14d893910b20f1c5d583ff04260b8437fc6851df10f1e775800b1d9a07f4201840920ca084c6cd83c70dfd248626c84410979230e77f84d907a605041678edf03b641943f7c4410aff053c10583bf0731076e77584d5064a002c7668257046239d45d58b87060e0db41468efb152a1aac38d871d0fde15fc45b8b7303b617c4305860920aa2f9245bc1e916b921f660e81f315c520fe775820b0852109c3c990651dfa207e0a783c7216920760fe86810f2e084c214885b1276226a0a0c14110370b7c75f44dd81520c14150429b860e1a9c14d445789ba0dda0a3c20b063e0f9c125414182820b8477c4141859e3b7c053800b1d9a00d436c8669056a082c0fe8685028e10bc22082a31de221c44368929127221740a0821505da0c24181825302c73b148848ed6828f051c22b867104160e7c1df81628d471e542144457829e058e0e68ec6828f002c1678ecd0d0a3b7c01a86d90ce20ad4775820b03fa206c2da881d08ae0e7c0a3814f1d8e0ebc351816288af029c01a82b503fa10bc22b82a310e224a442e8219042a104c20c8b5c903b16d40058ecd006a0ad40fe83a3077e0864763885f122620f4867481b80160b3c76686851dbe029c01a86d90ce619c433182b51dd6082c0fe856110363bcc009804d1d8e0ebc10c8859127221b4151842f08ca0e7a40dc56121590c460fe8257062208e240bc00b1d9a0c5c18c8ed71de2095c86447b58cae08fa3d6c0b301b11ea686188588f4b002c76682bd21e11d8608780ca8dff1a2477e46a3907e086447b88608d431b74053814121860a821b7c5b706dd1a1e27185b709ed19ee10586690ce2094432dc01b07410b4610582ed05a20bd600c801f04a219ac1d042d185da082c17a82510036018c1d08ec50ce20bcc16842f585da19a435982b31df60bd476f4653829e082c0058ecd03fa417c1cf83d3085e111c11b8edf10ce152c14e454f8416002c76682b505860adc1628ebf1dbe3be405890c48a0b002c7668029007600dc7798ec70b82053c0be43938d2a002c7668029007600dc7798ec709d21704282436f9de601242e4434190da219414f829d0cae001c11d430180163b3415a82b705623b7a168c2b31dbd0506053800b1d9a00d40fe885902820a8432886dd20ba3be41708450828321c440f888502823b5c437881b10ce21640058ecd006a3bc40058ecd03fa0b4482e864f04720f6477542d180163b34147c2571dd5050642c800b1d9a00d4778820702823bdc358828f1dce0b44180905d06823bcc2b08ef906de094c3a5839288a33b941328eea87271a3436786d10f52152427586fe86830e8c0058ecd06823bf477583af1d8e053c1c2c04d0b8205f21a0c00b06823b321b7cefd06830ec4775430180163b3434286890d163be477e8ef30e9613a437f42d18d62081c0058ecd03fa39d410c82110cf61a2434582531dfa3bcc36786d10f4a14dc1f58067049d0a3e42c800b1d9a00d40fe8431043608643298221870e08761ea8eea8437002c7668161874a3baa0a0c85900163b3401a868120ba09ac77540e9809a421a019c74b20bd002e0b0800b006609dc77b80e9212e3b92005c03302823b7c343854f01d23b94102800b0db21b7436f8ef91df61a64359821b045e003c0239113067641ac6a5829905e2357c77884ad0e35086e01981411dbe002c36f8efb0d661b6432b816104ee3bdc77580e91dca0ef4773822107aa3bc419c90ec8017058401982771dee002c3518efb0d0e153c0748ee5040a086c10e8d4b0676444c0239098843b050476f80e9043a3b9210dc1411dbe03a4772821d02c200cc77582771dee0f2c77e8795077a3b9c00586a31df61a1c0748ee504363bc419c8d59043e136c2688d50843f1eb42f287b48437058477581411dbe080434382530a9e03a477284c921c20f5414f8429217621b2005c1411dbe03a4772821b1de20bc410f83bd00163b9a10fc16100663bac0748ee504363bc426481411dbe0bc413b8ef704021a1c129854f1a9609046ae83d51dce416c872842f1dfa0a7c611879510da205c43e889906c607cc216421b8436087a110c1411dbe08042a783c907963b1c77e81490e921d84110421f8066087c773816104ee3bdc343854f01d23b940058d4b0672249a005c161006609dc77b81411dbe080434383c907963b1c77e87490cfa088440b886d11f60a84005865e844305840198eeb04ee3bdc3ca867d04a6153c48489210d8e1d7c28e90cc843f0f9c849421d85e23bc410dc03302823b7c0748ee505ea3bec35982ed02c209dc77b8735070a43b20e3c1c7038a009a019c14101d2423c76b8edf040205841298eeb051e1a4c019821b1dce0f5c11c8867103621bc441821d02823b7c10086870a9e081441d8ec702920e2432e874905423bf405383cb21ee3afa10ec1411dbe088485e421b80663bac0a080e9211e))) (q (q (ReplayFast.packedGroup 6 0x244c492875d0546082c1cd83990cca1d1c3a58013029e3bf476385c90ebd12f60058ecd03fa207c10b8029006e3b1c0a78174862b094c15181411dd6082c0058ecd04f63b5c1ec90d7062a12f477f84cd107d12f615181410416137c25e860f10ca24e442c881f08cd183e0058ecd03fa08e411b86a700b23bec762832906ea04b475f82bd05923b7c4218ef8897b082c0058ecd03fa12f442c893910ca21b411c82370cae1a9c003805905423bec7628edf063a43a225ec2a300163b340fe82130fb21bfa0b1cef102c63bac0058ecd04ae3b5c1358ef70d62196c25e8ef90d461a34368860f0e220f0440dc7d90f5d196e105874d07da196c127471184161f643ed87af0e9a0fb41cd4163859e0a8c7788eeb00163b343888edf02c6206c15f8ef90996230c6908b8306d6248656b81f31829230e77584cb103e0efc42d893b113641942618b8710df137c77f481b854605045bf875d1a09058e0a0820b1036435c185816321423b5a40dcb811a2e1d761df906482c7435c18481628e233bc40a08eeb0416002c766881b0e22205c15582ad01621ba475f82c91df11c461058141214a0b3c151800b1d9a219443389391276216447e881f170641940a7875d073e3bf433887470e9e1d3434482ad13c6002c76681fd062e0c6c18e8ed71df616143538d230fee197c3888d24903f002c76681fd07820efc77e8ec70d1200dc10b481b85460504775820b00163b340fe8d05103e205c432893910b2206c108481f9a060aac15690d7003219a41268ed687d3018c12842cf9de23bac0058ecd059e3be41f48ed7103e094c1358ef70d1a1ac4368820b035642140a783bf031e0e6240fceeb0fb23bfc0cc82a30416002c76684c3113624ec49181ab029e0efc3ae839f1dfa1d1c3448400903700dc1df8ec68d471a34358827b0d9d130e77584cd085a1e4c86a43e983320a8c0a08eeb0416002c766825707b2435c1f4831583fa226444e89391226219442f8239046e193c0008216859f0a8c77881411dd6082c0058ecd03fa1a141678ef7097a0c5444c889d1272244c432885f0426085c22b80011dae0f6486b8236897b002c76686f505460504775820b03fa094c12b8ed70d62194c7628457097a3b7c36e80a906120a84438892910ba429c763814f077e1d741cf84670e9e137c3ee44bd862e0aac00c824c88af002c76682bf05923b7c75f831701620aaa18acef1059e3bdc0cc845700163b34342819905463bc4775820b03fa084c42c893910ca21b418a8edf0dba0fa41e983d91dae1ac413d865304963b141768146862b06641518ef102823bac105881705560ab400c8011003e008405b86710dde0e847628efb07a6063c18a842720da353c2378c9888af002c76682a302823bac10582bf05923b7c75f80b105560c5c76b83d907d3132c21342cf83320a8c0a08eeb0416002c766826b059e0afc1648edf1d7e02c41558817062e219476b893907b22264183842a859f3bac0058ecd04d61a140cc82a303fa084c42d893b11360b3c0d543079dd61e5c3ca8eff0fae3bf2167ceeb00163b3413582a30416053c1df875d07323bf41e9879508550a8e775800b08ae3b320a0ceeb00163b340fe82b50282066416782e105be3b7c77c8ebf0d0a1b7401a80a7060e3bdc135821510b2216c49c893b10da226c15082a3085e0fa4778847f08da109c22bc3af07623b1c3ae8efc87d30b3c76f82df1d7e029c15a800b1d9a07f41708ef90dba00d43428eeb060e3bdc135821510b224e443682a3085e0a8417684d90e463bec3988eff0fda12fc261871f07ce3b5c14684dd08ae03d47624307897a0b3c76f82df1d7e029c0058ecd006a0b8477c86dd0d0a050415a8eeb03fa39d4183844109b20f1c76b8257042a216449c886d05420bb41f4881b21710f1e10583e70d6209ec18f824a860f0b3c76f820b1de20f1c1838ed706121a8a25ec2cf1dbe050410585e50bde1d340d8814f077e0e7c82f844107da0f1c76b43e983160fa425e481b8d2213a429b84fd0a02181c02681b08ebb082c40f46a38ca63b12200c7930eb90a6e36f829a83b73bec76281518dbe0c340a3c0a9054105060a082cf1dbe0b7c20080a71d7d05060ed8ed70282018c1908151028d194e19086b104f644220a8ceeb0416002c766825304d643741264147859e3b7c16f8ebf014e002c766803505c23be436e868503b63b5c0a0832100c60ad4775820b03fa085442c885b127224ec436889b054610bc0a38ef108fe0c2c2368efb0d66094488483eb06da09ec77b81510ca642d477e83b10d45194e77583a3078210a43ca8efc82a3007c0a881df020d051e1708ef903b63b5c0a0832100c6082c1f3824904a209ec35990c11ded05060ed8ed702820b3c76f8ec50ca60bb4184830d1de23bec359814704f61c6c77b87ed1dfe0b8476a4653859e3b7c054840183b63b5c1678edf056a3bac0058ecd03fa0b8416f83071df23afc18f83e709b21a1436e8035054221c4494885d0432085420984011b51076e1678edf056a3bac0058ecd04ae0f1c0ed8ec501520c1402c86a107460ebc1d88ec71dfa1d2c32946a180b20c140fe86a10476193c32b82130f521372350c1fd10ca219c49c893b10b221bc109865109b90f1e7788303060f0ad40058ecd03fa0b8416f8ef90d423afa0edceeb0016) (ReplayFast.packedGroup 6 0x3b92051c0331dca028c083cefb20c61cb43ec8efe8147028c775800b1d9a00cc772826502823b7c17884c9056e035c15180cb10b624ec43f8363021e226c214878f10b224e4452886d041607f473b8e751ce61c0c359828d1df21cd436e90ef0e6e3bdc1508433086a02ac0548ec500c6036c08383eb07da074424a87df0eee1c6c3f1866312861b3449e853711e23bcc2af8628851b1acc0198ee502823b7c1788eeb0992002c76682b704ca035c15180cb10b624ec43f889b06c6109c42c8939114a1b8c146429d9a06345c22f8d18814700cc77281411dbe0bc477584c900163b3415b826501ae0a8c065885b127621fc1b1889b084e216449c88a510da07f405182a10db21b7c77d86b3051b1c6c3ef81ed0929050677580331dca132406b82a300163b34132814104323b1414680b11d7e04561618115019607ec1b1428d81ae00cc105872121a60aca10cc0d70066082c05b88430e42418a0fdd10710b5050606b80331dca082c17f82fd2201035e06b90f081d30f64353831081b71ac41f440d788823bc40198ee505e2002c76682b71dd61324217826503fa035c065885910b624e449d886d10fe426c87783631d7e3be408782e900cd035e0198ee500163b3415b8eeb04ca07f41d183af07623b1c77e850501ae085442c893910da43bc86c40d7801603a476640cb9dd6002c76680331dca099440f828c806700cc06584410545032e01984410066050426c80cb077e119a065c03309b2002c76680db1d7e00d40fe8ec701ae3bfc3ec8ef90592429c42c885d127224a4432886d106a07340654163817618d206bc03309b2050423380d71dd60f0440f8efd10b61e4c49d889b0431036e06b803302823bac105800b1d9a036c15181631dbe07ec15f8ef909b2119c1e0881f077e3bf442d893b11361f6477f879304333bac83284d5085907ee10581410066036c0b18edf0546035c0058ecd03f60c7c1928ed70d423b120fdc1fb04323bea0fdc0330416050406d81631dbe136415180d700163b3414e8ed70d4207ec762429d8066082c06d82a301ae002c76681fd07ce0f1c3598ef704a21a04183801b042615fc1d0885f1d8e19943a3874b12263bf4492836f0ebd086610581410066036c0b18edf0546035c0058ecd03fa08647628151061a21c46a5892910ba207a10cc033028213640fdc12d06e9058e05890b2828f082c17a40db888200ca06bc0331dd6002c766825704d63b5c1e38ef68067035c0a380330f4a3afc7788141088e3b7c1848ec5025a019a06bc0d7028e00cc3d28ebf1de20504775800b1d9a1124033812d03c23b1426581d5195e0da4646845b041e32fa06bc459028d019e06b801101b500ce0a384590282019c0b18033077e002c76681411de2019c0b181fb1dfa1a2401983a3028e10bc77581fd1d8e00dc22382191dbe216449c886d053a342c683840b08ea10246898c8916fe062c30981b0853b3bac105800b1d9a07f412b826b1dae3bdc358865304963b1417680a9053907ee1e080339dd6082c0058ecd006635846ae84071a09058e03381471de20504775820b00163b341c681631ac2341420f842104ae09ac5c98d651dae3bdc2258449031e1e0c329837303ca0c8c64d87f708fa359a0b1c147071a019c77881411dd6082c0058ecd075e0ec47638efd2146112c76f84cb1a16095c135841b1dae3bdc6c183ed0ca61e9c3f98ec51dfe361418487e11aa20c8c77d4067828e10bc77881411dd6082c0058ecd03fa094c0b18edf00ce3b5c1ec90d7068224e442c81fb071a0a341d783b11d8e3bf4282821501d31a2c0748ef2851b002c76681fd0426084434485051df907ee77584cb1ad1019e12981631dbe051c2178eeb0416002c76681fd04f63bdc340806705da09041918efb0dbe0a7c438892910ba084c1d18033875e0ec476380331df9019e0058ecd1dee1a040b18edf028e3bc40a08eeb00ce0e341f583ed099635846a883b11dfa112c3eb87f31b0a12448338c9e80cf10bc7788eeb0416002c76681fd00ce09443598efb0dbe0c2c14f8d511a9a21c41ff892910ba084a033cef100c6019c76283091aa2353423a8c99089207920b1c447028f002c7668ef102c60c5477b8681051a094c16782a302823bac25e8859127221b422b84c31df2051c0fd8d4b1abe11fc236881d10de35820fdc2a300163b3477b8681097a216c49d889b1dd60f041df8efd0f2a07ec2639065085907ee7758ef707823bf41df8ec70546002c7668681097a216449c886d028e217c489892510ba24a441a885b1276215c44d8865028213340058ecd1d8e00dc0a08375019607ec75f414780163b340fe82ed062e0c8476f8ec50dba051a0fdceeb021e04b47629065099607540fd44cd8f2a002c76686810e461d8c77d8159064610b421584731721032e0a0800b1d9a07f42668edf0dba029c150890d019513360a08eeb0416205c155837501461d82261c45705460b3c0b1825300163b3477883151dee1a0425e885b1276226c0a08eeb099a0efc3ec8eff20ca130a266c25300163b343ec8d5f1dfe133440e8d6108fe0d9c6a5445782c6002c7788315051a050410584571df21f64005820b0282058c7788315051a115c77c8ef11dd63bfc26682a302c60c5477b879704a60b3c0058ecd0d0212f442d893b113610a41e984c310be)) (q (ReplayFast.packedGroup 6 0xb460a78398814314242ba409f813e003c05042cf88060f82152c49f0547065c0ef429f838203ac0ee429d916a225a14dc941127d0a3e31f877b08ee1f92146c63f0ef6123c3f24247848e0ff2125c533047f237411ac93d117d088649888de843b12ac0cb9066843724f44a142198c16051a10ac18b035d07ee35587f083b7063c0d7416191f221520a8c93d1091051e406864882832504454412d8316419a08ac6050f5d035e0e081de80171adc35a85f0800f1f24002c7890fe5000e0198ee700163b340fe80031dca001c00282b5056e0b141618edf1df23afc05880db1d8e00dc1d5814901ae045410b8859127222041c5874921a904560018ee500163b3400282c51df21a2486a40d780063b940058ecd000a0b1477c82b71dbe0ad4374826701ad036e02280d8800b045406d800700063b940028ef105da00cc773800b1d9a3bac1ea82650992028c42c885b127224ec452889b2152124a08ac03304363b9a083c0450166034206dc0031dca001477884cf1dd6000c77282ed00663b9c0058ecd074a09941b181fb0145001e0018ee5000a3bc40198ee708623b7c003832f1df6418c39586e905aa035e77b80a98d1a1c02003c0051de200cc77384311dbe082421780031dca0bb40058ecd03fa3b5c1ed8255000e3b1419a8efb0d4e08e4432893910b202a475f829f1df21a1416280d68153002c76682c3020d001e0018ee500163b3476b825500663b9c0028ef107b610c476f842f05da07f406e8059068e08dc377886510ce24e449d88591032001c051838101523afc01a80a5042a195400640a9841202c416982b0800f08240058ecd05860c040588ebe8007001477882ed00663b9c0058ecd03fa036c77e83ad0d121d2400384311dbe0c6c18b831d1d8a3b5c77d805907b61a9c11f886510ce24e449d885911060e24001828f042d001e0198ee701b63bf43a4800b1d9a0eb40028ef105da07f408a8edf000e3b5c190812d1d8a02a41528871125222141104007822a3b7c0198ee701b63bf43a4800b1d9a0eb40028ef105da07f41ed8387110e244c435887302823b141948efb0dbe1a9c0034141815201643da82a4822b00cc77380db1dfa1d240058ecd075a001477882ed03fa0c6c18b831d1d8a3b5c77d83db00b21a9c1c38837047d036e08a865702823bec06d90d882831b6c86c412d862e0c8c40a8ede822b001477880331dce045410e80051de20bb40198ee700163b340fe812d1df60c7419183291dbe3b5c762843100b202a41528871125221a41478236825b19640028ef105da00cc773800b1d9a07f43538ed7062e0c8476f8ec5086202a41528871125222140b08386822b1f6c77c80db022a3bea06dc0051de20bb40198ee700163b340fe831d06460ca476f8ed71d8a036c1ed805910e243ec11f41158fb63be439290fc820f3bac0198ee700163b341d282570145036e0fe8431057e43ba065c12d01a1001e11f800705490016002800b1d9a1144002800b1d9a0c7c1478ed6800b00cc773800b1d9a07f40028ed7063e0cac19c83371dca3b7c77d8ec5056e0544438892910ba032a06bc0331dce002c76680a3075a3bf40fe82150726418a002c0331dce002c76680d71dbe001477c82bf01b500160198ee700163b3400280db82c2035c76f800b1d9a028c35088591d8a24e419e829b1df5001606b8edf00663b9c0058ecd03fa0adc7728325064e3b1477d86df0d4e415c4328867127224ec42c88fd01b61f6c77e86890e92085c002865e81b700cc773800b1d9a0eb486a40d780663b9c0058ecd04120c641998ee51df61a9c3e988651272216406b82c3058a3afc77c8443053d035e0198ee700163b34065c1610147002c76681fd0422084c014803b006e1a247798ec7210e3bf2019c00b1d9a07f477580331dca099406b82a3051a032c42c893910ca028c76b80db020e3bc408a8edf066243cc7624115820e3bc406d80a31dae035c151828d0196216449c8eeb00163b340198ee504ca0a6c35090f4820f036c17680a31dae035c151828d0196216449c886d10ca3bac0058ecd00663b9413281fd07b2432411c82371dbe195c11a40db81460a3406b82a31dd6002c76680331dca099406d8287211e134414e40db81b6086476240db81463b5c06b82a3051a032c42c893910ca3bac0058ecd00663b94132820b03fa0be435080591dbe08ec0a086a70d4a3bc477d8ef70dde1c8448280b11dfe3afc26981148147035c151828d0196217c489892510b224e443680331dca3bac105800b1d9a07f40518ef107ce0b44083867b028e036c1598ec51dbe02a40a882a11df6194432e86b304a2092c00d8291074224143a58eff08023bf2083c0a31de2035c151828d0196216449c886d00163b340fe832b06720cdc0ed8ede81b7018c06d82910491028e775800b1d9a00cc772826501ae028c1e982d109920a3415180cb10b624ec43f83630416041c14e829101b6436a146c0330a9e3b92083c0331dca035c05183d305a23bac26482a300163b34132810681473bac0198ee50992035c10580a305da0a3476f832d065e3b1408a8ebf053e418a08ac0d705463bac0058ecd00663b941328114853f1ba405882d705610a3605182ed1dd600cc77284c901ae0a8c0058ecd04ca0adc083c0cb10b624ec43f8363020e0cec86d4107820e) (ReplayFast.packedGroup 6 0x1d863b087a5927e2504454876386ba135a3b0c63f0fca1f9c3bb8af50e1616846c74747822608cc0508d791af618fc3fe842103ee191c576858b0b4616846ba8d770aa617ec284870b0ade1d1c87388d08ebb1f143e186788e8f35ec36087770f411cb649888c085ff0bfc2964725916a213a388c1f703ea2a2a37fc1f5172d1b7e0fa8ba08cbb1e8449589410c7e24fc3f241138432044a307c7bd0c7e120c3bd87e48437086c45041438f7a120c195407d8286077403e8087037e4222089c2331ae602846c18113173217fc21286c10dbe36143e088050cba327c30780a11b061094324864b211a17946be86d50fe601c477684bb027a35441a790048dbf360c31f87bd0eee1fec3d0892b128224fc3f28483091235a464f819709591b6e0f98aee8227360c1198d730226327c320855f0ff220146c287bd09121ddc3f28947123a235c328860d211a191c6be858b0b4235fc38585090aa615ba089c1131b0a1b66402855e8d6f103c35ac7790f411aae30383248b8f12e400242ff898622f2089c18b1b0608cc6b980a10eee157c3fc86c10c1a191c2c582ff15de0de41af84ad127e250448a87430e1a1c2c6a88d7f0b3a041436a8f6b00ce044c79f44ad8f7a18fc3f287e308d2121c38581e3095a354217fc60d0c8e162c3de863f211a171c2d08d7d0fca0bfc6bf46a18b4e16ea2e3c18b08d2121c0f180f31aa108ce11981eb0b8d107e210841f17410dce19383728cf713c482245c78466171c32ec1e71731196e28485308b8f08641198d830b8e17ec6be8657a11a19460f48aee8b8f02846c1860d0b8e08ca307c0a115de0d7c1bc8067018a3cea2e4c745125e24c448c45c78d8219040f486490c8e0a3c57787f90b1616842d18d851afe35f43bb870b0a12154c2b788d1128224ac45e89150f4214c41378742899f1814267400d801a23dc41143258ee20c92119c2190466327c2e18233194e02842e386c1193e0d744028ca90ff210842e481f7157917263068777211a191c650858b0b4217ec65185058f421c2c28289328b8f08cc64f855f0b8707d45b4457f91f2238a2afc60d0c9108ce10c82328a9f3c04767825b1db1130e4a088d0846708cc05084c30842104c22d8d64898708cc050854f038607dc0fa821d17422a2c5ca908d0ef22e6c36285fb0abe419c0f085e70302037407980f5051e191c5c88b9d1746162c23d857f0e26130a2afc21d172a1de40e18469096612bc5d18b910c7e1ff43d0892b1282223c49f857f0fd2060438981dd01ea2e722a7c23303860284306818b025a191c147864903ba11a4257858b0ff20d7418381f70a9d0c1e0c583068a9f2bd457386c115ee12ae31f87770a9d08ce11982191b0508ce3e380a10abe2e6411984aa8aff123425e44ab93f6070c05081f30956087483381e115de179c0ca908d01e6191c1248d7d1aa204d409980711da112ae4fd81c303e6419c0f08aef0bda03cc07586350de20aba119c55f173210942ff8469096612ac2578d851ad235443bb818504660f944478941108207cc577908d1afa01c40d4815708b635822afc60d043a04b414786470c9235a423484af1b0a162c3fc87791aa218fc1a786c10a9f1c343a187e905362452267c5ad099d14de2d385f702ba1d6c31c85bc8a0b1d0c27cc91d1235135627c85c289a712cc09644cf8ed2171a266cee31fae09647dd43258b5a0c92264c18b03ba06cc0d780eb02ce0c32261c63f112a224c47c893111b225142b986230fd512f611983e4895b04146bf4495865e1e72249c17302d6009a1fac1c303c90fce1f985ef07e9115e3c4844a88a3063c30381ae8897201c1b744358b5a1dc42e343378d7e1d0a003c4ad000d042e2bd810a85ab037416a433381264212197d08312590c36043807d004d0c263ad879c8143304c19b8c13061a0cd45bf81f315a602848468d0d032e127c0f180f31a060c2468482191a260cb440885e505d2345436a8333090e1afc81d430d982602840cb830913be27846858467065e07dc0fa8ad316fe191c0d981af00fa021c0998167061910ce30881ae88530f8421d83fd91220fb649e88a087d700f406a43e99282223a1f3d0e7111d0f6e14d892a878f14241c9c94111ce177a1c6c8b511650e1e4a38381923a235a1b7c7c10fe5028660980a1066f0cdc64443418ef2101430a433783d6079c6858b7f066b183419640a19826341c05085f30bce17941978d0b06223424304860d0c0234345bf8d110b4e056419a8d1510160ba219ac2191a2610440c287790c7e1ef424183330fca24fc4a28941126224ac42088e90f4206a429185de866708643fd8d12865f07d43068b7e81430284196c8110c910cae1be90708143304c6838d0b03ee07d45698b7f051e028468a431d8966419a147c8050c9102860c582191a26102c3bc87fd08ee028468487bd051e24fc4a0892b06390c960b885c6863b0864689908d1a1a0c662fd86bf0f41028610c8d130ffa18fc0e1906703ba12bc06e80f51a06343c38987e9128e247446b8647211a162c0508d0c862f02cc01343158d2608a2188c49920cd0c36013830b83820772184c4ab20cd0c1e09981b2860324c444942ff8a12154c83d4141828224fa17ac8a909ad0ba625387f30c66077a06cc01f01b10b5e2d685c685ab030409f42d38b5a170a054c6e30151)))) (q (q (q (ReplayFast.packedGroup 6 0x6ca49ac215193d24c640c8934925f20744a249298d3613f2493c4050f39249603681b29247063c0d9491d8c4615a248dc5531045244e02484fe9223142444b40f981f203fc01344f780c613da486c6c50d6d241e04881aa9007200c3e089058efe1fc2481c09103651d4637a87dc872f0e5c3a846cb8d9619e2480c5ef036523f664f88fb831606ca47cc6e30e0123de02f828891eb13bc3a982d28db7201437f44b98972077a001cc291732000c36d48f38702251c3f4424b89e218dc12586a091e312542de48ef8c7e06143bd881912921f8a467c8cf128d23b62b783870fc5035605680d491d71cb429948e98086026a473c05b013523663bb88d891c712cc3e448df8136006c0ba47c98f921fca429c38110a5237638687e691b31c2c3f148d78c461f8a468c6010c89233e1c08572919b007c0ba46b588221ad2464c5090ae1230e02184fe8007000c2ca908d1af90676305880d0c89000e5cc80030b4616846be8d7f0bfa14242a982191b061afc0ce81711b02180414786491b0a1fe43bb870b0ade2354460c8650e5a1e840d38530916f13c43508563110b21a4470483f83423bba39fc575070e1f9a0b8c63709e205c435046a9906a2522256c601051d0e3e2b7873f05ab41e448f42338ae20b542b4419d82aa30a40ac81571b0210d46b0419b8a5a08cc2b140a38322009a019c1dd038612fa001c88504a62e644fd89ff033641646c085a70bf222dc0d3819d0432360c208841d1ad2358461481e7193e065c10e829f1ae60e3c001807f011202540138d7d029a07740ef80f501e611a425c8d7f1aa2361431e85090e261ddc3de881d128a1faa001c21d1ae6065c14f8d6120b236044fe89f90066000c0518d510556216476f829908623bc425c83cd1b0a3bf43bb908d0eaa1d5c3ca87931afa1c3425684ab107e2514177850b0d510e3e0cb8ec700fe022401381bf071e054a45cc69b0a0122de0cd81a31731066e5cc90591b0217e410c8d83033622dc846864b1afa1fe44028d850d7e1ddc41487a0916f2e6482c8d8102b230a241bc32f0b71066e5cc90591b0217e410c8d830b4e20dc0cd908d0c9635f43fc88051b0a1afc31f87770f4224ac49683932106148431b86a0906f06845cc47f58f821fd2006c00d106d10d63008434916b1ef43f248b381ee161a44fc805113d229e4028006914b1a4428047238e4615ba44ec89d0f31228635f85328d3f013c34f822e913f1e241b7489d8bb214b244dc7c10fe1225e2a9856e9127130c2b7488f809a1402446c70d091a1fa2444c24107e5221e385856e910b044c6144883807e010c2e248818ac615bc26188c690eb080443a44ab8ff612aa414c5fd105121e60f688b689bb07fc26e487388423b7211bc1ff046d13de103906a8713080c1c4438b84060e2a11dc1ff047508e60ff82388543080415044e389c613da2dfc5a70b7d084e0fe82128ae318f42b845bd8b4e16f22dcc5a70b711f9631f87e483af19040eb47e78c7e1f9a3f1c63f0fc51fae31f87ea8aeb18f42ba456f8c7a15ba2b9c63d0ae5085e0fe8216842307f4108486f916a223241ac8f91069206647c881890db24ec45c485b9276216a434c91d119920e648e88388d5324c4354481d92622072432c931125d207e49e881e90bb24f44644857927a222242ac93d10f1208e4a08822909f250444f4849914e2442419c8f71065210e489889c907b244c41e483f927220fa112c93904491aa648386a88cbf240432f483f91f6197a41bc9030cbd18a647a8628906b23cc314482391de18a240fc8f10c51177e47585de903b23a42ef481991da177a40bc6a5047b07fc11e47e98c7e1fa2168c20b05a1205610590b4900f0f14872472184121c82117c205045d08b6102822c89fb13a427e450389d2140a3a8c5b10ea11f86104906e82a716cc0a94229840a08a2115c2050455089e1028226849f081c1274251840e0942155c20905550936103824c8493081c12445cb8b5a172a2e2c5ad0b89155e276855689ff13a427f450189d2140228dc4eb0a350ace10482b2855b082415642b184120ac2157c209055d00ce0198ee6873f082c1cf43a184160e821cec20b07390e6610583988737082c1cd44578942115a329c2070ca51f4e10490a48f8b06240d647c38c1219223dac60b0c91145628a85f08f4f03cc3c3c1c3095e07823b0c03d013113562d6876f09a907ee3c381fa8dff1f042e3441f8bde06ba1afc35f0e850dce049818b210908fe47c88ce846b142483f852f046708d44644171847e14b2075c0eb01de009a0a3c17108a1044e089860b0465044e08980a1083e051c119835d0bca1f040fa8ba1100a182440086c10fe61fc436a83732031107e3068232864b20ac26b4315840a0c52119c28f028f044c11980a1064a107c3058113064a02841198147083f107c37f81f517422e8c3fe87770c7e1ef423887a68e8f07d45d143258c1a051c08980a1064a108420384131ade35940c78a01140607ac0fb81af0366329c57a8167061a0704264432582261d1c05081f7064a1d848468af68ec31ef423886490c8e1fe43b047a786ba1f942ddc14109ad0c9608981f70e8e08cc05086490c8e1fe42c587a71b2e363457b86c10bf616846c885090c76119c1928d950b4e13c429688bf127a232446e907f039a16ea3d3c7bd08e2) (ReplayFast.packedGroup 6 0x79c4cb89870eb6265232bc66d0f82195c3f85047938e27343859046a11f265c35f89909fa33c047f082591fa14226844898103da253a844c1e703d22532843c9bf03ce264a83dc4e909d618442a6506f8e4a073a391c4f114b91b2e53984f114fd189e284863b0bfa13c40ac86a102e2236c26187228b831704281443989621f2221bc4390c4e10da364c6c90d95304e2ff8c130d690f8e2ff8779030a1ad4208892b07d20f8a835c0490d2e088a832c6b104ea1a4c115800f0499418e121806a8ec304dc3b0505f84120ac43398026816302c4155505d8d26011c115505b84ce0b0c05042838d260a0c020822a849f09f4127505790c220cc0395055850a0de2154c1e7131d09161548244a09b33a42788ce4a07b07a459d4f5d9eba33b281dcccd1c36403e2448e0a849f1ac402f824e8dbb1b741504fd78e5a196a124c06304910446088805500e53f3e23e847708e2332a7ddc48f090633627b5c0571dfd3d762408e349ea7015c11e4f3f834e01ca77fc6a704753bf654a8ac703ce2aba2eec1a316a1152e179854b06c50f7e01a821087bb0f7c2ee83dc846b1b8c359857b04693bee01a905c8a97152c15043fd88060ff277cc7130fcd3b363bb87fb0fc5195e3398ecd0cae1c6277bc6050ed20b4a779c7030b11150e2a186910086140a4efc5f513bd1a5634686950f5502d60a680b5004d23763de88dc9de31c2c443877b11e5021e303808702de06b2777c74921f13bb602186910a861402775c6bf137536163bb8d849dcf14743664ee58d823062769c0a10d823b4a437caed018a309a3b7c0c90edd0eee3ad83ba8edf031c556410d8ede043416943bb8a6e0574472886f07751bbe3e986ef0fc218d2771cff9201e0adc15d82b91f9e40f41738f529dbf1bbc1564edd82a23b4276ac081004d34460de8d1109023b52225c44b0bca0cb276cc0b303c203426cccd99082210145d24d99974e10746cc4ed78d3208a276ac89107da10da768c63b0192073a27bc6b309ed3b3e3008648916b1ddc45a404f8096013c2e24ecd8cda19cc38e41ff83fe080c1f14ec78c3a15ba762c6230add3afe43283189cef251c1c088869ceb154c385856912821f8a714c2d31c520b5a3a6c39b0e9e1d343f94e7385ae0b4c0a78e29809a05d26c2c79d07b61f8a2efc63103c9078602280490b8903ae0c880ea832b0e042ef40eb81d603c60c881e303c20654844408981da03c4013407f811201fc01342e7808e0b9a6c1c0ad021136060b8852d117e35fe42e81cd20fd35f633887729ae7183c14e8c289ad3183c67f4191837e06440ef48958902061c68881bd112a05840eb457f8a6e05741be857e843720cc48741438286086c30748b78aa615ca051c1950145221e2ca85530a12221a391c5950aa61c8c45b4d678b42192a1e3c187078d35862fb85fb17d50ba640582e89abf1de43bb8c5c9abb39ac3878dd69aa3128c07981e285d319242f285e705d124c649887a09a4b129c3f94d238c7e18f45a34d178c12168c3264d11830e344268ac5570c69344e07389fd93fa075a4efc63709e2277a688c4810681343e2de857f8afe0ee24fbc5e70c9119ae33587729083012c416c69d045d1e7e3fd870d207d16fe35f84aa8a47148c7078e2b090e36c2291c5231b76120465b4523891611fc2468ce28353169c2df88db11ca420c1c9882d125a06a4291879e8d5f03740eb45cd8c6e154c0b88731116d16fe2d385cd0b7e1abc0d48841105a0e4c49b89f68d5f1484294839312561e7a356c6af0d5a17c2686c7190685342668485829a1716541254d09867a1602442c6370ad222142de4d079bd61fec6f642e78d320b9c1174d058eee1de45924d038eb618dc4784c9f89e21a82644c7770ef238a2445c7770ef22f4214ec29d129515fe2bf888a9853120c1a04c1387b6183a1fec18506fa120c3bd814307fa0f822a5c54b10fd05fe04b818f210905e60bf801302f12e662088c9c97031ac41284b7f8022026a577c7951eb92b4e2fa88b693ff1c343f449fd90a615d24fdc7bd090e1f923b0c05f0ec127e6276863493ef147c3cf4245848a009a46ec48711b924e63bb879c8caf12943f9423586761c72001c2350ff2157c00146518d2e140211ac0030c1a27ec4ff823520b2162c49c816902de30a410c828f0226360c6c286571afa23f46bf8651193e062c0d9808113c7009c07dc1c101f60772328c003046a30a482c860d0b1608646c1828f1b0a195c6be865111fb1afc2fd87770c7e154c284870b0ade23541c08925128e187c3f14657800630a408980970c1a195c47e493b81ba11a40f149398006183411a85c505ae1a6c49c80030c1a08d42e290590a7e06aa49cc501126b220c0d545978a3617c211acd810006183410c828f1b0636142fb87771852044c49a82351ac21d6c29b9083125a1e643ce86bf080a165a11ac1551b0217dc001860d0c8e162c11a8c9f0cae35f435f81710a1219466bf85a10ca124d6001860d127624d22cbcd7d1ad2025c49142358226000c0c58d810c6e183449c81b3053e0704036809715de07746be80c50b2e03ec2fa84f1046a35fa4f0c60d035d277e2dc88850ad5250611f8948927f16e449ec32f0f3124ee0018c29022606ac0488650924b1cb440e85310302249249cc0030c1a27ec4ff816702da30a401381130102)) (q (ReplayFast.packedGroup 6 0x42de35f90b6a29f1b142e8514d8bf61afc28485a71261452e19285d0a29323542ba51478b4641628a2c779030e44ca8a1c74305aa15d28a0d1410b26166c5f45141952e164454c50798a2622b2559cab30b3a2ac2289c6bf0bf6219428985d9063122c683c88b0913b165444e513f8816105c2118bb6a25b106c896513d91fa394289dc55306ba1be269dc6bf1a75403e247900ea27337dc2028e1aa26f37dc20d8d38a21b37bc20d8d308b7344342dc407b829201ea89acb0d080a2c6a899c5091261227631b84f10d7e227248fc6bf123d16e62fb86370b7143f646d88e1053621a487e87e48a2b1e2c28a5041a0821a5e34b84fc913b17ec44e5131a136050485c512f8eee06f424487bd087e425c4a1894507da21943cc83a908751916304859d0c8922762dc88e121064244496889ca25b1b042e8512b8de2155a894c5090335449e20583188d6b1afc35a51258cc21c72891c60105ad448620e84111bb5447e31b86bf193e05c484185d9125a0c6247ac06f04951e8e35f8dee8a27219439687a311ea14b207ec51301f944761208286a237175440f47898f121fc288cc5a120b1445e35f8e2ca22b1de4205879c8d9b1a3436650778aa626aa2cfc59f20ed444e35f85950e8544463de86a92135443e2c780e721ad214e2c780e703ae214c86b510d87022382885c5530986208c884c5d5112d441e35f85090df60e3a882c66d0cee1e34864466f840e19ba880c6670cda1b32356c6ad0d9915562aa863491e317dc47850fd8c46159287dc469116943de1fd83f30f0a0e7a48fc35b123d43d6495829b0fd143ce0d181a7049543c627f84fd21a2010c3488290a1df13c45ec443f8eee1ef4244865c845b012c11642038df61d12100c201040610fa876c5950b91439635f90e4a1d721048688fc8a1d3180445cc2d711724272873c6fb0c330d6c0638f408923163c24890c48ad71f4c31a45678ace18642b5483f9d9220fa872c353095534ee3608d3a87b70f6c18c48a58a7a2292871c5790c6943862f285e707ed42ce2d0855689432fe42788bee800b202c25080049d93068c0d38ec88d370d5480a42238d360124111483f907e3e4a374c6e9055920de15383448b0b03dc2c24587883a42ca081c6c50c6e13c441b40fd81fa161c0818026a0e7126c83948f7852223dc04d4347891222d2122c347048a0d12493c779124d35f63318d7c894b129422550dd852a10f286dc06d02aa092a86cc883035922be1a8846d0e1e135c3a184f9115d41f63ad907c9f9f1afc3608ade9c2311d42378e1090df3f3c4378ce2a1af1c3c45b45c98b921e8248ec35d06b2028248bc915122e0a6c42e87e5113f186c48e44b7896e227a48fc599018e1bec2b58745047e247a86ac6bf127f17ec31b84f10eb624fa869c80506dd433e2a985092179433632385e30b0d34363bc87771c3519be33782090cea3432864c4eb0b5e17c2067c6fb0e81033606680cf004d1f1630381690f8920de2fb88368fef0c8c18f87f687230e440a950639e8a16dc78541538312054a76bc5e10bda06ba20fc5e5083d01ae0c6806a8a2f145c83142299dae08a434e87dca0f7082c10383f89fa317ac2d8839f07f13b960498fd120f521be237886e861317dc18449c1a1361ef41be89ad92860fb421d49ab8b4e18dc40f48939382270c0134821935a26ac013479b8d7e3b9237cc70b07161d0c2e788931229197e45b850585aa1d0a1c5c7770a09074e3bb84c303a6429a03dc7570eaa0e2c410865e80f301e4000807a89e7165437c84f30ac517463cd85d10f45092e2ca86bf049543163bb90c38e161fa41c388b6a0fb18dc2fb86bf09e220de41b87a2a01b0d948064903831e240a07ec0fd20f912562fd863709e21d6c24a50bf8c92179485f50c1895e419a4fbc9f703c542fe3e084bb0fe542ee2ca90baa17b1ddc3de870b11d922f632085530a1214b445e84c30726074e0e98570a17718dc27885ff06321afc49689332106424435081a10a6542e61ac84d6a16f154c284838ea16b18242ce8646a16717fc0ad8d02a16311c42358c5ca15f065c25a81e2a15b056c0b850a1a1422cc423b8b18a1531c2c2c787408def154c38587e9128a251c4328301070213e42b787430e82176c2e7850f0a221b0435e86f707c20f943ce8749047743fc11d50a78c7e0a6c1c9861f212d42962d086470bc6179c2c1863103b9428e31b8c9ea14311ac2388b2490df11ac2388cd68edf1dbc4374d1186fa3442685c5f51a15092e2fa824a82e317d40b85055827a41527ddc4771f753bbe1d48eee911b1dec44646b58bfe1ad243cc1f110f1426e3fe909a8b831a6c2e0476184f21d826b0c5ff1ac112e60cb84b8a13b18042e24841879e210226ac60309a9426e3de8471212d42663858ec50fcd425e3bb87e4892b12542dc453980c214e428d48818aa6220284ac1c303b9424e0c581b3053e0c32844c8111d9d3f4633686670d9d39d62c78e749f931804169498789da19cc275866d0b42261c2c1454f89d213ac33686670c12168c2a38549012a1b3a136c54f1fa209cc1368fc8a10f07a44e35047812e41ea4c3c0f70e361602394c27f0455195e27685af004a00840e88459039218d43e888110abe4224339866708c61c04336832d0bca192c2d086570e32182410c86cd210e18043948461208e) (ReplayFast.packedGroup 6 0x14242a987530eea212c46a88cb1f921504768910f09de14040018dc520fe19841b280c10a7205124dec52101da31cc4dbc8fd18d924fe22e8ed10005240636c852091e71484303890301da1aac36c908d20b2393c698910d0b1616843608e490aa61be41aa80031202173c85e88f2920334c488686c10df20d54001843f11e7117471648b38c0e1aac36c908d20b237dc6f7858b0b4223f46f848758d8a106c3d047058e1623cc44b46f782ba340a03dc48f081e01ea366c7bd0cb914be46a872d0a5d1ade36086b6831306240b381ac8d5f1c2c63642478952091a2c1c015004605d2290c521037203b484686cd17be165435f86f717ce1ddc3828be10b4241643238be30bc624fc5dd858308b62f4a2c1c4f10bf6190424487bd212e250c4a2894913561cb40b085510a5a160c2ed86ae8e0b1afc2ca85530a121c2c867838f17a61bec22e80028def42345ef86bf0b2a1f04402828f1d9e192c2f28be30b421fc444e8be10e061d4c2a985090fba1bd41c746cd83ce1482310cd391a661ddc30b452181da2d742ff81830c8214846398777211a31ac30b8c6d0b424164637861fa1e642ea30bc595110e1c2c2a9850911aa23b430f881c8b970b5c2e5860321a114860768b5d0bfe1f04846880518d63b3c32586bf0b2a31bc2d0863709e2227463687530aa614243ee86f5033514361b4911c89cb0fb421e44c586aa080a1f0c3e1170e106c5dd43e1883a1094690437f805e1a1410b40ed83d603b20ffc5a11165074e0fd80f78d9a41a43ee40ed83a6094c37b80f70db203b420b860d1206191c8b1858b0b4214840c38779063224ac1f483e106fe061c3bc831912560fa41f281ff12664244496885d05361afc2fd84c50cba429c3f4888d0c36188c3dd84e509e7143428584f31dfd131626186bf0bf619044e591451902188430f86170c3a442c32d910f09e61c1435390ff1ed503b637b81d301ee1b6430689030c8e458c2c585a1098a03b4205852198ba23f462c44c598a231147788c4c81db03dc30686470b42162c37b81d30db2240c8b186bf012217ec28e81d10d56241c2aa81670366055427f81810bda063429084c1098a1f1c1b480ed0206224a290c5fb0c823a9c7749029227614843bb89308ea3183448140f78dee07bc43a84cb09a21d445b3877701ee1fa44a384f9222521d60f7875116ce1ddc23e80f710e91d463e08805051e3b3c32585e516c61fc444e87030ea61d4485b45c1809a170243ad0f5063120de20b842316ad11e623a84788e8b179448041d383d6074c4db86f70c1a1b64323858b0b42307c47e8c1a83a707ac0e94707895220da0e9cc7508421bdc36289b70bf614743c786d520f210bc30686470b1616843a2916316a21ddc32e87a10c36188c3dc892b125a0a6c0e9885d0fd226f4279870d0e0e0d742e48c3d0df630b443a82a706ca3fa25a8d16308421b142fd81d118ba45143bc835d0b923abc75286fb228613123a2c42f08421b142fd87450eee11f432e87a10c36188c3dc892b125a0a6c42e87e903a626f41ae85c909561c1c27986fb187a21d461684a9054e3fd20e9c5fb0a12074a3a2c4210d8a32041ae85090aa62d44628907d190a144c46a89190ae2443c3a281d518861bec254900d186545162fd864118ba4514640514386ca30ca83cc6f70a3a1e3c36a8c7520f226da89dc5fb18ba32046428779117b13c445e507988421bdc36285fb0c1a4334323858b0b4241e421f8c6306ba0e2a83cc4210d8a0d745a88c5120fa135c83c8c8496a31aac6428b5120094336237847d18d119763bb865c98eb1b644db4b518bf61654081902f02aa04f40d549c18a1216448a149b783d607bc5a881ef03d61bdc4db85fb0d8a10845b3877708fa1e84495829b0fd203de381870d0e162d545b085a101ee43324dbc6f703d6201428e878f0daa27044db9034938314743cd49b9882e10842118b82936f10842118b508def07ac8a5860d2276240c32385a10b16423436c89c1136e26e463d8c7522c6315c3bb90c50816039c37b835908ba30aa4e0c9030c8227046308c7b18ea31dc0de91118aa618dc2d39110938345843558c6118f6312c62b81bd138144ee8a5860d0c8e16842c5908d0db207ac63d8c190f3631d4210913a81db03b4059813e8723059c1c8516388ea11f462e46118816105c62240518c2205bc0284145827e051406e858b0ae1384623e8e10a2c311bc23e8e3aa29707bc84681eb16bd434e2588765851e179486945ab8eca0e5a2d4c35d0d82452a072c6c106ba1d0a071cc5102b63212006c9110ae216a42d584f30a5a1c2438280e301ca00328afc7251da114be284858d0a5d24d649a90e8a2531afc2a99128a2bb05540d5515b8f8a009a25ec187091612f24fec70f228513d62c8850901ce27f2006c4f5001945662ff84110ef224c28a7c7031221447e1b6813e993f106c8a749fd890a1c3c4fe41038b2a447a03dc6370bee169c0c387790c821b14081890d087e24c4495892d0a160fa414d908307c2425c64f87bb00f5455e02d8026921b17ec48650b78b16168c2d08b5f216e2d828aac6bf16bd3bfe87f8efea2a700bc10b4391838a0e422aac08b02da06aa23cc4791b4d071e0e38555004d16e627885b9122113ee0f080d280a313ec44181e1009e0142488c58d122145461b083511519))) (q (q (ReplayFast.packedGroup 6 0xd442df49bd8632135c59e835d137927d61e482ea816b183405a82fe93e72a6c0fa8ab4939707d454d49bd82fe2b82041c18d0106421249ec72d034e196a0a0c1410c1d22ee56686cd83ce2ad226ec4870d99125e24b84dc8ebf1fb419e871e8a071a44281464d8c1a1932343c5b70d0e22ec3af40d181a202bc0ee48bd8b4e22f2493c74907110ed634483b5006e085a485c681042d189e1eb86269167095c10b487d91662e3c43e88b3171e242c69b81f5183924961c38ef8921720444598b8f183a079c64a87591a863b3c68b8d4509ca34f2246c48d1de122ce19a8d37116632540f58c1c916718344fa89f31166191c480c18b0366424c479c133037e0772459cae3066a22cc69b48d7820a42ba459c1f7183922860c680ef03b921be2c790c290db0b8c82e43ab90da0ebc1d5902290db3e641d28f8c82bf05240af48518036007c08447058b1e1c123d7c58f21891d2e83788e48ae71c2c2b94627a13e21147a98659071102d60ef81b3035e016c01f80b4816f02dc15546138b6616b40be46078c0e05bc86c439b8e960e6a03ec18b00f9075e0de81870902075a116c3cf0459124e24991228ba7004408445a38ba6176c298451785d2356c2d18d570bee1fec3bb851710221f0c6a986bf184218e403d875b08c2352a28bc5171aad168e82c8ecf1022000c3098d530b461c1c57346139d9e204400190590b1618042d687fb0eee184c5c886ab1a96105c28989452136353c3e38627193203b40f88ae68c4f062c0e18627212a18d43f485790e163552309d0590b1618043fd8777084607bc2898c99128a426c6a7821d1a9a11dc3f4870b1aaa16840fc8ae68ae7130c14d85728b2f184c3d7425f9f723f1412f8fa88017002c2cb47f1898e44fc6f047bb8ef60f923dcc7c10fb91ede0a681748eeb11ec4ff4033831600cc17f4575898e1ff400645738aea15cc2ec88d68eb303d485242ff8316078a0c0c2ff1ab61fec3bb908d1aa61d645c881811aaa168482c861f1aad06062fd85950ff61ddc31f90cf0a12185c6a787050302060c234906719311d668468d530ff6183428786470b42355217fc8050db20a3c3e08ecf1a2e35842f2864b1aae354c3f8858b0b421afc27887031aaa244428482fe8e0f07dc61044c989921bde0df90928d93182c40486488c4f11a423890671a9d0abe37882ae8a2f05646104085810a145a310c805217d17362c790d6838b38444374153838a054a1cbc785072d14862fa90a28a2317ec49241a98bfa06a2287c58f11f914062d68ed889e716442e644e58b1e189a262c6c9052112f622083fa895716cc2d8839c891f1fa42ec9098887f1c2c6e8434585260d12207d121177610145e343c789e222821cac4851c150e462d789f88487199c33b877282a70e540a9406b848601aa197c86d1215080e1ad8202819f0d6c06743178d821312153c75b0a6e0cbc2e8413f811204fa0a2c4e5128501ee49e85bc801b0514006852101da0c5c30686d90c8e34342c585a100f6435489e8e5880f7148430681450db2191c2c585a1137a18ec0dc80ed062e34342fd800d0d7e01ec2558091054e23f47288e15120e13c40c3848f02aa428c46d90fd10a2030406481d70006037488f42a79cb23954153890680f71afc1c888fd1ca2294c70a8a5700f50e4668685fb0c82396470d8e550b4e061c2079132862f0514006852101da183436c86471206162c2d083170d7e23f4728892303b601b40aa8d0a862f396469c8e5503b61b14153c50902aa05c211dc75b11390516006852101da190430686d9211a191c7278a51149a392c2c585a10eee17dc7248c6b0e16154c0dc81451c26061c2478853218a1fa46de80dd1286251484189ab10ca14dc3db87bd0d6e37bc7168d31072202442aa8369036604fc2f6818d062d051631b85f70eee240c69886c1028a37bc88686f6828b240c698870b0b16051448a84c508ca000a0a2d10b0f7a116c716400d847617ec0a280ed0a4222cc30386d920b234342c585a1137a06e431d82a704a610fc495892d12660fa414d885d2122003447e8a531c2a295c0c38405091e223414690a707ca1fa431187bb0f7213ca006c4c31a1a17ec5338a631caa0f1c35f85090aa6003221fd0590b161b6468686070d5610fc18c88fd080a385221fcd0d22720c62153c0ed1a1a17ec28e85210f1e1b54255841b0d8a21d4754892b126621441f4829b09f2131400183c7087e23f47178e15030e12f42478dbf03ae0f943f48365054e0374118870306850f1e3208e1b078e3952255c5fb0c82349c0c386208477051407685211166190436c908d20b234347278a4b149e384c2c585a1091e31ac0c384051c921c1486281b90c761c2c2a985cf0baa143c28880e70fd2250c4a2881f10ca0c043dd87b9124e1adc1f28759047505162908607031e021c479851d117205542fd890301da22cc48090590b1616844de81b90a0224ac49689330986054484881450d7e23f4897893f1c5d0d3e1a784aa8a730d94383414583723b44001863b0bf634e472a86c50a12154c887865b1b8a01b41b281450182073a280c0ed0a4222cc303890311e641642d0858b0bf614043bb887511fa34ca280c5210c0e23cc0c7851d120203b44598903010e22e40aa90590b1616844de863b037217ec35591371a72395464f88750a26) (ReplayFast.packedGroup 6 0x34650812d119e1d6423480dd10de361a44ac469156920b636c82ee8f230cd4177c79117360bbc00181f518551e4617780030f222d4c84687108f2f1c445a9479185de000c84681f51a05036602280d902ed0bbe35482ee8efb07b45a946a98c120cb2177cb9b18561df46158d5319420ba46c6863f0eb2361c0348219065a362c2f386010eee0c446a88d891aea06042d386390aa606ec3de86a913f501a63c882ef00d21fe43e18d568f231e5c3fc864b05de1fec3fc8ecf0f220bbc0348c331b2a36440ac85a111ea2bda3c8c7970f22142417785fb00d21fe44168c330d7e164429688bf1d9e420c6ca81590a4120b63fd82ee8f2f0bbc0348c9f0f2d1e463fc8ecf0f211e5e3fd8ba28f230bbc03484f11aa90bbe3fc855f05de08645d087f91d9e364c3e18d8b1a961d646c784e518611df60f98af08ebb344c65642ef84320bba39bc75d154913de0f48b5285df329c0348d970ffe000c19a8d3083f735ac2088b9c81ef061c429406984321fe43e080690006126c19a8457094a112c0c080f703f6359c76786490bca226c2308edf02f2136417987dd07360bbc27b873b0e6e409c3be8f9c89ef13dc3988f8520021df60d183a7172513de7c3901503461e5c5d042ef85de1cec398900685e71b8c89288f885df3fc4177900483f703dc0348003094a0604225845709361fe45cc81fb0c92179444d8edf1fe20bbc26c900485df0bbc1798fdf09ee3dba0fdc06900060cd4174821903f630c46d48ba083f72e640348003066a12940c0844b05d21fe43c887c309b207ec39d900883f7112c230845709360e6c44a86bf0ef9013e027882c81ef08643fc87c103f61f0c07b4d4f954a079c5454b99843201a400182e9066a115c5cc8efb1a9e2d4a77dcd2108223ba60f38c249733329c5cc8b6899572a943c0c1f916a501a610c80688efb32840f38b9a80d31fe44008c310abe1b7a005c06900151d760f58abc899f07dc00141b5836a114a10fc49d09c104562d68ef70ed2133c10f811509d21a4402685830f021df43db86790eba32aa46fc03f11bd15fe3ad84050afd225626c8bfd184a309c611837d080a225468882f31ffd1ee63b887b884cf3f7c1338fd49db3013427f4ea597463a946194ea783d632a2752c1f315ed38460fb8af6995b32b461141c9804200940e483909b53079c6534d6383e60ff26adc1e907f9356657a81f31741355e3fd8d8c9aab1fec6ca4d1382ae344a6a9c1e71855353e0f48a8a9a9b044c6184d4b95ea07cc6184d4395ea07dc6184d31974234860f38c309a2705646b14d0b972a07d46124d0383f22a92665c1f715e932b60ad8157185d32ae37287dc993f1fe42af4c9b994e07ac6184c9583de329a493c3a9124d31d609d806698b301243d646278292189a065c0ad01951ca60208728972303245c8421b8d8e086c03b4c21818e032455b4c1b879620b25c8c0c715091bde37b81dc96a303e483649e38316155452981b3035e1694040816713c52d2e400800c9693194c10f473f8a121cfa596cb2d0a412d0e07990ae8e7f1c4c39f42158c1a085259ec4af02592cde0ac86a0965b236c26189108f9320243bf87c89643070c31a48858c4a2212409c8110c951ed640987b496270dac2704b03811606c2573c48712860fb44e54ae383160a7c479830c8ddb1bb42ab4ae188d2135a3f5c4870e261ef43f54acd8af61c7a55ac18b016908b634e822c9537082c10383f294cf046c79f4a638ffa1ddc3f44a578eb623c2529c0972109293e3bb8bfd16d24224652863902b229342308c9a949b1d6c20e88f086bf1b041af4a4b8b260e2a057c0af01a527f62fd85c893e7062c0ee453b81c227f21aac91d00060d541ad8adc88f302e4084446f88de11e4665846d195511e62358473195911be23784788a370b047d840618a76018428d46eb8d12454a1a1c20704120d0a240cdb3195e12046d445778dd615dc2ab45178eee0c22271c1d921c506062718b91043235640c08ae703f207b400185171931138e27182191ab1138e0c08ae7066a138a383c0dd0065138e38380028937126c225432f805a19f429485b709c60cbc36349bd8d0a0b2477d48cf831642523f1c71301c2233c3f1497789860a6c2ecc8970bb21f8a2eac78307ed0ff61fe85d508b22cda4bac5ff0cb922ee20883188d9b142468943fd8baa2cdc230821916920ff456689bd0d9a2a6a1fec3fd0baa2cdc4bb8975032e127c45d80b5156a2c4c2ea8b37153605e420e815710223e6245dc5d5166e0ba43fd8b4a87fb26f454d88bb16422a6c5898b2d156a175459b83fd05d22d2a4d6c37d135a183a4e5c1bb21b926f62ea8335166d20d641a89bd09b2402a4ded02d106b136c26f90028bab175441a8acc8e031a54380483583d62ad22eac9f3169626f459084770c7e08645a4880108161de44e58319167a2ad452581b703862cb484d87bd129242d45a1863b0aa61c142ea8834949726f4590847704322d24400840b0ef2272c18c8b3d156a07d454d90b503162d0c0ee80dd0f5d272e10c8b4910022ad44de8b210ef224ac14d89f316961dd484d8b03165a12bc09689ca93e72ad4402855f139526f60cb8219169225dc4ba89f30c1a0874596828f0c922d2c3fc86470eee426c238858b128a252c432838d137a108405a8ae1096a05fc5818b3d13f3)) (q (ReplayFast.packedGroup 6 0xc08983ff0816141c6b28a0314021b64306818b016a06cc0d78555097e0c2e0408167004e03e41854711866a3564202841108c22e4a28fc2ef04321c441748811066a0cb40ff8ecf0be6356428f81f300d22e5c5d184830e7d147e0348aed15ee2a2c1fe84830c7e1ef430781850b4e18e432e894312922064841851f166d1c46177821900d2000c26785fb0e2207dc36c8aed15ee428439fc7bd0e6f1afc32e44cf9996000a181c0ed03520c0c10c8805099e2a9461982ef1022000c03484771862102c2fd86bf0e6e197446787bd184d1cde17785fb00d20d8435f82f1149619740c087bd167a04146bb44cf902232ac001430381da06a410c84cf00063b3c17782e903fe157c618806906062d4a267c4cf1549141e204840b1741133e2af878083ff1dec3bc8d96835303b407381a9000607fc57581f7184907fe3ac8d6b1a1608646b782ef00d21b64306850f1ae106a607680e710220cd410c82e91ae235bc3bb8ecf1ada0bbc5ca80690c3d03b60d4821901ce01a40768c9d1ade003419a8ee9172903b60d4821905de039c03481ff099e141c5d083350db218340018d970c8e03b42d085c39de2363a283c2191a41133e1778069001a204419a8d671d9e192c2c587790bf61afc2678b9d117a2e7a267c77903ce01a4181c61f185d07fe10c82ef00d2329c3bc81ff0006204419a8ecf06062da20ffc219194e1de4177806908160c6449584cf16d207fc65488051d9e0c0e30f8ca483ff0614034877908160c64495829b098617ec23b830313421dd485387031946326428381fe899f0a6c2618219194e0bbc36c860d1952191c4d085a1194506a60d4833500061cdc0f881f717f906a60d48bfd16d207cc55e41a99a9e07a43be40ed88ea11f46b840e781ce06a4267873f08ae20143e085c70b86000c3c7818100d20d44177851d0d7e074c80c80ed06e9074e3e081d28b87000c5fe86d90b85268e35f88ae8ebb36441a886bf0e1e270239fcc330e7e000c089875d0ea238423aecc330e7e1d1c001473f9866204419a8ba30e7e359c1778ecf1b2213946ca473f866a3a92267c73f099e115c001821919351cfe36d84cf8432365a0d4c4b71866281450381a9099e12d45a18ab50e21133e25b8c331d4e06a625b8003066a2e8c0f381f319522d0c57b40e781ce06a4267875d043230c40fa81e703e6000c39f8b4315e925760bc8f988ebb25743ae84cf035201a44d1800303ce293a4d1c75d03ea133a4d0c5090b221c2c7628ecc92bb1d7426781a916862574248877700d20cb4230860115d213dc1fe495d899e07cc3aec4cf035225745a18aa500d207e4001881108c23b3c611875d02f210747cc495d899e2ff40f681ef154a000c1b58811043d13de0ab86391499133e0d48b5309ee000c2678a8b168607ac5b444cf83522d4c27b84ce92b7144c46a44f783522d4c0348811093a256c54584f716d2065c10e8461065a064410c8ecf172605e42f28ba1173e05743ad8fa5102a0fda4adc49d162513de0d484f68f2f095c80241a9866a000c0d481f10f2e268c4d08c2b17f91e5e0d48335099d06a60d4879712ba256c55e8c2b896a2ad23cbc33516861d440898bfc83530cd403481a9001a32820d4c335000607ac55240e78352039c64a44918e22000a073c78f03021e5c07383350c1a1d4484680030c8e0284769847b0b160d3a073c79703022d4c073800303d60f6e61582ee81cf1e5c0c080691022359c1ed8b9d16d2039c2484797995a2d4c545879700060f6c0f48b6887b720440c0870d0fbe01a424f821d07b6192c5cb8acd090e40fa656c181066a000c30682ef0c8e162c4fc4c95835232b464a8335000608646a14cad83523254650c3350ea208646a64c9584322e82615cb6913f21d642c88b9c85e3166c4fc41a9835208641788c9505de060423d80690e1a0c0a0d4c2f100061184001881105de086476781990c7e1d7439f818303ce30c46118c2f0eee1d6c20e81a88e7f01a45278ca685e30604034870d05e20f6c001847b05de07d410c830318610f6e408849f13ed0bc60c082f10b160674386806905de192c2cd85911022000c23d830315ea1d646c743038eee108c1ed8a6285e303740c0870d0fbe01a4177821d043202dc39f80031022127c3258acd207e3ff424382f1060635e480e8fe30d7e194c829473f85de01a40fc847b13f235e457a87bd0eb21cfc6c749f988f627e25cdc011045d0a7614e82cf830a0df41674af38eb606a2578c4bb105b03cc17f47918a1216341a8870f22260b5444b448f8536130c3858593091d0bbe3c882ef105a0cd40018af103ee07c45fe84d3025a233c10e8c3308d20374612877b00d221bc85a8c2c95e30cd40018af103d642345524af195e2134c09688cf043a11a406e837300d22bdc575877b10de42d45794af1a11a2af2416c2ef066a20b247ac0c5039d20b63c882ef0db220b48468003154a07c46138003043242d4552860d0c8e162c03489a3134230cc6188c2d17fa1ddc84d84710f7a154c385870510de1f8c4a289470bb603740c0830109f242bc1af8c25014230a44f18c22905b423400181eb03ee2af40c58a5302251e4617780690432362c6158791000620b46c6863f0c7607ac0fb8ca115e21d6447a8d871aea163c2a9909b0f7a06ec85e8b99a236250a47ac77700d2) (q (ReplayFast.packedGroup 6 0x2984534829713d2005c339866d0cce00744c7854f0d9e1c64360870b14a202740388f008553274400689d1136a1fe42af82a8852f08642ac896d052e263c530860d0ea2157c3fc800d13a2062c36c9104852f15644b6821914c210bc14b89d1001a1fec53482998f82072214bc21914c20a5c5168411030a1de421785d30bfe15644b681470c7a19cc010836d220229442848299056603cc2a584311d5224c214cc1470ab225b410c8a610bfe174c14b8a2d08220db452885092202061431e8299141e03cc1b4854b067e08c41f184318ff227da1f1c411030a1de42ff893107c63a642188eae8a9711a425d8a690f7a1fec32e429994c228b43bc81470ce619b400e82ed04a21c7414c436d8432153a14cc70f0c7a44045288ffb1fc23ac42848591060a20748a442978ba615644b682530432298421781470ce6008433686a10a3a164488087271686283c159871d0e1e3fec824829505320a5c001836d202e152c7b881331e02069c819472793a2060c27a8a0f096e29a4388c7fb00191b7e84e88411f9113d60de84f48d43294410c85590a9e25b22e9c55912da086453086bf0a9e29422acc52f0db215564c781f3136914be0a3821914c229a438587bd1d9a250c339866d0e32043c31e8017004226d40dd80d30aa6031431d8e7f103d0cee19d81088a57273453f84e514e5147e0f8894e8a0f101c3b144a788e20c420d0c4f10bf22cb448881a10a5d12662a989ab14d90c463de870b0fcd090e0fa899c828f090c52c81470622264a1c8c7c706050c460fa89be828f26fc18889bf0c1a062c8648391145e1e0c53b814714ea17dc2d386d914f6090c52c821d1482426c4a1908302a21ef431f86390376207c0ed848d82aa10fe3508559039d051e36c8a7b0c1a062c8648391145e1e0c53b824314b20874520909b128a1ff40a39059137e287c2c584170a2607dc535854f12e50e4636c860d03160f4c10c91048623090c52c81eb13ad0c0e0e183908487090c3e3833513260e444df81c303ce275a121c24308c2287a121c243211229d2121c0250cee0e8c1cf8219074616d41218a770eb6005c0128667137e05f40ae8f8b1f2e0e94231822f1ef10bbe7908f31057e3d3214ece550e1e37120cac04b0792089a091c1230a5601e2073c6a908d20a740ca84a70946373417787fb093e36ac19a8bad01ce11846ce42ef894606543da86a91b95065625184a705de0654583833506050bbe1888219066a0bba1edc509125d0bbe25187fb032a2c141778bb286230c4414e8195093e128c23483db15f6166c2fa8219066a36c45d388b500de251439683c687b70a74307894510ca1dec1ed88bb1286420c18885f5094608642788637166e31021edc29d0c1e2514432894321061dec188849f094610fc18c83db08c2366221fc33504322eca1edc18b0a4205544f04311a112065425183fd06220cd45d8431183e630fa181cbb503e6310a177c1f318810a7624c84a3032a2bf4196860d175207cc61b423382fa003c2e941ff9e763c8415b8f3083f703240638aa6832b07ec25184a7032a1d641968dd30c1218046e68dd709ca310a0cac1ff0ff2345c767875903f6127c2518219065a17cc31f87fb1b62372c6e88dd5030a1dec28488870b4e06520ffc1fb0932127c25181ff1b4e1dec10c832d1b7618243008db50c3e36e20ffc2190eb21ef40fd849f0946129c38f81ff094e128c38f849f1b62374421f832d10223adc2f9860911de14246e541ff88d2425c4a2894710ca0e044088d1703fe36b435a8dc683ff1c2c4438dab082240e20fdc3350932128c2538ba9176a1d645d78219065a20445d986090c962eb43fd858b219d06a610c8dd883030a1c5c0829081db120c073c77b053a183a05ac0e701da06a405a821904660c0c0ff82ef0eb207ec408800303020f6c23b8d96830301a4205831912560a6c18881810a0e1dd42c88d9086231e9c616859100d20c420fdc23306060864177875900d2157c324864b0bce17cc2c58c3103f606043d38311985a309c8678c3283f7162c2838003062212340fd8c328a0f01a428f430384320bbc3ac80690c420ba40c0800318621e44616423384320bbc3ac908d00d20c0c119860d0dbe155440282e903a6000c28385c38d7e40d22aac75906061b7c119860d0c0217cc2f3821905de155400188111aa2192c0c0858b091a07ec6c88d9509ca2e8a0fdc6bf00d2137486781fa891b01a46bb848d1af515563bc85070aaa170c6bd45558ef211ac2aa87468dbf08cc306860104320bbc6c78d9309ca2e82119c21905de0a3c1968003046635e423583da8467191c2c5832d0226000c10c828f03fe0bbc20582330b8711dc2aac5fb00d20c6435f892b0cba130c14d87bd134235da119c2ef0bf6000c20580691af6364423583190d7e142431d87910aa624ac4968933126e0604261885d21220e341b489110cb6135c393806d04650c0e10c82ef0eb201a43d384b30302133c00184730606191c2c583db0a3f27e43c88d908923251c1c0891087b701a42e18d968607133c00187a7030212cc10c82ef0eb207442f3860d212a037436f80690eba07d41ed40b5835203b40738303016a1244267c32d0bce0c42248c0b509660bbc10c8003099e12443068b3d0c8e06042c581f713f22bda259c4b30ec902d610c851f0e22) (ReplayFast.packedGroup 6 0xb8616182bd1fc900761708374802f180c01084e9002e007410c828f100a1b6450a90b50c02074c32589851422284c2d086bf09e2257c04d806f1de9185e2788f548c070d0c4af8603130a07cc4d246038c060cd450746038686257c0fb89a48bf317e4507835312d917e61a8836112bd0cee056812f0af6018c19d448188de12021e3c595078d153e400854e8a5f1fec29744f38a1213ca088c02b02210ace3fd82b28bdf1fec46c406b810201aa2e9c4c7169517162fc8b368b571ffc3ba43e18b660f821c9c7cb07250d0e4c38020817b02f489542af817a0aba122c343048916a631f86168ab3116449f438b8ff60e2a2aac7fb0df1143e3fd850e878f17dc1e3407b8bee01ea2a7c4210b51040e2fb81028a971fec85e452f8b1e433a295c58f0cbd13ce2fa84f28a3f17ec43a40cf8b32033a101c5990405039640080e489331fec3d743e18bda3f421cbc63715a50e4e3c285aa848f1e2c123431393720f82133c47d201d021e0c5808701d5097e01e80d484bb1f2c1cb425b834a01da12ac25b04aa097c12e82631f79096e12d826704ca09ac7ec425b9f523e9c1388faa84ab095412d8796856318d42f681de8553198c00882b083932044270417582ea0b141648f2b1e860c4c783417582ea3f6c80d83131ed905d61618f2d05f63d7a0a3c147039205d40348faf05f63f4a0e4cfa71f820c4c7b34175858e3c6c17d8f26828f3efc7d682f91ed1034e0cb90f6804b327c00640218042009406981470cae26d20a3c0210392195c0f48a690e2225b2069c021039207ac2638b4b0a3d009601286730cda434c14788050e3a01c62f2889a804b01c40128a390a560082012c657004307243c78071028e005c33980250cda00841548393136214bc5248175148605dc24c87c301a5126615480710726262c4d88811093114be4d8898b05d212660fa8a3887270e4401042a9804207243c7818b0726126430682a8893300842698393804218341478071149219b40e4878f0316183486486770f1a0cd451c86470b1626c41c98a3d13f2282c0fb8b4312d10f3e46a894513410e4e4d8908d03ee25a218ec779030a0e4a17ac2d3079e1712154c21d2209090e47185ef0639008601089d10392200412189dd133a00844e881c9028e07d40fb898312ae1834846850f13a5090e01089d104861b644c14021804212644ec40d38e321fec1544021933a07243c7814700e2273c297854b13a6153c4ab80c5002e008406985b50ce6009433683350936260c0bb871905e9152e5968159066a260a297c7030a5e1c2c4ee452f901641ca0e5c91111a6217431d85530c7a13c459689ab03961592295c1eb136112c625887c888731c2c3ff87e887c7031c7ac42f582b23c520e4c21903910a663bf8438839307240388a470c1a0a644ed818b043a134c8824299938e07ac32b8a608393051c0e489c7132e153c53784e502ea29f20e4c97b03920bd44cb41c992f6072484389da839301c45238021003a233c59e810880e3051c10c829900e207244ed82e915061c2c19a8811065a3b3c4cb860914fa068453742f583e6271a159c7bd11b10a66038814705660cd43fc8ecf0ff61fe4217829913321f0c29542b380e2005c0128021003a0acc19a82f502ea224a17ac14700e20acc19a82f5002e19cc012866d07c61c64297817714fe20443858fa302ae1184510452f80e2126619a817487c701c4217829885eb05d44ca42b380e2086417a80170b6a0094159817700e2086421781470ce619b440882990e321aa4154d10107c605644cc908f05510f8e7cf8fa30d7e1c2c53942f590221aa4274910113763bac33d42b3866a01c214cc2e90531072632b8071843207242a782b3039201c40a382f507c606ec297854b0db212622a5c63d222225fa297c1f707c7253c1f181f913010f8e2c9836110021b644e68471091e1c2c48a835f0e86267c35c904685eb0acc038814707c6270c4a78361100213a47e481750ee21b644d489cd082e11c424782f487c701c41f184a783ee0ff224cc1f512990f8e0e4860309d20b4c3eb8ece8567086403881c9138e153c159433f8ffe129a154c70b20a5072610c8071028e0aa436c833f10024404217863d002e0094010801d0f8220140e485c707c626ec7758981104214247598431830a45621f1c805100207d48478989081640d20bac4e9002e009484e8fc90ee205d219fc33f138d0aa60388219028e0aa45378a83066f1ffc73b84a6855301c410c9101028e13b42d783e30c6a06dc21887bd21361ddc3858943128a251c43284f9066e26ec154863d09d21f5c7e4849888632734218855f03ea2662218ca730d7e17ec0a38591139a13a43eb8fc914fe18e453985090d9636021f1c80107c629cc35f87cf139a13a400b80250abe26643e88fc914fe05dc0ac8f9e87c7426c3bb870b128a251c43284f9066e26ec3e782a98abe0aa219bc801063213442c8833686db03cc4f9433f83ea265a159c1f712f50aa60fa8990852f11b486e4071852e1b64038855512d90a5e038852f12d901c614b8219055220144f48a6109d2005c3368667003a157c68b8ecf131e2944369809d0e461b140388ef4855308645308a690ff6051c10c8a6114d20aa43bb87bd052e0acc772818b0c1a294488285090b1a154c5a188ed0e26283a159c1470432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a5474d854d0a522e22017ce71005e3a34132805b041a0a4403c8e9d06fe0b1443080951066014c039407980023a2c358802f00b616b4835868d1d2a1a2c10b885f10c2210c419842d00f21e3c773409584ca0834108885f10b6210c43f842706c60f4c176818080773a34268826500120004745820700be19b474081190076025413e8e9b0e6a1cec74e87d91d4502562d785b30142117c0668adc80773a340008e8b040e16bc02f803d04ca002402d820d0b6216b415a82c51d3a41ac74a803b0d16085c42f8843012a1ac434680e90cf215143718e970e5e3a7a04ace8d09a23a6c04a809d03323b5c21683cd0f2a3a8204ec03d0bd2178404e80990272151a04ac10b024a02540334125807a178447b81390c8d042e048806681d3017c358827d049e1a3404e86d307a60bda056c51d0a52244c74a40758d623a3473c82c3041a16b413e854301423a54175868d0da215142ae8e9680c73a6c7468e79041a16b47388291023a416c03c82eb0a3a14a434b8e94806f14a469e400982163a140d1810b1dae000474580371ce2017c0858e8500b616c42d685b30bd617b45e0806304f21d845c18e7904d63a6c3588543049e093474a831f0b6e0fdc7508009073d018e02d80011d1600dc7388e8d04ca2e0c13e8e9b00c61f6c024c7351d3900de0858e8500b6000474585ad0bda17840368269034a06c45c18bc1006e3a841da85b710c23a54419806304f63a340248e79023a01e428e90f0809316b40248503114a147474b812500f1018e75085eb0bc23a6c3d88795178500de02d85e1021617b403681b11d0a06941348b83006e0004745820d0fb63a741bf8861106601d473c80631d02015408b807280c73a7403682070c5a18ac2d785b30bd2178403180ad004e012474a855b1d2e0cec37980e90ca63a6c2a68529177903a62d885af0b5a0a4426284e880eb016c13487db1d3a0dfc430883302163a140d280011d16083406082c9022203a474082eb0ca63a6c3988074824f3a5402c8e78821716b40bc85ed0bc216cc0be803f036503a603480758fae3a8a02dc3a3075e0ec47428ea100ea39e42d9838500b63a5203ac0450c25016e3ed80598ac23a72004c7d71d4611743ed806905923a72000c231000200241d183a505620f842208e8e8013095c2d6821310c220cc004868b0d0a1a243408e951d3a3a8474d906b0a8639e4738803500ae046c03a80730a3a06942e08e84801300042d885b300120f4c1eb8e8f08820e82004c15f1cf2084c0748e95007621844198859108a427c00082570462083412c8289001239c402b8f53046e1a9c74f805b1d020be474684d905be0dd4087813b00b1016e7388e9500b6042c1118e8c821739c43178349050e049c085857b0e3e12e40908ad8824f39c474a85e90bc23a5c2a48527024a2b7a02dc10f025e016603a85271d2d002614482851d1a002417c805b02563a02004c239046e1964004805907123a04747820b0cd9016e2f585ed05f20bec7408e9f00b619b46c1857b20f63a5c093896485130bb411c82370d4e016474f833d1d010a1626c82df026e0a141b882ed064e08e43538e9e84b308c42f585ed1d361a9440b8f530472016473882ed1d0219b4095907b13ca0a24111c4d902cb0b7c1ba415f842603a474a803b10be1a0c41e8859108a427c00082570446059475082591d1e0c3c74281a3039a057a187c03f079a184a17bc1990f1e10aa0b2c2310bd617b40b28e8505ee0fe474783d7124e1d247778009085e08f411b86a705da3a7c2008ea309b6209217bc5b10b6611041df839e82cb068c0e685b702c909662d885b308820f041cf4223842603a474a803b10c220cc12b830f1ce103a6431884910c220cc12b85ad0b66088c73c803505ee121473880570236096403980e91d0912162d685431d361a942428e970c9e147436387390e661e547518e9d0faa3a82327c5ad09fd12162d6853f09fd0f6629f88c2861f015c53342f7808601347388e8500ae046c12c422390c62124430883304ae16b402482231d2e0bdc74d85430a0639c428e802f00ae069c03b4223809216b44528e9b044613fc3528ea10a3a1e5436342f78b5a41ac3998e9c8427095c2d685e105ee22cc109803b006a0ad474a8e7920d63a741628e8d18ea191a000c00105ef1a143448e9d00531f6c7504001800221ac421886710b617ac2f6823107f60ac474983d904ae16b42d988b3005200dc74284cb084e03a60cc8176800317ac2f6823107f60ac474983d904ae16b4074884510b2000440b823d1d36193c459803b005e3a542a18e708003095c2d6800100ae22cc4858e710d163a6c2a18e9485630e8c1d284ab1d1d03a674980e91d3e0f6412b862f0c5a18ac2f0848504723d4c17682f7061e39c47468e8102620ac40858646890b3a4c1ec85eb0bda08c41fd82570c5e18b431586590ce63a3c1c490f9001208dc17b848708da1214746867709be1fcc1588cd68cef18bc2f681df199919ce2f585ed04620fec2d885b30742116c1ce466d807a16bc2d980ad22ad199e2f0863484b3096401783af034a415c459465f8c4e20ba15cc65f05860b1c15c8fb68cbf195c79282b71e69195e15d82c51e3908b6868822d05a5180e210840b191515f62f4857d0c6913a6347877285c3418c79e41ff83fe0b847dc82b91f65) (ReplayFast.packedGroup 6 0xb247d940bf8166036a056c413069a135a052cfc9111e448a050c0a1170e2e145c740a18142349c2088d36814310245c28d28813b16842c2407980f22db204cc7b5178502563008e28801f03540078d8280f3079c0f48a8e80ef3f2c1d38fc280eb3b3c0bc407382ba055c5f1401180222332031c1f31635016e77e81f300b307a45b9405799d601560f48b3880a7181401c876d0f5501260228c0c808f056c6374045883a056c3ad8f9680771c3c81240398d221a3c169403783e22aa201ac1f516d900c60f78b64805f13c40cd402d89fe0aa427e402b866202da014c7a90db900062d680011d1200a401582830a860b8c1728126805700047448029005a3a8401880551d2a3a6c0178e8d0b5a17ac2f08e910f6209c43ca802b006a0f2474285b707fa351404881a317ed00ae0008e89005639e402a8044806b00047448029005639e402a8e95008208bc1728058805b16c42d685eb0bc21a741e5802c806300ac73c802f023e3a32016c7730fae1eca015c0011d1200a40178e8d040a19b4740803702320004744802900820b8c60d8ea11d36015474a867f0b5a0e8c1e483bd1d223a1474787950b6e00e43a483fd0d0e04e42928e9680533a4473880011d1217b42f080311d0a06c40d2802b1d3600b40148e79008e0b8c029803518362ef41d98ea0805300b40158e9b00023a240178e8d00521a7c1728048805339c4016802b1d36000474480311d0a06942f085ed036217a474a854d0a5215845de8e9d076600a2016c02b1d3639c40008e8900623a140d285e10bda06c42d685eb07963a843d8879500ae2fda015ce7100023a240188e85034a17842f681b1005e3a3413785ad005a39e40158277171a00ec1e58ea100af16dc8638e94807739e40008e89062a440c172803a806316b42d985ed0bc2012c1e4803080573a2c02b802b005e3a3408e826f034a01cc417805b00c63a3c1d3862680c716c42d985eb0bda0e7c25e839c80b700bc746826f00023a241d183bd0c4e3a3a016c0011d121a4c738802f1d1a09bc2f585ed0bc2011c171886d045e20ec13b83a3077a3a140d88e8b07f23a3c01681a50c4e015c1eb882f11322e540398357084d01560008e890b5a431a01bc02f1d1a000474482e7006e3a72029c5ad0bd21784863854c806f1cd474d4031836605ea017c0011d120b640008e890062437c0178e7100023a2401888411d0a00b4129827505023a2c7488e9b00ae1a9401b8e950a52096c417909f047a0f4c1eb88071d1d00de02b80011d122104742802d0b5a432c34f851d07460f1412d865f1d1d00c601780011d1216b42f585e11d42014c01b825304ea0a047458e911d361ec433e8795218e3a6c3528e7100ae000474485e90bc23a542a680310a521b1c484890f213e20cc11e807708060f5c6fe83c31d1d00de0008e8900963a8473885e90bd61784855822b1d2a3a443498e9b0f6215343ca8273006d014e748802f1ce23a1401680011d1216b42f685e1034a06c4029825304ea0a047458e9b00ae1a9433e8795065e3a54865851d0435014e0178e71034a0004744862d0c5616b42f485eb21563a542db8b8d04c209cc7458e9b20ca194c19187f71d3e16245fc870b17e1011634c803b80b23a52017c0011d1209fc017819500023a242d682db05ba431c093402f80023a2416c8e851d220004744804104fe16b42f585e10e520a0c855869d1d363a5475087b10b6e1e546a282631d163b5c017400180023a4201ac5ad015900be2d785b3040e017c013862f0c561d8404c8131017d00263878e5480030004745862f0c5a16b42d985eb0bda0024017803505be00ec1df80451d1e032c0bb80530fee0c7c74983f708a607941ea81c52076137c2af4053807616b42d98035008a05dc01782df019600241e68ea1077e18bc31685eb0bda014c22a84df09b2077475185971d261fcc1fb87930a45014e01a803b008a00bc16f85ad0b6605dc1ba85ed0bc204dc0d9403b806a00bc2f0803b0276191a01dc0011d1600bc01a8ed71d0a068c3b08e71007605942f084df0c9100ee31785ed06420c7c74081dd1d26045c26581d5150e0dac5b94035805e002402d85ed0bc239e401a803b1ce209a40298e9b1216218441980631d0a06c40d28e7902223a0474281cd0236048c02a8a8480c73a6c73885eb0bda17841e68ea10f621e540318e810366046c0d38123153a015609a8e9680a700ec73882691cf200d4017800900b6000474586531d020154052805300c7069c088405383fa20bc418885b042e1bac32a8ea1044a0f041e68e8f02923a1201dc02f0012000474585ad0bd617b42f0805f04f200ec1358e9b0d62150c127824d063e0fdc1e0812710361a8a01dc02f00023a2c004827900be081c317862b0b5e16cc01d83cd007e009c0298653017d014e75085eb0bc23a6c3d8879510f900ee73c8e851dae07342ee402f80b600047458e8d04ca13440178e790586047c1ef885b10fe0d8c176803b00ea3a6c39a873b0e561cf474e8ea31d3e3a5c35982350dc63a0438d82fd0fda3a4a01dce8d1cf20b0c08f826509a2016c1ef885b10fe0d8c17688611066217c421803500023a2c73881a700c6109c03986b107a6014c128402f9d1a134413280090b5a17a42f685e1007639c40d981a7024200bc5c3845f01420b1474e906b00f2)) (q (ReplayFast.packedGroup 6 0x14bc5f8875907fa09f411b8bb084fb128c08289f684f706ec31d8d63065a179c40887c304320ba43ac8d510e3e09ec72e8e6b1cd2373c35f84870f3e304c24f8e2284f7204c2c588110c7a154c13d87bd0e163adc40f88d31286176213dc5531026162c40887c30432375c7328e6f0e1e142435f838f0df609d623180b484df099411188110c7609bc5bc827504ef2fc46b3824c84eb19042a9858f01ee2fe43de870b039209ce4a18947103e0e0488440f788ae112c2528bcd08d203dc5d8426f9ac620443da8d171ace09bc134827183ce33f42978cf084df20446b382691022345c3da81df00e2115c22584a50e0611a4135891111aa21940f382610d6a33f2135ccf11b92060c429426983ce33da132c1b90376337a131c6fb1e9909860f38cd281cf039c4fb425784ae2fda12dc7fb1c8509663fd8e6a84af1fec5fc423d9fae0f3a115c23d0455093612683fc84a72b9c46e425186a614ea0bdcc85187e0d4c6418c77187e166c0bd424f8b364392126c1ed03d22d8a11ecddf1bf638046d0818709e908e66b48cd2846f121c87241e3832203e40f14235880a0df41958341086e0f7431187bf0bb6125c2b842338cea009a115c7c1045508be23f89ca845734946624229843a33a2113c47708f636ba112c1050041088e66f81e717b1087e0f38ce88437065c24f878307f6175415281bf03c6203c23084e1102a2d2210bcebf079d084e2c889a2842300341fe420b8f4a22d20fec09111f5078620984d683bf079c67f400b87de0fc400541d7a1a20bd20eac03901490736476861d11dd07262448310836302f431a41a58df61a6a0cdc63f0f7a18ec0bec2b30aa62e642a5411b8c1a046a0bac0650bd218d42be847880e70e741cc84ab0e9e2c82023c073008e2d72065c0cb1fe60bbc15e8fc682c316b40f087ac828f13ac2768581004102c623080b11845049e8778bd482170f9c16740d18eb6321205bc63d20ed029e0538f74804716b431a4015802a008c0be407982ba14dc017d0811da100ae0588127016e118403c846108b220440d2802b0162049c19a80d105da359c01740d18fbe086406840b1834a00ac3de80b71022118460081bd0912051c149843d07da250c08588dd0c1e30d4622821f06d602c20a3c1610692051c01581a5016e118460084890f7a20440858ee3093a31143bd828d128a219419a82190f862d5c62788bb189505860a3802b034a02dc2308c01091206f43de8811021620d4058836b09c21274622828d128625241f681610876075c1eb80dd1fba0ce480e870b189a167c62585950b42404a0a3c02b034a02dc2308c010912204461a8295028e0d2c0858fec828f118426c8ff902171fec10c8c4e8163300455481ed066a2d5a015c81108b2118c23081b1094a04440ba8c350392129422584570056042c3748edf01620aac0cd8669003209440a341c9834a11840d884a502ea30d414a8457188a044410c8c4f066a2d5c208834b1fc905d60d8817508c202dc093833516d905d60d281bb024e112c23484a508ae02dc4088461066a1f0c3258071174a2edc5de858b0e06061c3668bbf1ace01e20a3c175028d06c62308c51024e0cd45e241ad82ba18e43a5853681e303e4078414f8eb601ea069c24101a505260c78889048243dc1fd814f083d01e619a8078813316542788566805f422419a832d0f86192c04c8bbf174a17cc5de858b0df612940174127816e11840f381f3102242243e18ac1198a33046b38148816f069422c846308c20ba419a8219016e039c25184d9052a034419686010bce05e405d834b1efa068c7f240b7816e0722068cb57178a2e945e181bb0eee1fec0a240b784320cd40d2845908c6118426f812706920ba4196860113ee192c0bc80b7026a0344325858b0f862f145d28bbd178605ee24385be81a306b40688c5103e62c5a068c295090e03440bd41ad986a07cc57c412789be0d240c882e908b2118c230836b06ce06b4069832d0f8627dc32585e70be61b5404f81050652162c0ef86330452049c13681b1178a1c2c5df41b1836207cc6228c51189e31343cd840d071506c658a8b1716223f3c212838a835b137c19089f681a3068c7f7403d807a097c0684119857204620d4c1bb028902ee15580b7017607720a2c7bd052a121c0a289fa834b116423081a5197a0ba46f682191bd61ddc40887c31bca0cb43008de9066a2ee4683861e834b118422c8c4703ce0cd45dc404f8d3e013c169419b855a0aac3318b9a823304640cac1950592146a0cacf1f057e3cba053c16505763dda014c0a7005226f20c0c6130c6901de1d580771ef505ee14a84871efd0106020822682ef0afc7c341659f023df41628f72805f154c28486bf02ca18dc01741659bd2152c703415f8aa60e5a0a4c4e5198504ee37d8e74826f00443db8d1480e301c4324413181c21732093c9211705047e3bf836e823b214411940d58ea2183409182190c920cb436c908d0c8e1fe406a85a1023a003408f41258a1e32ca091c0910243183447d411f996232cc2878cb8823b06a46d88dcb1de2374208dc18b0359046615c8fbf1fd60af47a0411189b2112a085c4a509360ab2074c7e10ad50356237848101aa11fc2458cd881ab0e5466640cd819a03547da82c11e45035616482bf1e6503367a88fcd057a3fda065c2ef0582) (ReplayFast.packedGroup 6 0x2cb48468e66857b18340c580f30ded0ae63068a8115061322158c63d12350ab6571864685570c34013816d02350aa623d847d196d0a960dc81bb19c10a8e79c8f29057e3d8a146ca17002e009a144c1f7151d03d607a88ce850b11ec3ff8351111a0ffc2dd428380da23ea140c7bd0e16072a13fc1f51525020e041802684f707dc54f427783ee07d454f41418282141a138cef904df02dc4a1426b896a0a8a134c47b08ee2e9a11fc6d9047d09860fb826084cb0d441ae8d1c81ab0d441ae80d51a3909860f58ace84b705b4581424d86a20d84582423f843207d411f81f5100a086431c81f700e21f0c3258a9d0e062fb42c585a1049a2fcc4698b2d09e235fa126c8050eb242340388bf3229e2fb211fc1eb16f508e60fb8a9c83b307ac56041318d2a1d9c3ee412383ee07ac543410181f60404013407d83b2039c03e8e570246375409886d91cde1ffc23d84a70eb239a41138e43043a233c71380dd0ef621ba113c5530b1e18ec386863f037623743de82728263395c0f58cfc82470764073807d1cae048c67e8b3d1c8604c473787ff08e2129c5a187591c4e39a4778908d1cc504c6073807d1cae07640918cfd15e2129a091c1eb1cad03de1fe8b4319f901f60ec80e7026201f409184a70c1a03dc10fc5a10c8d03de0f586d90c1a200438f80f7043e0d441138033047242343238135026604bc08d8f431db240442b087d9203508e632681352039089e3068cf719fe143c126421f9bae373c65a82270e0e1262091c07d03b204c4253860d10021d4436c908d0c8e34ec36a858b0b421c7c07b812306a21d0c48a829b043e351c21090328247375c6e7850f1b9101f60ec807d167a183409881eb03ee0ff436c8cff211a191c67885a10a1e33da03ec13103b208fc25381eb024601f466f8d2d1c1a2bc43ac840706ba1b047228e3d0aa6163c2aa407d8c7618340dd807d0472062c57880f3105a0d0c64481dd08d206fc846825b081628c4849425b9002135c45488ad0536219484d83191cc908e64008603047101f61a4835d192627c44f78af10eb203cc03e8d471a8209662c5817c824707ac0918cdf03d6048c669840b100208e636c8c89047225144328319049b4234678423f8262076407384a70c1a20040068b430ea2324c210835d0d82063c491833319e21b542ca9005027a40ba10fc7770b5504c60ec80e7049a39643bb87fb043e370411f83fd03d233a412c89ff049e251c7258381216a04c4728425988d2121c0968e30847f183484686471c9616842878e50843f076430680e7049a39643fd8a5d14b6087c6748b3d0c8e38c42c581bb04b2385c3078143128a37cc432823f13c618ec69a817d121a394485a8e4a84b3297452d8c2a843f039c1268e590ff6087a126c6d903b1087e0068d5a83b3076412c821f17ee20042058779049a2ec4239825b17f222344a281f710ca0ff418c908d17d5096e5d883511002201426b88ad10ca0c643e18bea849b2fdc0f58b79081618845fc824d17b21e9c253425983b2087c5e68bf703d62de436d8bf903ee0ff4846875916862fac5f88bb104af16444fc424da1362514432877710020c640fb8beb211a0ff2114c1050bbe41d210fc1f503b3039c5f18e57049a1fe43fd8e5903b2090c10f41d981ce395c12687fb1cb21fe41148e1717c6358c3e08e5708221de40c285ff1a2e392c0e986bf043e1d6414787650c4201c472885e10bce11a46e087030c7a142414f89110e421bb446a8635060220740ec83e51d060c1474c425188ca02d2126c0e704522f8c6b18e571c2e1de40c285ff049a39640f38ce9211a1d6472585a91ca1093672b87790bfe201468b8e4b03a61afc45d85951d6a3acc495904b063a16842848e508453039c72b8be304521fec72c86db043d08a612680e704522f8a126c0e71cae2f8c2ff8e3103e6079c1fe8ce90eb22d0c8468e511b82392c35f85910db639641e7893d09b905f63de863f02f908fe3ac908d1ca214bc72542378b1e22da117c63d0ef2104435f859106321424495843109863b1a114c1e7045108ae284825081cf0cd407342238d820d3a0efc15511e905ee06486fb052a0d2c165887710f6213c11f889f045d039e07381df05d232142678811043231943e18c8318ee14bc63e875904fa05ec1fe41df81ce3034126881101ce2d8c60681831a2e359c3da8c7718fa320c0ef845918c9077e27a852f187e1294642419f8df602d2073c45901cd03de6ae870b0e1a373a073c0f704320ba40cf80e704b63912073c19f01ee0ba410c88110f86088c12b8d6305d208643ac822b0aa618f419685e71aa21c7c0dd88130b16204431d823703be1ef4385891111a60e0440f89470bae39fc3f5812f01cd077e2a98dd70e1e2444469885d0ad21bec0ef42378192077e231806881ef03dc40881df04ee2de20efc0f703be358a115c2591cd1088e73287fb1cc5077e4088d6704d103de1118265033e077c5bc80f70432095a0efcd6304ca20443da8d17045609c40ef422b865a17944088d170f6a15b422b844b094a01c4234826b0e06244446a830103ce098467e8779059e1184115419f902209bc174832d0432204c3e185f30b1608dc5ec8e451c8638dc3bb8d630eb238f435f83cf0b52219439685a3033e0c6211bc8130b1620443e1821905d209ec5f58bf917ee))) (q (q (ReplayFast.packedGroup 6 0x2cac0bac175079d090634f86de82eb18042c88512828309041b4828a81ab163c300895b1221002e06a821900fa099476787f920b207d4300800b043205d414786ab02822f3c5fd91470b4209c4140417583d607d40fb800b043205d413042659d9e1fe40f581f503ee1804005821904da0a3c130817504e209cc1328759162a050c5a6426584323b3c3fc8601051e09b400581f703ea07ac130817504e209948a382b91c0638247788dfc857308640fa8ecf0ff209b4300828f001607dc0f5826102ea0ae4132818b04e209cc882905902862a0448042739d9e1fe45978759228e09ca15ccbdb1786050c5fd41758c020a3c76787f920b216b43e38391038618d415c812d167a062c46786070172138c2ab86690ce21e342f8817500c21f1407a42b985ba2fea130cecf0ff207ac0fb826084db3b3c82c81eb03ea07dc0058219146628d45918bcf19aa1d648a38ae303161f14303829f004e03bc467880504d90ac61df83c122450a0616f8bf284e738fc71c8ef11c8d09c623582db1c8d09b67128e1f1c560cdc70742618c02002c10c8acf19aa44648468cf9051e33cc103827081ef163c2a984391282158a005c21901aa002c13081f703d603da130c00b043209840cb84b5168607dc0a090af0322181c4bc897b01f1099610c8b2f168a348c5a6863b03761ef42c785530e1609cc19f426184320994130415382d2054a132c00b043207d40f590591d9e451c5bd8cf30b1616843fc875119f221f436b835d049a12dc680424d8e161414443400b8432035403e82190c02002c0fa81eb028219241478bb316f61d6410e87f917f62fcc1138bda845b1dc47e4843502e620143dc87c30ca1002e0058450815b1804846893480171aac3008219049a002c0fb81eb0c8e192436c8acf196e331c2c587f91a024464846847b0e1a099467c828109ae22c444b400b8d56157c36d87f903ee180432385ad043202b45a68a811bb22a0c3ac91470ea2021c571871f1cda002c6a4822d0daa1c3c13640ad83ee1804323821d02d205bc2d68219015a291c5978a451b761d648a38751010e2b8c386871f001634bc11686d504d902b610c821d05b207dc126860103761ef405682cb04ca135c454829b0fca175c15c863b05610ae646e8dd084cb063c20981b310fa025c3a885a4815b087416c818f0b4203ec4bd8979162a2c1401388dd0a32252c2a0838d0e8a02b4040887c849b09343a882648557063c154c4b503c506762a9819c850333e42848cf284e308640f58d0084bb3b3c1fe4255846642ba124cadb02862b5a123c753077108fe1b08351160d08e612e84a9048e1f340da8678833b1634464413f861a04fa029cef70ed220340ce8783032e15040298535014908ce0b4816f01f1081e23b8ef083971c4c2488ef881eb062c14f81c30f8e03d445086350466155a06ac0d5047e08640fa87ff0ff2157c5fd414183ea08e2091c1f50245035610c82b90396092416c8207028205740f581f70c7203545678b05165e09340c588dd03761ef44a1894b07da420c1c6843b015a135c43e83a914a616f42fa8b3e81ab0924103860d039607ac15c821901aa32dc6708227043e33e206ac20702820ae410c81cb0492057411f908d0eb20b6430680d504aa240c43e841309ae22a4455829b2106148471c88dd1b950956263803301ba0a02124c207039605041d181f70572086411f85b5049209544bc897b165e050c6158b2284ab0d0c00a4207839605040f581f703ea0ae410c8a9d16f62f6c3ac81bb0f7a11c40a18bf3179e2d0c1388bb2839705040f581f70572086412a81cb159e2c1410e82851645072e0a082b90432072c12a860d02ba0e8c0f58207119e037410e875905524234140c2811c4a0a146e842818e162cb4437877b1c3d09560e58b3d049308640f581f7159e18340a083a30572081e84686470b420b220e5c1eb03ee07d415c821905b905060f581f703ea0ae410c8141162a28945118cc717860af43ac860d1c06368c389818b035e055459683731bf905060f581f70572086431c84c708b60b9430686470b16050416c81cb12f225ec5678b05049a2cbc0c5870d11ba06ec3de8943128e05441f684f9087a272c3a0829315ea1bd40d7815513c6073c1bb80c113e9072e10c82b902820b64172860d0c8e07ac11f85a1211a072c65b8ce1044e33e20e5c3430c1a131c0fe887d04ca1b540e58923099204f4103820504a9072e30681fd097e00cc0c880ef026604d412482ab040a13320a0c2e50c1a191c0f581f7057208640e5897912f62b3c5978c2b08e22c8c0a089e310f9072e172860d0c8e162c0f582b90432168484681cb19c233e41408cf283974234172860d0c8e16842c5821903fa20b45a1887d08d20ae410c81cb1c7e050471241cb8572086438582c11c1e387c3de81ca8583050416042e583d607dc0fa82b904322a745bd8bdb0eb242343de8bf317da1c2c171c59103950b7654e8b7b05ba1d6410e908d17e62f3c13482df9de22fb2154c469025a0aa216eca9d0f4e2dea16dc47708e2383a16cc47b08e236ea165cdeb1b46089c70140158316183415e8015035d0b266638cf319f20574162c70b16590aae0c5829f0eb2008415542c19de238e215cc219047e07d40fb81eb17f62d3468082b915022a0c704815d057a37643ac8e6d0e1e) (ReplayFast.packedGroup 6 0x25a4594896704c201ac28980fb020211a44a2802703ba298c28c86311de5021e2878cdc81072824043406b92d2259c0f18afc807707ac01281410c02002c0fb806b211a0224400908d00a2105c355855f0316201482c90b5166225f44bf858b168e00ec0bf8ae50d8222bc1548b06807725fc4be8b310316131c2198b2502d20b441be846b007608cc0ee81c1010500ee5a38b07097e1c7c01d406b83ee00940a0800b00d61b6440084170c0227745688cf5223216542898cfb115a228c46a8919057a03540ce8cb90e06037405c818f0ea202b43038c9702d20d7418b84d7016a11a41b282448173338c26381c50982335c26b837d06920d1421b406b8016200420b81410c02157c0c5880520b2181c2c590e902d202e43ac80fb12fa2d044bf80270a26040428c88ad05fe11a426b835d047e01ac57240b9828241642c5800b0abe20140c586071002105c01286010b4a02e45a1875101d638ec7308dcd1a7e1b0445740eb8042200428988ad01d60d4415e84d708da3902075ca171a3e03ac1ae8ae0817305040c590590b4a0a7c010860721d205a40aa800b0abe201431d858b1002105c012860101720db4079882d036e11a4060851314e2424a060c0210016200420b88ad1096135c0e78349018219bc09f40b983160a7c0108607098e00cc25f80ef010e0a3453882bd14f102261478ad080cb169482c402582821aac03281f7011242340ec81eb001620040128777082e09340a080b9031e18042d680890a2a1354846805103ee054c1c9806512a6255c55f80fd1596154c2c782d901ef1b04138408983ee00940a0800b00ca1aac04481eb01cb180407b8ac0811307ac0058801004a1ddc20b824d03ee050405c8153031e01943e386010b5a086409290590c0e162c044911912a6255c56485131232039455d81b30102071a072c801045902262c581530b4a1d4436b808919de323c2a982708113008440086010a2624641e789d51922022407283170e0614e405a427186ba1552126c3510b5611ec2dd41258c022afc6589119024908c63858743122a130c14d89a0804b02e4453806502821aac00584c703ee08c458b8025199108c60fb81410172002c032841703d6229c400860115a242343a88cf5192e16542898919045b0c5c11a40fd8b3a19e438a80fc817307ac05c40f7a232075a05cc00b0282019440086ab04e207dc11687770c0202e484690b515862b2c31d84770e0a10e42e78945129621941c6879d0f42135c3a9873505a613bc07b40b98016050403286ab04e208b4300821904f6446405c91190eee200423b824d19de1c1421c85db0b9e25144a5886506020e343ce87a10f76135c3a986d704620d24048828a849b11dc30090590b162004126427b8016050403288010d5609c40fb822d20b2162c3008ac3159211dc126c513115a135c1ac823588ba02d2116d0590b161804147864903ee002c0a086ab00ca09c44008ad119ae423488c877919ea33ec2fd86bf0632142449990910a5a13bc3eb82d283af33042878cc2817333442878cce80cb1f1c0a086010b5a08641c8818b0386087409688cf09a6181c31a905900c3138c05c85570b5a19a433a86710f1a17c4032806122b505060fa800b045a09ec0f590590b1605040918b710b4206ec31d817d16ed0506005822d03ee41642c5827b0282423485a8a9305ce2a620a0c601046a1dc4169843502e64164005822d03ee22942c5827b100213bc0eb82df0eb20bac2fd86bf05ca27e4210840b09a2093484d89450e5a14b4299850900da2f2c5d78141171509361268bd685d72f541738be885bf162c4008a930b4a2a5c3de84710bf61afc4fc865d151a102c46b8a9085bb21a42b3427b88b608d2116c23504f608b416f427b8016200430082350ee20b4c27784ad03ee416454f858b0b4242345fa8bef0a120af42fd86bf176a14b45a1909111162f444999126846b07d411a908d051208d413d908d024509ee0fa8235211a002c16e84ad04f607dc82c90b515262a642c582e78c760baa16ec00b100208d484684b304f61ddc0fb90b5043a2a645488477050a21bc54680dd0f0d08d60fa823505ba08d4005841702460b9c00587fd0c0207ac82c8b750b16168428983cf16ed0b9e300828f046a0b7e0f58b7c846b18040058235177a165416f8759177e0a3c2848553057a2f142a58ba50f4e2ee216fc289046b1804005841705be1d6482c86490b161fe411a82e517d218ec1738bd505d706ec0be42e78f4e08745d6828517910b9682c858b0eb2180428989f9128a0f3c84d8bd70f4e2eba11ac6010c921fe482c858b051e1d64005841717de2fd428980d5057a22b445188d50e122ed43d38b4317ba222c5e8831908d624ac28390b907d208d216fc601051e002c20b860104f61ff40fb9059152e162c2d2851313f22514546909b020a1e1c54942dd83d62db216dc8010b850a2e30082d3014a4344348828a85b305fc55d41478f7a051a163c62b0aed097e13691348437087410d4029857e00a20cac195058e195a058c463016101c64028070825704ac12f42cb8c721712164c0e718dd0b060fe89e2828f120c4d640fd828e03f215ec8010f210ae60ad8a4c8503102c2118b6e816702cc27d427388f611c45d442718816105c65d426d8816105c584426580721ab2130cb311652)) (q (ReplayFast.packedGroup 6 0x39407582ed0c72002c2fb85a70ffa18fc06081bb0f7a426c238865d128625144a586bd0d760fb440f8865071a080421e84e70dc202ac49c90b901ef1d5441382a081831834323858b165242d45298b2b01822b6a075c639001617dc2d3863f01d606ec3de909b12860544841881f091a06ba075cafd165211ec1118a5315b50396012821900ee01f4005860d031606bc86d88fa81ab25a44b38c2b163103062a980f6817312d454d80e4810b01dc3068647119e0c1c012805100ee062c4678b3d03ee002c30680b908b62c3c85a80848173191c2c589f908b62be2042c11d086501de0058025043201f431c807703ee07d404280c1211a1d645ea80b917d1030654b8a930c1242d40dd864704b22a62042c1f503ee01dc0288085211a116c5de408588b62a3a03bc00b0eee1ff403b875903ea03ac0428b4301820c6420584d101de2f2a060c92b10ca0a6c1e7909b17ad0216005807703ea03ac3ac87770ffa014413980c101aa06ec3de909b0632250c20584d107da021421e80ef175e0a5412840ef8b220192075c7590eee1ff43d3821d04d2035418c840b09a22e9c5e585910b7d03563bb892b10ca0a6c1e785ab175d03065eb8257175102163ac8bbf176e16445a189f91749020e43283ce80ef002c012821900fa17dc3bb87fd010a07dc0fa86bf08b62a4c0dd87bd213611c44a1865d07da1084205843b15122a441bd8465016a051454684b51111019635f8230803b24a40604015804a002c10c801d00fa17dc032860d211a157c32386d90ff2162c2d0801519ea33ec35f84f10a1205c429681552122241c0ed8933192e1adc66b401580161b641a1860d0c8e4234012821900fa17dc02880151bfe29c40fe845b15c634fc71d89231c4211ac0414015804a423403b800b00a2086403e86d90686183432385a10abe1afc278801503fa1b543ec8465033e410a03bc8c31db2046a00ac0151c0a0af46d24065804a086403e801d001601dc03288050f82345c0e9880103ea2dd4845889d09e21d4c82280c18d2e1f72032c06500ef002c10c801d00a242343ac8077018220143e085c700e218840e9864b0b1607d406a86bf17922ef45d6817b04a1035640080d508ca02d417986fb209d035689f903481831d648468025043201f431c800b0bee07d45f78bf50d7e164428484a11b0101de00e8759211a002c03b84b30c4207d45ea8ba9057a2f5a03bc07703ea2f7203bc01d0f4e1d64846800b03ea2ed45f782bd17e9007606080d50db207dc03b801d03ea188454340778db6048a00ec0eb03ee002c012821900fa07d42fb87c1100a131c5469151152211b4205880100ee1d4c3ee801d201503ae0fb827e81ab030402880250016086406a82770c1a01f42fb81f716622b444be8b1712fe062c6158b2508d6020c572825b11f60c2c0d740e585fe089455a40dd88d20bfa06ac0c100a2131c13b860d047e03541ba80b503ee2cc45688b07162e157c0c5846d052a02ec7f38001097e1f643e781db1fd6041c1e4819481ab01440fb8465162d030602881f701821b6422d8b16818307d40fb812309662a7a05cc1bb0f7a09bc84d408583ea0144144408390021adc415850680ef102c192911480d7164c35f822a80cb07d45be405183d6002c20b8025043207dc028880100fa17dc31c815d0eb60eec68782a7007608341bd86bf0d821de40fa80650c1a1de436c806b211a34fc4818e2080d734145a0817f15c901961d1817900ca2df45ba88050f850196032908d17921b6c5f7406580ca1b6c54f4065964a201403b40518016105c01282190ffa1ddc03e803b8c72057452b402583d607dc028803b004a0504355800b00d606ec032908d0c76416485a858b02fa2c42032c051001605043558025007607dc035909b128a21943bb87fd098e03940c590590c0e162c874816900ca1d644b08963161e04044fc831905fe2be425a825e80cb050400586ab03ee014401d80e520b2162c012806b037601940418b430c7605f46fc89f91b3d020e005909b128a21940dd87770ffa18ec0be8ddd224e37e2035c6011616423488c8de50a1e379a028c1eb02821aac01d80510db23322028c03b02821aac300855f100a41645138a2903ee240458b403b83d6002c01d87770ffa105c0a081f700d60144846824d010606ec0a3909b08e2252c82c90b5071a162c01084d706ba02140bf8ad512b20aac55d40858376066c58f4083801600ec3bb87fd082e09340a0806b211a01440fb80250d5625a4562896715fa062c0f19059216a12d42c58b2b163210cc2a98169046603dc0ee824903820214013406b83ee002c01d87770ffa105c0a08601049a41642c5806b0376051c84d8471128a252c289838d09ae0d740418ac90113333c3a88c8e810741642c5818b0c0e43a4041911901122d0c3a88d1a811306ec0cd8e1c81072c744b8896f04aa2c02035c1f7007600940a08601001601ac5628cdb2232021a035d059001600ec3bb87fd082e09343ef8025028218040c5860721d205540b4806b22320d0c0418b431b6a05d46db408380161ddc3fe8417049a1f7c2638083105a11a426387df00161ddc3fe8417049a020c1b681b701e6062c14f86070b160224056ca3b1201022600587fd0fbe105c2fd86bf0a26197430d80c0810712fc041406ba0b2162c3fe87df0c02) (ReplayFast.packedGroup 6 0x181c19a800b00d6009401080d3010e00cc0a18df1216a37ba019ce15216a384a010c18b0c0e00cc2b68021096a2a6c15540338ada008438587770316181c30686470b16002c06a81e308d21fa44a1815105ce38b4019908d164d00ce0c5800b1c5a10cc0aa82330c76031401c81dc804b062c303860d0c8e162c00588fd010e00cc3ac80248067002c043851d006a376c6f18b0d0c1e06ec4a190e902a200ca01ac00b010e00d459381431635021e25a90af0322041407f802114aa2d4201ac777220a03540f18469006a06ec3de88b5128625141f6886501d610ea01ac51d0c8e162c0058e2f1c16041420281dd21d2144c0db863b018a055401a406b8316181c30686470b16002c6fb8a6514d238d407281e31c363434234840506fa01ac727908d08662cec1688233018a07740578f4880d70df420285fb0d7e0c64495892d12660fa442b90910682176c2d1852d00da13bc08d8fc902aa091a00bc3350c1a02d40058017195e32fc6768ceb0eee117466c808903761ef424389fb128625141f68865087603ac672864702fe162c1118c8c802f0cd405a800b08ba002400b807d0c7201ac6e18e331bea06ec46e822702ba250c72981510eb2073c0628b3880d718e419a860d00161ddc0358d9b02ba1d6c01d807b08361afc47d8d19012e36f2035c777066a002c03580e1090e23744a190830a6e37c43ac90b5010d038631c800b1bc6034c0ae875b0d7e01ea035c22700d5021e586824f1bdd01ae3bb800b1bc614dc03b82211c160f3c0434017816a1174004818b066a002c30380171b8638cc0dd88dd128605441138e530eb242d459c90e9006718ec0ef4017816a1174004818b0c0e1834323858b066a002c019806b002e28346d981bb01c236fc3ac90b515fe43a431d80c502aa05a40e78101108e0bfc14d90fa81c31c2c159894709f203846de914702fe2bfc1af8d1881c31834287406b8316181c30686470b160cd4005806b010e034c0dd848711ba088c4a1815101c242d4874863b02aa073c3ac80c516650386724817f1a65034e71790b51c59021e0058087211a089c71640878e1a002c1138b271c5a0d4c070817f1a561b04295406b8316181c30686470b16147403580870eb203ec874816901a6121c11185bf049e17e456e896b1daa23ea069c759031628e451b8b27020203741274087804238bc52a84871202093c59a406b8d7e17ec1e785090e5a0a0c29840338316183425f910501aa2ad2012cdf11c2a050c7174009866a002c6fb8e351cb606ec004807d010a18e40ae85370eb623948418725125a073c8968d390ea2031459d4009866a002c71a81bb1cb637143068647031616b430380090066393c85a8515228e05fc38f8e5516760ddc69c80250e1e0d4c36090168067002c5348a650c1a00cc4808b3a806714740058e5b14d229940c5835300d6395407d90e90c7603140aa8169039e009c080884d0a32077427c86311de6444a004ce3514d229946fb8dc5031600cc25f8e1b159a064423f837d07320404004902480c3087446781c30f8e0c0c096860d0c8e062c19a800b1cb602142d6860700c2008a028c46300a2002c5f28bbb17ce2dcc3bb845d010e12d407b8be300760c4c0c880d281ef12d4300864903221f5c714405188c6002c5d58be517762f9c3bb845d17a61ef424389fb128625141f6908310ca41c429b8be301d62f7c85a914717c22a54070805081d717ec18c86bf07521e62072c18b0c0e0aaa06ac00b146e28ac0a18a1a815b050c70c40898016333466c8ced028632fa043c00b17a62eec5e3814317cd02160058d0d1bee386c72c8077880a00ea028c9250b9900e60db81ce806b212c0e7402580721b3a00ac59b0a25002e0f580250016086400a863f0ffa01dc03e85a70c7200d43068051015a423432385a1010e06ec3de909b08e2250c1f6881f087a080427386e1015603942688421081602240778084810f021c66d40ad80a200d43068219004a01f400a8077001602b4210840b03ee2b1455d8ac32136248c0bf894500da2b24060c72d078d02b60288219004a01f431c85a7002a01dc31f800b03ee25544a88ac503761ef484d847112860fb440f843d0dc202ac072408599221d4466840518016005403b803503ee014422d860d0c8e2b0484685a103ad00d610c802500fa18e400585f70b4e005403b87770ffa18fc0288085018200d40fa908d16e202b484581bb0f7a426c23889430cba0fb440f828109a210ec2a880ef06f62ddc23285a1016a191c0a285e321c234245b540c188b6005403b8051006902b60fa8b74810b005409180778fbe18fc012800b043201dc306864700fa169c31c8085018242341a180d5015a06ec3de909b08e2250c1f6881f040210f427386e10156039421088fb120202444f540e5a136252c1c6894510ca11c42fb87770ffa1e84126893921721af435d80f681ab1d642fb85a70b1618343bb87fd0c7e1afc06a87bd213611c44a2865d0a22108428488fb120202444f640d58c1a1ff406a842111f6240404889e681ab1d643bb831910ca0f3c51f8ae30206055408d40c1810a009410c807700fa18e400585f70b4e1834323858b031618fc0fb80e501d6030420581af01aa05540dd87bd2136250c0a89083087e207a060c0770c1a062c323858b004a086403e808503ee)))) (q (q (q (ReplayFast.packedGroup 6 0xabc2d68447088606d40cc87d705ae0b4c04a804d0296012c02ac1e70155012e2d681e5020a04da004c063001600d415a805100fa019c004802181923d3a004c2b50c02119c0338375048206643eb87d905ae0254065814b0636110c1fa8021015500060048017000201540158811066a06e410c908901ce05e40ae804b1a2e359c409858b00f21bec5f9815f17d9015610c8811066a01545e18b6d0eee133c19688130f862ee42f381a9174a354413e85a480ab204419a908901ce05e431d815d00960cb440987c30b42179c02a8d5116f6422c3bb814e80ab1c7c7d1870d0e162eba025c2b51722019c78c4001802e000410c81b90016008431d807d0096183402a810f211a00340918e4d0c8e057437d8595072e16842a98e5280ab002c07b80c90372002c0ae81cf1096088429b80548097002c5f280791775009679283ad1e95008682c858b0c02192406482b50372002c23387d722463f240aa84ef0ab21bec16e884c8003086400480170016009430680210c8e01f42c58001197e33ac0ae85f7001f1d6c06480790df62212000c01700120094000818b053e1834323855f056a119c3e788cf038606bc09a812f00ee418402590b30301000615a806701921834323855f056a119c3e787d9025a2cf4467844306ea003c27180011cf60aec73e400f8abe0ad400584670fb204b459e88cf08861d7c1ba80ad001e3d7c7a182bb1e6d008630682b5001616b482c858b00420d0c88c914700d6062c30388b902d203d42334021856a0904767800b00ce008465f8ac701861bec3eb87d91ec23c941d88f4c80430ad403382411d9e00841ba8077856a119c3ec812d08860462010cb3d004101ae6758ce711fa3392012c2b500162dcc5f28bbb0eee00945f18077178e018610e8466804b002c5f290590b1600943ac908d17c22f7c3858553220d00960058601152a030c15a864900ce2eec5f284670fb208745e3840504c5002600b8025001100a637d8566804b00a419a8219178a00a484480e708b201aa004c009178a002c19a8df68013005c00487b5004a002403080e7066a01ae5fd8bdd037601e2030d089001100960048335099e2df2004c00b17ce08640058ced00c2396c004806b0049018610c8060802f005c0f38017016a118c10c802900160424306823503d2048c08e80e102ba191c07580ae824737d40068b0c823b002c0758b391c66423488c8e4d1ca6046e4438387039103ae0dc800b0eee003459383470f7a122431d8943128a0fb4432843b01a603ac08acb35216a2cca057cb39211a168405740b38b5a02ca084c00b17ca003407ec1e9152900a610c802881ef37d400681e916190396767807c81c3084472b40d59c32003458d40338e1608da014c00b1cb6003481e401784ea005c0058029197e37dc01982190eb242346fa8df11bde17fc3bb85090d7e164446083ce8067002c01940298052005a069c58f02f900a60058029000502b6386870b1b7d00a6005802919da02b46748051043233aa056cecf001606643eb87cf012a448c00f814d004607cc5638053a11a41640528663216500a622e8029015a014c0698219033205e420e8419032e055c0058d3714c2297c0f981a70c962ce403fcecb053e23cc03f40d3815a10740ab800b101a396c03e81f316721d6484680af9ca60b147264053815a107400580531cb638cc005805303e62ce43ac8b431ca6089c6e140ad82ae066400580af015a034c0bc807d00a207cc59c87591686394c38f870b1f29034e0cc85ad01a61d648468ecf0fae1f3c7e49123014a0134331813681a73b3c0cc85ad032e1f5c3e7801b812a006c00f81bf04d641640c881dd09c60422056c19902ae02b4057c80d022a2572056c00b1cb602243ac908d16863954727871f1b8a1afc2c8870f054e40e481990311cb21f5c32181d48113002c0f98b3a805300a422e80888157002c043c1f3158d018e0cc841d1bc100a6005845d0052018c10c8759211a01ec0768e191c2a384c686841d042d01ee7058e331c5e38b4385822e80c71174014800b00f603b4031407b801607cc593402982ae06640058e1b1c6a100c1be807b101a1f643eb8e5b010a180404a8e73204206442ff800b1a1a0df40dd8403030a055c23484bf059e10a4176889107d2186c0a8885707da24ac0e783b7086e1adc014407b9f320b4481140518eee13da01dc591007317f43bd870b0a12073201ac1f3167100ce0f98b0c802f086405a800b00a20cd400b8033197e33b46758777046a3364044803519d214dc01d88db08360a6c64688b508d2052201ac335001633640dd8ceb0c1a191c2c5803519ca42d40cd8ce6806b1834323858b031e181c0058cd903761ddc65f851d11fa339c2d090e9158e18ec0628155039e211c425829b10ca22d428f846902923232019c335016a002c22e802100fa00cc7198e5b1bea050c05c8e18806702d422e82ed066a009405c87770c7e18e42d3860d0c8e162c19a800b0066378c50e8a191bb606ec3de84830c1e250c4a283ed103e10f421d86e101560e0c1508871006a37bc85a817d1be100d643285f70b4e1afc28887990a161d5c47f40338eee18e4005815d0a6e1d6c03b88db00f6382c14d86bf056600ca012c00b14ca29a4615808480430cd4005802114c238cc52f8e5b1bea039405640218316) (ReplayFast.packedGroup 6 0x2f40c3c1f1157102f630687f9030e248c05e41fd83e22ada0fac00b03e22ab41058aa2806f002c01b41878016061c0f88ab7155a35cc55440bd801607c4555408580161fe405e8125101a201464381ef181e021422d8c4f03ea07de10e87a718b60a1462041f580160652042c00b190e319c0f584150812313c62d8465186207e455b8759168602140758c410e3e0a540d38ee083d71ef4238800b03f22adc3ac908d01d631fc63c87e70b2200e44a58c5b071a2d0c26b83511881076e2c98572824b20345b240db910e0b5485440bd80161fe40ed81df08461f643e78805024a116c22e81c3016a08746af81f903d61d6484686fb107e3aac0bc801121d6036c31a80bd019507ae00584c715722aac37d824d08ee40ac257812e824b1fe40ed81df0fae201421185ff001607e40a68759211a07940f58465016a0d6437d81d518f6320409286bf057a17246218b431abd07ae84687590846002c0d48c7b18a2320409286bf057a1424856863d188632145a1860122460b4c82c8c5d009a229475484308353108c2ff800b0eee0934238909b0f7a251439b8301189630ec0d48b4318ad07966348c6118c606de3bb8216829b108c00584c715722ab43bb824d213607340ab8945016a219423281b71552448c04a80ed029a09ac55541df80161fe43ec880516ce1ddc0dc845b08ba2d5c05a84170df609345aa87a700ce2e447a641b980162d9c3bb8b5b08e2426c4a289471296219427c838d03be105c2688b5708ca02d437d90a916c21d6485a81b883bf002c18c84d716be0d848468a8483b71e3c00587f9100a076c2ff8423035e117405a835903de07746088c0901ee1bec3bb90ec835f1e3c0d781dd8016131c84680b683b7002c3fc8b4f03b3002c263800d016d075e2cc86fb07c507561ac800b039a31840778c62839b11c489841cb80162d9c5af8b6106b203ba0e3cc3b01de30f20e2c00b16ce2d5c5a78b5f16c61ddc20b87590612020c5b041c183de30420dcc00b098e2d9c5428b5b16be0d6423887bd016e17ec17880ef0e6e2d545b0840b020a42bc5ac41b79552145c1fe41af801607bc08e41a98ef2061430a419f83ce003400b419d81ea301a0cdc489164d06560fc8ab6831f07e455c418182be31c20bfc1f317cd05f603e82c882ef07c4607417580162adc0fc8b6482e3002c05b41659d763b0415f8ebc82bf07cc5f2401980322dfa0abcaff00162a9a0a9c0471775053e6358c71059216e4636414b95721ff4557414997ce104470d4147987231ac0e58c6c825b30e40968c5e81e703cc25d89f6828b1abc6394143828642c4634847718a5050e62f8c73090631520a0c1f9155902fe05f813f827e11b423d8c68827f30dc2388c42826b04d461c8361154d04d61a98351155d04be61c8b5503f22a9a07acc7101ea2d72096c2950005049663d858d1901048e60484f1181904765a78c051822303c07b84710f7a108c4ba4109a2aa2d9207bcc0f0d7e302207ac1ed001a2aba075c70b18fd0386621870f1901037e2788c7a81ab433462f848918e502fe61c8c5f090e31ca05dcaaf01be31b205bc0af180e2a840fc8b4e815f21e4055caaf03de2a12053c6fb1e2502261e583c90b9501d6005807b037601d2042cb43032e02ea03fce33001a336203cc00b1c9a13947294075801601ec0318edd1285019600581e71999018e3de860f1c3217bc70a4061814e059415b817680a718ec0294059821e003413380d51c9a3bc4729405380162f945e980c90df61ddc3de8e7517c21d64028c00d16e5012e1ad8064803f1ef405b89430391005e00580591529002659d81e919d900060008017056a002c004802b08ce007c025819900163b3c0bc8df302b208646ed8df508223e6200fc2b50056119c005801f009708740f38cbe803f00ac005880d1bea1f640cc8ddb0822007c03e817902b21bec7c9401f8056002c4068df51bb610440cc87d7056a119c3e38601224602540a5814d03ce008c0258cbf21820aba004c0010332002400f84591022014407381790002055c0f381f31f32106420e81a71d96014c10c88130f862b3c2d08cf309ca33e2029c49f032e086c0c884e121ee09e443e4051a112002200fc009000208640ab8199003e42240bc88111f32079c20e840319a9007e0ab8199211205e4408832d102607cc7cc85e70832107420181a710fa28cc51a807f1645002600080170012086403182b508ce0874005801f00fa014403a401f8c02192403082b508ce1f1c0cc87d7012a448c00f814d00a6008a03ac1e719d5018602a82b500c1018e15a846700160874027c1e719d9002600b80090001012e15a84670f8e1f5c3ec80218b5a0ad402782d318b2032a004c21902ae0664031800900ea3e62004c0210c7e018c00482b508ce002c0258e19030a1dec0f38ceb211a1e9c3ac8e4d1b8602b438f8e530bfa223475683da80970ad43ec87d70332018c23387c700a201f42d686010482012a010c06300120ad423387c702ae002c72d80850b5a01e47cc80bf004101e615a82410c0216b423387c703321f5c3ec804b85ae0b4c04a8011029a008c62c80cb0de242cc82c40098432055c0cc800b00c60224004804b00fa05e40288f8306b62ce2025c2b50482019c0258f4f1f960b0c805404b856a090423387c70c02019c0ff844d0046)) (q (ReplayFast.packedGroup 6 0x28400a801702422d7455787d908ca000c03380c70df6029a050c80d0141029e0d38ec081431fe40db80171022005401487f90242116c0508a9516722c9c3ec880508ca10942088b3b00062b7458d822702ae12d40c3843500fa056403380c9014d028640280171022005401487f90fae1f643e780a0819b2f4c3078bc6814311940018121020602240f9898f131a2f4c0dd8227175602840cb84b5215e035c07f810509262f8403e863901a502860f9812108ca000c5e9822717561ef40dd835b131a263c0618873178e0164050860f1286054442a83ed087610f41bd83d70526041c03e860105a610d42809059079205ac0b980cd0446059407c831f022e3c12083c639039e05541e8820d0df60b32081c1d103e6086a00bc811002a00a400b810318922034638841d080a2d741038c548207005c3fc80011012204400a8029020607cc586841d1671040e00b88110ff2000440480150052040c0f48ceb16e632fc306840512463332081c7f90002202400a8029152a2ce4306892304bd005e4088029002e2abc60381ed0052204400b8b5d005220443ec87cf100a116c2328102802f204400b819900523bf40f98017902200a43ec87cf100a116c23280170207000c3068189035606cc491816d079217b40c684c10036041c080c163019903b66008405180501460288be481bb14b42848be0816702b414e405997a6120c5e3401b80363d7470d404d9676066c563401b84ce088200ac805101a085c0148811002a2d7402c87f918e21f5c3ec87cf00361174026800d211a301c635821d0eb231546368145045d01360018c7318e21ddc5ae8c49155e009430082d320b2448c280804d02aa00443db8103004631ac85a82c7028a031c37d8f5e804b31cc638877716ba05f4012861b0571006e5ae8c710bfe31cc6248c5f01ea1ef40768c0718aa006c8468b4318d602fc39b401b96ba31cc6248c5f01da315407a8c07032e1ef401285ad00350096638822b02f9005640680291022016410b87f90fae1f643e7880518e631c43068c490c8e162c0198aaf01ba0b2416991230f8a13bc059801508ba000c12080c70df63b042b38f61022e231c01281db1e12112463685790045005663980330c1a191c62f80bb002a301a06ecc7118e61ddc624875b0456186c8ae88f080671834323858b211a168401940bb989231cc62f87bd04560b240b7858b0eee26cc4da8aaf017642d463681450566154c4a288ed0fc60c042ed8c391852095462a40bb831626cc4da8c6b0b4a17ec08080dd0e6d00ce4db8c6a802b18340068347155e25144a38015070231ac85a8c6d017600ca115cc730eee17dc3ad8d85028a42d424a8c6a842f01643fc81b7900a0002041cc8718f231fc0758b2c80b300a43fc80590f1e118404187d9100a31cc3bb81b7045603d46038759211a31b410b8c6a8457048411541b788ca0646557800300ce05fe06382628207166c35f806f10520c6206ccd0d00ea386c72a8e4f030a08ca03ac1590f1e01d2027c04f17cd02260bf8b3a8107118402c822d01121e3c01487f9100a116c8468e3500fe38b43bb87590632020c7174089885e08b4230802901b216b4300914701121f5c3ec87cf08ca02940b080030cc603a406540d98ff208b402c8461001a1e3c014807d0fb22014232908d0322040c3ac81b70006032437d883f01b23d320dbcbe717be06dc5f0410396e633940ac81028323003409081ab03223392119c63d229908c659381f317a508b623080290fb2119400180670192098a0b1c7d302c6417a115c00d180d088e14882870a7a1ac4828419182aa040a078c19101e1016640680290ff21184638880508b6119472d8e3300061ef4111805903ce33ac3ac8e53044e42346e18e4d168600ec70c42278f7a094a02cc21b17ca1834103908d0c8e168402c4223805211846388b3903e6088a112cc3106b62ada111c1e9043508867dd8ccc843733ac0908be484230de47a0420b801618420bbc00b02ee2ada103c60d12450806005847d08ee300a0fec00b06b20d8455241b180160d741b08aa2830f0efc4444085889e06c2014c0850c1a23ec01440db98b6235c62040bd8eee002c26b88a9115a0a6c432909b08720c6463190b518c100a6402880d010a183400587f90052116c23280b5017a303c6088c05039a102c10040bd900a2034042860d0016131c3fc80bd001a42344918647190e31e462d85a1040e31fa05ec45b0016201423280b5101a02143fc8187001607f4306800b03e2248c5568aab08160732014c805101a1f5c042860d00161fe405e845d016a036c6078c1118021ddc1ac8417005242343238c0901ee1bec2c589fc8053105c0058359154200a426b84770403248c6014029915622b442e88650a2e303416984ef0b32031c01440db88ba02d4402880d010a183400584c70ff20804006908d0c8e321c63c86fb0b420d6406d8c7e840320140058201030d034643286bf0b36144c06885d08403117405a880d010a002c3fc81fd06b211f43068777006e105c0ffc4d7115222b414d886508720c6408dc00b03e22acc32340bd900a2034042800b0ff202f46078c11180a30043bb8417213611c44a2894b10ca0e3418c84d718120d848468aa0817b183400584c70ff202f4006908d0c8e319c6438c790b42046c63f40bd8016) (ReplayFast.packedGroup 6 0x9c00f845d016a00a460886fb167a233c323812b02662ae41ba86188053006c3fc8015102200243eb8805001a009c00f845d016a0d6440687d9001618343bb8029006e105c126804d0122024c02086470b1604f409c80770065013603f8b3d02ad00de30680370c8d00a6005810f00ce00a420b817e8067302407b86fb13f900a6087806718022cf4014401f80161834323858b003e31444e689c918d2304420b8ae3157200cc04b90b5011a14fc60f8c8105a61b0464288af0eb6310c2a7846901e100ce1b08417001627244e6860d18f60344456889509ad007e3068647001600cc01b8417009a024404985a10f3607943de8471003e19741ae85fb183101363bb800b155a426c00f89450362219404b831900c900de4d48aa9134e2b8c600403380160d840198417017a007c234813f028626bc4d88c0505fe0aac082808d03c900ce1b0800b1802311c00f84210416305405c8097186a0bc46254027801a201440687d90036002c004860d102200543fc8c4f138a271c6438c0f0c8e2b8c55b802718ce117459e80b500ce00a61ba90e6804f002c4e289c70c1a191c5718ab706c2062c238802901f642d463c80331286252c841838d09ae104c10a8c1d02aa00fc0408521004e05a464140338c1e237406d402980162adc1b08c7f0b4a123c04b88a903c23072006c8050036002c004860d10221fe4014800d006611740fe81f115522ae420b877708fa07fa019c8110ff200a400688050036002c004801501aa00dc20b81f115722ab43bb81f5068e025c4a28ebf00c900a6402880d0036002c004860d002a1fe46278c870052319c22e80b506b207c455b80910126307436a804118f2191c10786c3027a3ef2014c00b0c1a00a463f81f1043e2ada014c00b03e2072455b894701260e044438c78803f11c405e401b801220443fc801b100a000463980330159006e0048811002a1fe43eb87d9101a20140008c71155e006c22e800300ce027c06386fb21ce3d8482a8f5b0f2a064200dc805101a31c43fc8c7318be1ef462489b513661834323801b216a31ac2fd86bf047644bc1648c071106448c0c580fb02d202ec013841b0102305a00dcaaf0b3231cc0a28c6d0b4a25dc04b891506be305a004c60d002a007c3c780090016006c04880930daa1e6c3ec84650c8e247405a813d0df6405200dc0090016007c3068811002a1fe43ec880508b6119435580b50036062c01e86470052013455c8aad154610840e64029802a062c01e800b1022025c0458081042a16941e4816701f6417c08c80cb06ea102c05c8820803720143ec87d7002a1fe4033806d0036191c2c580288037002c1fe8ab9155a2a841a3801b128a030408d4029801607c46088c050eee073406386fb08e23d8448b87950405002600f878f0c1a204400a87f90012003401489b3136a0ab46034029802a024c048860d10221fe43ec880508ca044c32383430b1604f409c85a100522b8c1028209023100a60358cec8013204400a8009155e1f6423286ab00060b2403380c70df6027c30c83d906f23d5404b84f118d50026402801f0f1e1834408801500da1fe43ec845b08ca1aac001807d0012062c01e8647019200a44b6896b0df60b040504029800618e42c580c9031618341ad821502aa029c0148a6514d2015a053c003146e28e402bc2c1009b1bec1bc8618805306ec0e78847109a0a6c41c88b5127604a2004c7f90012000c064878f0d5601f4014804d01362b1c45a86fb0036250c59a885d216a0264032402980ce000c06486ab00ae0de404b802880af0d6c37d8f4080531e3c03e863903d201ec826891e803f183400a801f001600a40488093101a005460e86d518f21f6423286c30c8e02d409e81a48053203400f800b00ae183440889c5138e1f642328647016a0b0437d83790051015e00f880d02ed007e4088015014e16d4056801f0122024c461880d1a6e1b5472687d908ca044c36184f10df6410a00fc45b101a20440568057014e18e440287f91cb6298452f8b391c6611940dd8003044e030c6e18c2b1c32183c4a18151003e073a056c80d18e1029e40686ab1cad015e408880d00ad02861aa8210813f000c0eb8aae813b33a40058c0c81372c9c0058aac80ff2b1c0058aa080f733940058c0880cb2ccc0058ab080bb03a408c4051910616b404f809b11ee0174132404b8e060272014c067044a30847a0401f82aa085200dc1bd003d005e54a8be717be2f848a0804a802b201440680291022006c6398017002a1fe4638803316ba014420e845b189101466398c5f0f7a31c45ae80f50822301c62a8759211a2d0c05f81468037203400d8811002e20140284063881e3782028c01500521fe400087d908b6119400180510eb2000c846819900c6396c0a48e4f1caa2d0c37d86bf0b2a154c28480b3071d018e3ac8003211a00040318b43015a1c7c0d386fb1e05018e03d81bb00c6250c0a8806500fa10d40aa8ed080cb01d403c405180fe079c6758ced084a10446468065044e1bec6578ec90792143200dc80d1022005c01487f900360484402800117ce116c23280530005006e4028811002e00a43fc80010fb21f3c22d8465016a01443068207031206ac0d9801b079205b42f6818d0f5a13040804017901a00a440880a1002a005c0908b5d18e2107462480291022))) (q (q (ReplayFast.packedGroup 6 0x118c40980b100ce30c40738b6502f21f0c610815b18f201bc2788eb907b23c3a016c003066a00b2019c10f00ce02d40638f64805b000c087800908b21184231881302f2019c05a80e70f86162c01580c70c6e1d6c01080290a6e06b44708625037621a4093856480532d7c37d89de804300ac20e815b1e1900462d2864a800700242af8029030200a40088be70ff600a40088b5d00420314087800900023b3c0be84650f86000c0338bdf09e23d5c863802d0d2e0a8a008c029002207cc01140118052002401984650002312463987770b0e0042019c029021e0024001806703e63b3c3e18c6b02fa031c019403591a210d43b881731f923d947a788a515dd00ce03784f11d86230c7ab40298052043c0ba40298016008408781f916ce1ff40dc80b6804b16b404a91230fba004c37e8136804300840c0802100123b3c0be810f08ba116c3e1800300ce05e40128bbb17222f7c023875b09e23c5c4948f0e804b05e40f98c49018e10740238f0c80471fec6394021821e002c0fc8b65001600843fe8b6680430024767800b016e2d9c5b1821d0eee2d64205845b0f862d5c24a8b5e803f04340524019801620da00bc77f0c1600243d9401580123b3a008cecf02f900360e08b668013201400c801700161fe4006802908ba02d41ac80090eb2423400f821d0f4e108c6af8011190231ec62e80e1045d0046005824d038d002600b8019003e108c0148025001a1f3c3ec87d700120054019845d016a070c1c8803f11be05e400885830c26028c30480230042110c1578229010900ce005912303f22aa402283fc805300940068019002e002c3fc803300521d64846801f1686108c0f281a9190231ec1098c4280670094006881100321e3c00b800b00121fe43f88d5f028600a43ac908d03ca007c0d48c7b18a2317408583188053006400b8009001a1f5c3fc801f03f20532012c00d1022006400b800b0012005403687f908b6119405a80250eb242340e584230bfe07540f28c8118f61afc2c888af0cb6310c4628b43071a050c85c40258032119405a845b002e002c3fc801f031e108c00581cd0281007e00c800d002e00240ef400d902200643e787d90fae005c005800d001200543fc8c11133626745a781af0eee108c22d845d049a02d45ff835902e2007c25480250b5a18041698883224639cc7148eed00221edc0da8193047218d437d84d521663b6c604402598022d3c0bc8048803f002c5a784230eee080426b81dd115a3afc6044019802e002c00680090ff200644068805024a303c643908d18f2006c627841503d607dc633401b80161d6463f85090b2203ac22d846518ce30c43de833f0076250c4a38c5b07da0e045a1856f1882189414b4019802e002c004880d032a049200bc00d0012204400a806d002e2d7460380ad0bfe201463980190eb24234636802918d5006600b88110fae02b400480150032006c30082d32246237c29f905880372d74624841d100a20343fc80248033204400b8aaf100a20343ec87d7015a0034603800916ba00543fc845b08ca000c00d80190c020b4c21a82b100ce0f2400f853f013d007e474805100be0dd425a83f28033005c408880518e6116c62f87bd08ca000c55780ad0eee1f6400480150ff20b2400c8067013e031c37d86370b3a39d463640198592000c557801918d60fac46180c70df6185a00dcc7318be1ef42ff8c55028610443078737128e31ac27c90b5028a033a00bc7f9036e00340048811002a1fe400b801f0f1e00cc3eb87d90f9e201422d84650006006c846803500fa16b4300843520b20f240528161027a198c02e4035a11a1d640018035168600dc71a8e2f1c5a36cc1a580ee806f1d640598159211a00dc72a8b2d1c9d00de3ac80b3211a1ef41138dbf05c636f201ac0750292036200dc81108ca000c22d8805003e00240068017006617fc3c7801500da1fe46768cd90376089c657803500fa10d40aa801b1dba22fa01ac1bb0b4e18e40ac8035108e3b4201ac7bd0c7e0a6c41182b31d9a15440258ce68067204400a806d16e620143ac908d17ce2f845ef85fb00531afc2c8823c803f005c006800910221fe4402801f0eb200a4406845b08ca423472d8e531c66000c72687bd044e164401c8dc316863862014c80d17c9005e0048811002a1fe4014801700661f5c402845b08ca000c01a860105a6220c0f9808920b22c9c29f822711ce2ccc0ab86bf215e304c58d403588b6201400b80290f1e0024408801500da01f431c815903e6022459381bb01a6092c08a4033802e00344088086802f00a43c7800d0012204400a806d0ff2263c4c68b730fae201422d846517ce2f4c00182271756005c03e860105a610d444184ef02d603e482c90af0b1614fc0668bdf128a17ec35f88ea802f2f4c5f38003044e2eac54a80c306b626344c78033032e12d4857803d03c6041401f8043002e0b84047837880672a54061835b17a61ef40dd8059019a250c0a8885507da10ec1bd8106805300244068811004f00d45f2401f901a33aa00dd14720b201ec2c585a10d7e196c673400d801a074400487f903b200340f7800d00160024092400d8012204400d800d0f1e1fe407a401b801a074400488110ff2067a006c0091022203405681e717c9002640880150ff21834004801b00161f5c3ec8805001a) (ReplayFast.packedGroup 6 0x1f043ac8ecf0c9201c42f085e70e060a7c3768635037e01cc011802f100240d481186bf06fa3182011cc4f16ae312c6268801045d005668b81d30abe1bfc25b8023181e01ec07b8bff1002165415e904b0b42302a003c0090002001468b81d30abe006c003802918e231242078c6b002a1afc0bc80471f2100a6004801b000a345c00081d30486001c2af800d801a008e2e980308043315c16d8c5a801b301c60780ed01ee200481a4005800a09d400680090042086463840218abe08640ba400d800a09d4000802300422abc0048001003600344008aa9082e2ab42af86db150a2aac3bc846b06fa161c816902307fa1fbc1cd91228043006c00080090042008c624855f0db62d742078c55030a1de476787c302f2011c1648c6b1d0e2bca010c00900361e3c2af81f91d9e1f0c5b18b5f16ae00fc11d400d846a00160008009000a003476786c9006e2ada006c005001a086455b400d80120ad400d800108ce001403387c1018e0084014837503e231c4305877f023e11140064029896207c4638402184860ad40338c07181e0d64305877f120a0a6437d813106ea23e47a04005856a019c00087c1001200cc26382e9000a010401584a51d9e0b243ad80210ede031c0fd8aa115560a54688402180360cd40048ecf02f21f0c26382c91026162c01080288083000424d8033856a006c000800908ce001c121803315422abc554826d15560d64400877908ea135c456886506120972019c009056a006c000846700ce031c0198c4906b6434c1ba90e70fb63b3c7a2875b059100ce15a806703e2002400082b50036119c063824318021bec4008f630fb63b3c019875b0139008e36c80b68037000400480231d9e086423084650db201c43e1864b016a1c0c2c580af0b421bec02080430036320c2e9817c808731b42e98c7e803713c431b801a808331ac2e98c78806b1afc2ca90411db5008e00080091d9e119403887c30c9602d4381858b006a16840208c0d1812048c605863700450106004800104321f0c325803503a616843e0846500e21c0c05a86d908c23b3c31082f30fba1d4c1e6814f0df60104400802f990600bc5b240419f42413c81b81a3021100d600486490bc2116c00087c108ca01c437786d908c202dc03380b50db208643108375026a04bc01a803f155e04b40638f2e807f20040ba403580ce3fb47a382950edd00be63f81a118f1005e00b88030ed602a43ee401f89761c5c3fa40198c021dc400f400184320002007c00b00b5000e0018b5707fe2d62006c35b018e439c73d86e50e01000e204841518890006004800d001e00640018d172112039c31d85a708c2116423188131ace0004034858b005603240ae803509e2148447088e510d21c9483f802f1da100d67338e5f1c7218fc2a981bb0f7a457c314402f83760a943ac8e3e8007000c004825d001e000c00c800d0012118422c8463066a1f0c0008b2f00d22a740178b3e802706ec0094019801e0034005800300122ce400c8ecf1cad00660058d170abe2f946b38078801f00340048019006a118c196881300d23b3c2f9858b0056039c0ae800e806b003400480e5001200d468b855f0032003400587fb1c9e2f9c2728e550eb2013a01ec5b5001605640a9403b80162f7c0f3807a806b0064006800b00061fec59d402f837600b200cc00d0016000c004800108c2116c23280b500322cec00a8e350abe345c72c81bb17ce00b47274019801a000423280b508b6118400180090032039468b855f00a61ddc30f863b001638b40dd81e701a601ec3ac8e4880331ddc23280b508b6118400580090136019c064863b03761ef400c8065005e0ff4016855f152900be0048034805b13c400940198c8a04ec59a401382b200bc165400d8006002400680190025008e37d801b8a122202009cab7190e313c2af8d1716ca004c00d90891ace320c0ad808280371ffc63840138abe345c7678c7916ca313c641817902b613c47cd8929218e13f427f86971f4a3dec33280130fba0eb43e3839f1f19006600c800d0006002419a80b10f863b3c073801b0046359c3fd8c7b16ce320407184f280470024058801b0ff62ae200dcecf01ce1d6c3e183350036227463d401b8eb61ddc2c3889d16bd006600680030012006c016855f1a2e3b3c011801918e6076460840198eee006462482c90b0e2d7200cc777003207646008c09092a3032016caa1155e07bc2af8a8480370034001800900363b3c68b855f004600b401d8c51190a08ec63d403b80461d6401d875903a200640e281a903c900b632485e7053e192c76781c30f8e199c8598d7d0dce1f7200dcaa915721ddc0a580090abe2a142c3825c801b1184006801b0012157c5b28c0f03de31c200dc00d190e000c55b80091a2e31e4638803916ca1ffc00d400d88c200242af802d001200f422d8023033a00343e18575023900f6016800301562a82016c0091d9e00e4230802c807300242af402d8006116c23280b5005a008e4008022805b00240168d170eb23584325858b0072321463d8c810c6e037c37d91288073002468b8759007600e40dc403b98be31ac2978c6c8073108c0ea402d95722abc04d8a8508460732001c0091d9e000c19a8003005a00dc073800908b2118c05a87c3005605740f98bdb17da06ec0178520806f0cd4230810f0012)) (q (ReplayFast.packedGroup 4 0x1f0a003c00300160004004824300b50016001800b0002002400287c108b6119405a800d1c66001c0dd855f1a2e2f9400c8e4d005a01f2006c46500021f040048016800f0014001800b167200e40af40058012000c3c780e500021b642fb85b5000600143c7800b0002002400384650f8602d40e980c90df6079c5ef859509e21afc04c80351196168439680dc800f000c002800b03ce03f2002c78f0006002407280010db2000c0058005000e16d40048b7308b611943e18cd9016a413400940078012345c00080f30dfe090c3ac800300161f0423280710c9602d4179858b0fba1d4c06486fb13be38b4709817b1b7900160018001000a1b64005805516e50016004855f0006002c004845b08ca02d40028a95013606ec01687c31665001623280b500021b6c22d800300160024003801f03e60012003c0090f860042002cbc717562f4c2cc817a8007006c00080090f820014001908908c6129403882191ace0bcc3ee8d7d0e3a19843354003843200240028d170abe006c00087c103a6001c233800318e231245ae8c6b18be10742ca86bf001a3154817837d0b42407c3a687ef07363e440128046801b345c635855f16ba1bfc25b8c071872060c27a8d6718d9000e00380090002001468b81d30abe006c00a800d1a2e074c2af80030042) (q (ReplayFast.packedGroup 3 0x1846be869d0cd61c72003c001000a000c004846108c60cd408882750f8600ac0338ecf03a6039c0bc815d01923c2c788873b1e31001610c80010db2000c00080050012001c7678d170f82002c03e8179007a003401d84f1001e018c00e8f8e801f345c01d803d0f82002c3c48703165a192c2d08ce703ce2f82006cd1703a6090c37f8759051e01c403185e10bce3e4414f80130dda18d40df80731f1200341be91171c6500363d18df4800f000c00780091d9e0014004800300021f042e3800b00c6001c03e8179007a00340e98f910022004c013800b0afe08c2009ce130d7e3862008c00b161a07cc5dd400d8012) (ReplayFast.packedGroup 1 0x21b24002800300020024003908901ce1f04230845908c60cd4252811104ea01c46b382f302f200ac76f87dd02ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32428 : (runProg 6 (evenMask 217) (s32428,get4 s32428 0) p32428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 54] [40] 0 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h78 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z3282 56),Z7638,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4358,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1415,(R Z5060 u78 78),Z1415,Z1415⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5632,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z175,Z3553,Z175,Z175⟩,⟨Z1028,Z4726,Z1028,Z1028⟩,⟨Z1584,(R Z5177 u78 78),Z1584,Z1584⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z344,Z3771,Z344,Z344⟩,⟨Z1158,Z4817,Z1158,Z1158⟩,⟨(R Z1780 u102 102),Z5311,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6875,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z512,(R Z4052 u78 78),Z512,Z512⟩,⟨Z1260,Z4938,Z1260,Z1260⟩,⟨(R Z2043 u111 111),Z5467,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u107 Z3033 107),Z7223,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,(R Z7693 u92 92),(R u65 Z30 65)⟩,⟨Z924,Z4448,Z924,Z924⟩,⟨Z1431,(R Z5088 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2308 45),Z5679,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z193,Z3591,Z193,Z193⟩,⟨Z1065,(R Z4751 u78 78),Z1065,Z1065⟩,⟨Z1605,Z5213,Z1605,Z1605⟩,⟨Z2575,Z6442,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z370 16),Z3842,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1180,Z4843,Z1180,Z1180⟩,⟨Z1841,Z5342,Z1841,Z1841⟩,⟨(R Z2838 u120 120),(R Z6936 u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4130 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1306,Z4963,Z1306,Z1306⟩,⟨(R u112 Z2084 112),Z5515,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3077,Z7289,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,Z7818,(R u65 Z64 65)⟩,⟨Z967,Z4528,Z967,Z967⟩,⟨(R u94 Z1493 94),(R Z5112 u78 78),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5737,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z247,Z3654,Z247,Z247⟩,⟨Z1105,Z4771,Z1105,Z1105⟩,⟨Z1621,Z5238,Z1621,Z1621⟩,⟨(R u56 Z2646 56),Z6727,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,⟨Z1196,Z4875,Z1196,Z1196⟩,⟨Z1877,Z5397,Z1877,Z1877⟩,⟨(R u56 Z2864 56),Z6978,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4166 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1340 94),Z4985,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2201,Z5545,Z2201,Z2201⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7431,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,Z4580,Z997,Z997⟩,⟨(R u126 (R u94 Z1558 94) 126),(R Z5139 u78 78),(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,⟨(R u113 Z2506 113),Z5801,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z310,Z3712,Z310,Z310⟩,⟨(R u94 Z1136 94),Z4793,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z1676 u80 80) u92 92),Z5265,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2700 49),Z6815,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z483,Z3998,Z483,Z483⟩,⟨(R u56 Z1221 56),(R Z4914 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u38 Z1962 38),Z5433,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R Z2971 u62 62),Z7032,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4256,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1383,Z5014,Z1383,Z1383⟩,⟨(R u107 Z2226 107),Z5595,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3220,Z7558,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u112 Z3296 112),(R Z7650 u92 92),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1419,(R Z5064 u78 78),Z1419,Z1419⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5651,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z179,Z3564,Z179,Z179⟩,⟨(R Z1037 u92 92),Z4735,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1588,Z5193,Z1588,Z1588⟩,⟨(R u49 Z2531 49),Z6298,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z349,Z3793,Z349,Z349⟩,⟨Z1162,Z4826,Z1162,Z1162⟩,⟨(R u43 Z1789 43),Z5316,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2793 56),Z6897,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4076,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1278,Z4943,Z1278,Z1278⟩,⟨(R Z2048 u111 111),Z5475,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3044 107),(R Z7238 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z35,Z3335,(R Z7741 u92 92),Z35⟩,⟨Z931,Z4468,Z931,Z931⟩,⟨Z1435,(R Z5092 u78 78),Z1435,Z1435⟩,⟨(R u45 Z2312 45),Z5697,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1071,(R Z4755 u78 78),Z1071,Z1071⟩,⟨Z1609,Z5221,Z1609,Z1609⟩,⟨Z2600,(R Z6549 u92 92),Z2600,Z2600⟩⟩,⟨⟨Z376,Z3854,Z376,Z376⟩,⟨Z1184,Z4850,Z1184,Z1184⟩,⟨Z1853,Z5360,Z1853,Z1853⟩,⟨(R u56 Z2845 56),Z6945,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z589,(R Z4140 u78 78),Z589,Z589⟩,⟨Z1311,Z4968,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5522,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3092,(R Z7401 u92 92),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z7834,(R u65 Z68 65)⟩,⟨Z983,Z4552,Z983,Z983⟩,⟨(R u94 Z1498 94),(R Z5117 u78 78),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z5754,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u38 Z267 38),Z3672,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1114,Z4775,Z1114,Z1114⟩,⟨Z1630,Z5246,Z1630,Z1630⟩,⟨Z2663,Z6760,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1201,Z4891,Z1201,Z1201⟩,⟨Z1885,Z5416,Z1885,Z1885⟩,⟨(R u49 Z2902 49),(R Z6982 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4186 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1350 94),Z4993,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2205,Z5553,Z2205,Z2205⟩,⟨(R u109 Z3147 109),(R Z7450 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,Z4588,Z1003,Z1003⟩,⟨Z1572,(R Z5147 u78 78),Z1572,Z1572⟩,⟨(R u113 Z2511 113),Z5840,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z321,Z3719,Z321,Z321⟩,⟨(R u94 Z1141 94),Z4800,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5271,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2714 113),(R Z6840 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,Z4008,Z489,Z489⟩,⟨Z1233,Z4922,Z1233,Z1233⟩,⟨(R u38 Z1967 38),Z5444,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u126 Z2984 126),Z7078,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u16 Z779 16),Z4276,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1398,Z5022,Z1398,Z1398⟩,⟨(R u107 Z2232 107),Z5602,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3236,Z7573,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R u112 Z3306 112) 126),Z7670,(R u65 Z20 65)⟩,⟨Z904,Z4388,Z904,Z904⟩,⟨Z1423,(R Z5072 u78 78),Z1423,Z1423⟩,⟨(R u107 Z2277 107),Z5662,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z184,Z3574,Z184,Z184⟩,⟨(R Z1041 u92 92),Z4739,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1592,Z5201,Z1592,Z1592⟩,⟨(R u113 Z2551 113),(R Z6410 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3800,Z354,Z354⟩,⟨Z1166,Z4831,Z1166,Z1166⟩,⟨(R u43 Z1802 43),Z5321,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2801,Z6912,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z551 107),Z4088,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1286,Z4952,Z1286,Z1286⟩,⟨(R u56 Z2055 56),Z5493,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3063,(R Z7252 u92 92),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R Z7756 u92 92),(R u1 Z39 1)⟩,⟨Z936,Z4490,Z936,Z936⟩,⟨Z1477,(R Z5099 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2326 109),Z5711,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,(R Z4759 u78 78),Z1093,Z1093⟩,⟨Z1613,Z5226,Z1613,Z1613⟩,⟨(R u113 Z2605 113),Z6677,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z385,Z3861,Z385,Z385⟩,⟨Z1188,Z4858,Z1188,Z1188⟩,⟨Z1862,Z5373,Z1862,Z1862⟩,⟨(R u56 Z2851 56),(R Z6961 u92 92),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4148 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1322,Z4973,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5529,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3102 u92 92),Z7411,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z87,Z3460,Z7846,Z87⟩,⟨Z988,Z4556,Z988,Z988⟩,⟨Z1503,(R Z5126 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2491 49),Z5768,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3680,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1126 94),Z4783,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u16 Z1642 16),Z5251,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2677 u120 120),Z6793,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3981,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 Z1210 56),(R Z4905 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1890,Z5421,Z1890,Z1890⟩,⟨Z2942,Z7012,Z2942,Z2942⟩⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨(R Z1357 u92 92),Z5001,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2213 43),Z5569,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z7480,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩⟩,⟨⟨⟨Z161,Z3521,Z161,Z161⟩,⟨Z1007,Z4618,Z1007,Z1007⟩,⟨Z1576,(R Z5154 u78 78),Z1576,Z1576⟩,⟨(R u113 Z2515 113),Z5978,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z332,Z3735,Z332,Z332⟩,⟨Z1150,Z4804,Z1150,Z1150⟩,⟨(R u38 Z1742 38),Z5279,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2726 113),Z6857,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z501,Z4016,Z501,Z501⟩,⟨Z1248,Z4926,Z1248,Z1248⟩,⟨Z2018,Z5453,Z2018,Z2018⟩,⟨(R u126 Z2991 126),Z7164,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u16 Z785 16),Z4292,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1404,Z5036,Z1404,Z1404⟩,⟨(R (R u107 Z2241 107) u111 111),Z5610,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3258 u111 111),(R Z7592 u92 92),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7681,(R u65 Z24 65)⟩,⟨Z908,Z4429,Z908,Z908⟩,⟨Z1427,(R Z5079 u78 78),Z1427,Z1427⟩,⟨(R u45 Z2299 45),Z5669,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z188,Z3581,Z188,Z188⟩,⟨Z1057,Z4744,Z1057,Z1057⟩,⟨Z1601,Z5208,Z1601,Z1601⟩,⟨(R u113 Z2555 113),Z6429,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3828,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1176,Z4838,Z1176,Z1176⟩,⟨(R u107 Z1828 107),Z5330,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2834 u120 120),Z6916,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨Z1301,Z4956,Z1301,Z1301⟩,⟨(R u56 (R u38 Z2065 38) 56),Z5509,(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨Z3073,(R Z7256 u92 92),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R Z7767 u92 92),(R u1 Z44 1)⟩,⟨Z958,Z4516,Z958,Z958⟩,⟨(R Z1488 u30 30),(R Z5105 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2336 45),Z5722,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,(R Z4767 u78 78),Z1098,Z1098⟩,⟨Z1617,Z5234,Z1617,Z1617⟩,⟨Z2628,Z6714,Z2628,Z2628⟩⟩,⟨⟨Z392,Z3866,Z392,Z392⟩,⟨Z1192,Z4865,Z1192,Z1192⟩,⟨Z1867,Z5381,Z1867,Z1867⟩,⟨(R u56 Z2857 56),Z6970,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4155 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1330 u30 30),Z4980,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2176,Z5536,Z2176,Z2176⟩,⟨(R u45 Z3117 45),(R Z7424 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,Z7851,(R u1 Z100 1)⟩,⟨Z992,Z4564,Z992,Z992⟩,⟨(R u126 (R u94 Z1549 94) 126),(R Z5131 u78 78),(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,⟨(R u49 Z2496 49),Z5778,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3686,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u94 Z1132 94),Z4787,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u94 Z1653 94),Z5258,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨Z2681,Z6803,Z2681,Z2681⟩⟩,⟨⟨Z472,Z3986,Z472,Z472⟩,⟨(R u56 Z1216 56),(R Z4909 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u38 Z1950 38),Z5428,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2961,Z7023,Z2961,Z2961⟩⟩,⟨⟨Z764,Z4232,Z764,Z764⟩,⟨Z1365,Z5006,Z1365,Z1365⟩,⟨(R u43 Z2222 43),Z5585,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u94 Z3199 94) 126),Z7507,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩⟩,⟨⟨⟨Z166,Z3528,Z166,Z166⟩,⟨Z1021,Z4670,Z1021,Z1021⟩,⟨Z1580,(R Z5162 u78 78),Z1580,Z1580⟩,⟨(R u113 Z2521 113),Z6050,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z340,Z3763,Z340,Z340⟩,⟨Z1154,Z4813,Z1154,Z1154⟩,⟨Z1771,Z5295,Z1771,Z1771⟩,⟨(R u56 (R u38 Z2746 38) 56),Z6870,(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4038,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1253 u120 120),Z4931,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2026,Z5461,Z2026,Z2026⟩,⟨(R u43 Z3009 43),Z7200,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z794 16),Z4329,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1410 u92 92),Z5046,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2246 43),Z5618,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3264,Z7611,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3291 126),(R Z7644 u92 92),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4360,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1416,(R Z5061 u78 78),Z1416,Z1416⟩,⟨(R u107 Z2270 107),Z5635,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z176,Z3555,Z176,Z176⟩,⟨Z1031,Z4728,Z1031,Z1031⟩,⟨Z1585,(R Z5180 u78 78),Z1585,Z1585⟩,⟨(R u49 Z2527 49),Z6149,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z345,Z3773,Z345,Z345⟩,⟨Z1159,Z4820,Z1159,Z1159⟩,⟨Z1781,Z5313,Z1781,Z1781⟩,⟨Z2787,Z6878,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),Z4056,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1267,Z4939,Z1267,Z1267⟩,⟨(R Z2044 u111 111),Z5470,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u107 Z3035 107),(R Z7228 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R Z7696 u92 92),(R u65 Z31 65)⟩,⟨Z926,Z4458,Z926,Z926⟩,⟨Z1432,(R Z5089 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2309 45),Z5687,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z194,Z3593,Z194,Z194⟩,⟨Z1067,(R Z4752 u78 78),Z1067,Z1067⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨(R u49 Z2576 49),Z6446,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3843,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1181,Z4846,Z1181,Z1181⟩,⟨Z1847,Z5345,Z1847,Z1847⟩,⟨(R u56 Z2841 56),Z6938,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4132 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1307,Z4965,Z1307,Z1307⟩,⟨(R u112 Z2093 112),Z5518,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3078,Z7291,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,Z7823,(R u65 Z65 65)⟩,⟨Z968,Z4532,Z968,Z968⟩,⟨(R u94 Z1494 94),(R Z5114 u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u112 Z2478 112),Z5740,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z261,Z3656,Z261,Z261⟩,⟨Z1107,Z4772,Z1107,Z1107⟩,⟨Z1622,Z5240,Z1622,Z1622⟩,⟨(R u56 Z2647 56),Z6730,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z404 u80 80),Z3882,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1197,Z4883,Z1197,Z1197⟩,⟨Z1879,Z5400,Z1879,Z1879⟩,⟨(R u56 Z2865 56),Z6979,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4168 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1341,Z4988,Z1341,Z1341⟩,⟨(R Z2202 u110 110),Z5548,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7443,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,Z4585,Z998,Z998⟩,⟨(R u126 (R u94 Z1560 94) 126),(R Z5141 u78 78),(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,⟨(R u113 Z2507 113),Z5804,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z315,Z3713,Z315,Z315⟩,⟨(R u94 Z1138 94),Z4796,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5267,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2708 113),Z6821,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z484,Z4000,Z484,Z484⟩,⟨Z1222,(R Z4915 u78 78),Z1222,Z1222⟩,⟨(R u38 Z1964 38),Z5437,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R Z2972 u62 62),Z7033,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4263,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1384,Z5015,Z1384,Z1384⟩,⟨(R u107 Z2228 107),Z5598,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3232,Z7565,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u112 Z3300 112),(R Z7651 u92 92),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4380,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1420,(R Z5066 u78 78),Z1420,Z1420⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5653,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z181,Z3569,Z181,Z181⟩,⟨Z1038,Z4736,Z1038,Z1038⟩,⟨Z1589,Z5196,Z1589,Z1589⟩,⟨(R u49 Z2532 49),Z6350,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z350,Z3794,Z350,Z350⟩,⟨Z1163,Z4827,Z1163,Z1163⟩,⟨(R u43 Z1792 43),Z5317,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2795 56),Z6905,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4080,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1279,Z4945,Z1279,Z1279⟩,⟨Z2049,Z5478,Z2049,Z2049⟩,⟨(R u107 Z3045 107),Z7246,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R Z7744 u92 92),(R u1 Z36 1)⟩,⟨Z932,Z4474,Z932,Z932⟩,⟨Z1437,(R Z5093 u78 78),Z1437,Z1437⟩,⟨(R u109 Z2322 109),Z5706,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3615,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1089,(R Z4756 u78 78),Z1089,Z1089⟩,⟨Z1610,Z5223,Z1610,Z1610⟩,⟨(R u113 Z2602 113),(R Z6554 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,Z3858,Z380,Z380⟩,⟨Z1185,Z4852,Z1185,Z1185⟩,⟨Z1856,Z5363,Z1856,Z1856⟩,⟨(R u56 Z2847 56),Z6947,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4142 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1315,Z4969,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5523,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3099,Z7406,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,Z7836,(R u65 Z69 65)⟩,⟨Z984,Z4553,Z984,Z984⟩,⟨(R u94 Z1499 94),(R Z5118 u78 78),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z5755,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z268,Z3674,Z268,Z268⟩,⟨(R Z1119 u30 30),Z4777,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u16 Z1631 16),Z5247,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2669,Z6763,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1205 56),Z4893,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1886,Z5418,Z1886,Z1886⟩,⟨(R u113 Z2928 113),Z6988,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z676,(R Z4187 u78 78),Z676,Z676⟩,⟨(R u94 Z1351 94),Z4995,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2206 u110 110),Z5556,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u109 Z3150 109),(R Z7452 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z139,Z3503,Z139,Z139⟩,⟨Z1004,Z4596,Z1004,Z1004⟩,⟨Z1573,(R Z5148 u78 78),Z1573,Z1573⟩,⟨(R u113 Z2512 113),Z5842,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z3721,Z328,Z328⟩,⟨Z1144,Z4801,Z1144,Z1144⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5274,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2718 113),(R Z6842 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z495,Z4010,Z495,Z495⟩,⟨Z1235,Z4923,Z1235,Z1235⟩,⟨(R u38 Z1969 38),Z5447,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u126 Z2985 126),Z7113,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u16 Z780 16),Z4278,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1400,Z5023,Z1400,Z1400⟩,⟨(R u107 Z2233 107),Z5605,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3237,Z7574,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3309 112),Z7677,(R u65 Z21 65)⟩,⟨Z905,Z4400,Z905,Z905⟩,⟨Z1424,(R Z5073 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2278 107),Z5663,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z185,Z3575,Z185,Z185⟩,⟨Z1042,Z4740,Z1042,Z1042⟩,⟨Z1593,Z5202,Z1593,Z1593⟩,⟨(R u113 Z2552 113),Z6418,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3823,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1167,Z4832,Z1167,Z1167⟩,⟨(R u107 Z1815 107),Z5324,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2807,Z6913,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z554 107),Z4096,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1287,Z4953,Z1287,Z1287⟩,⟨(R u56 Z2059 56),Z5496,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3065,(R Z7253 u92 92),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R Z7760 u92 92),(R u1 Z40 1)⟩,⟨Z941,Z4502,Z941,Z941⟩,⟨Z1480,(R Z5101 u78 78),Z1480,Z1480⟩,⟨(R u109 Z2327 109),Z5714,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1094,(R Z4761 u78 78),Z1094,Z1094⟩,⟨Z1614,Z5228,Z1614,Z1614⟩,⟨(R u113 Z2614 113),Z6685,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z3862,Z386,Z386⟩,⟨Z1189,Z4859,Z1189,Z1189⟩,⟨Z1863,Z5375,Z1863,Z1863⟩,⟨(R u56 Z2852 56),Z6963,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4150 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1323,Z4976,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5532,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3103 u92 92),(R Z7413 u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z7847,Z88⟩,⟨Z989,Z4561,Z989,Z989⟩,⟨Z1518,(R Z5127 u78 78),Z1518,Z1518⟩,⟨(R u49 Z2492 49),Z5771,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3682,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u94 Z1129 94),Z4784,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1643,Z5252,Z1643,Z1643⟩,⟨Z2678,Z6794,Z2678,Z2678⟩⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,⟨(R u56 Z1211 56),(R Z4906 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5422,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2946,Z7015,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z729 16),Z4220,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1360,Z5002,Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z5571,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u94 Z3193 94) 126),Z7487,(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩⟩,⟨⟨⟨Z162,Z3522,Z162,Z162⟩,⟨Z1009,Z4620,Z1009,Z1009⟩,⟨Z1577,(R Z5156 u78 78),Z1577,Z1577⟩,⟨(R u113 Z2516 113),Z6005,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z3739,Z334,Z334⟩,⟨Z1151,Z4806,Z1151,Z1151⟩,⟨(R u38 Z1743 38),Z5282,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨Z505,Z4024,Z505,Z505⟩,⟨(R Z1249 u120 120),Z4927,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2020,Z5454,Z2020,Z2020⟩,⟨Z2996,Z7189,Z2996,Z2996⟩⟩,⟨⟨(R u16 Z788 16),Z4302,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1407 u92 92),Z5039,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2242,Z5611,Z2242,Z2242⟩,⟨(R Z3260 u111 111),(R Z7593 u92 92),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,Z7682,(R u65 Z25 65)⟩,⟨Z920,Z4430,Z920,Z920⟩,⟨Z1428,(R Z5081 u78 78),Z1428,Z1428⟩,⟨(R u45 Z2300 45),Z5671,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z189,Z3582,Z189,Z189⟩,⟨Z1062,Z4745,Z1062,Z1062⟩,⟨Z1602,Z5209,Z1602,Z1602⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3829,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1177,Z4839,Z1177,Z1177⟩,⟨Z1833,Z5331,Z1833,Z1833⟩,⟨(R Z2835 u120 120),Z6932,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4122 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1302,Z4957,Z1302,Z1302⟩,⟨(R u56 Z2068 56),Z5511,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3074,Z7277,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,Z7811,(R u1 Z45 1)⟩,⟨Z959,Z4518,Z959,Z959⟩,⟨(R Z1489 u30 30),(R Z5106 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z5724,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1099,Z4768,Z1099,Z1099⟩,⟨Z1618,Z5235,Z1618,Z1618⟩,⟨(R u56 Z2633 56),Z6716,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z395,Z3868,Z395,Z395⟩,⟨Z1193,Z4867,Z1193,Z1193⟩,⟨Z1870,Z5384,Z1870,Z1870⟩,⟨(R u56 Z2858 56),(R Z6972 u92 92),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4156 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1333 u30 30),Z4981,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2177,Z5539,Z2177,Z2177⟩,⟨(R u45 Z3119 45),Z7426,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z7852,(R u65 Z115 65)⟩,⟨Z993,Z4566,Z993,Z993⟩,⟨(R u126 (R u94 Z1552 94) 126),(R Z5135 u78 78),(R u126 (R u94 Z1552 94) 126),(R u126 (R u94 Z1552 94) 126)⟩,⟨(R u49 Z2497 49),Z5787,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3707,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1133,Z4788,Z1133,Z1133⟩,⟨(R u94 Z1655 94),Z5259,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u49 Z2682 49),Z6806,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z475,Z3990,Z475,Z475⟩,⟨(R u56 Z1217 56),(R Z4910 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u38 Z1955 38),Z5430,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2962,Z7027,Z2962,Z2962⟩⟩,⟨⟨Z767,Z4244,Z767,Z767⟩,⟨Z1371,Z5009,Z1371,Z1371⟩,⟨(R u43 Z2223 43),Z5588,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u94 Z3202 94) 126),Z7508,(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩,⟨⟨⟨Z167,Z3533,Z167,Z167⟩,⟨Z1022,Z4672,Z1022,Z1022⟩,⟨Z1581,(R Z5164 u78 78),Z1581,Z1581⟩,⟨Z2522,Z6054,Z2522,Z2522⟩⟩,⟨⟨Z341,Z3765,Z341,Z341⟩,⟨Z1155,Z4814,Z1155,Z1155⟩,⟨Z1772,Z5297,Z1772,Z1772⟩,⟨(R u56 (R u38 Z2750 38) 56),Z6871,(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z509,Z4040,Z509,Z509⟩,⟨Z1254,Z4934,Z1254,Z1254⟩,⟨Z2032,Z5463,Z2032,Z2032⟩,⟨(R u43 Z3018 43),Z7201,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z798 16),Z4330,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R Z1411 u92 92),Z5055,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2250 43),Z5619,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u56 Z3269 56),Z7624,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 (R u112 Z3293 112) 126),(R Z7647 u92 92),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4366,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1417,(R Z5062 u78 78),Z1417,Z1417⟩,⟨(R u107 Z2271 107),Z5637,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z177,Z3557,Z177,Z177⟩,⟨Z1034,(R Z4733 u78 78),Z1034,Z1034⟩,⟨Z1586,(R Z5182 u78 78),Z1586,Z1586⟩,⟨(R u49 Z2529 49),Z6182,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z346,Z3774,Z346,Z346⟩,⟨Z1160,Z4823,Z1160,Z1160⟩,⟨(R Z1782 u102 102),Z5314,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 Z2790 56),Z6887,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4068,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1275,Z4940,Z1275,Z1275⟩,⟨(R Z2046 u111 111),Z5472,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u107 Z3041 107),Z7233,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z7709,(R u65 Z32 65)⟩,⟨Z927,Z4460,Z927,Z927⟩,⟨Z1433,(R Z5090 u78 78),Z1433,Z1433⟩,⟨(R u45 Z2310 45),Z5690,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3606,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1068,(R Z4753 u78 78),Z1068,Z1068⟩,⟨Z1607,Z5216,Z1607,Z1607⟩,⟨(R u49 Z2579 49),Z6473,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z372,Z3847,Z372,Z372⟩,⟨Z1182,Z4848,Z1182,Z1182⟩,⟨Z1849,Z5351,Z1849,Z1849⟩,⟨(R u56 Z2842 56),Z6942,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z579,(R Z4136 u78 78),Z579,Z579⟩,⟨Z1309,Z4966,Z1309,Z1309⟩,⟨(R (R Z2098 u102 102) u120 120),Z5520,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3080,Z7292,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,Z7826,(R u65 Z66 65)⟩,⟨Z979,Z4542,Z979,Z979⟩,⟨(R u94 Z1495 94),(R Z5115 u78 78),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z5742,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u38 Z262 38),Z3660,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1108,Z4773,Z1108,Z1108⟩,⟨Z1623,Z5241,Z1623,Z1623⟩,⟨Z2648,Z6742,Z2648,Z2648⟩⟩,⟨⟨(R Z405 u80 80),Z3883,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1198,Z4886,Z1198,Z1198⟩,⟨Z1882,Z5405,Z1882,Z1882⟩,⟨(R u56 Z2866 56),Z6980,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4178 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1342,Z4990,Z1342,Z1342⟩,⟨(R Z2203 u110 110),Z5550,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7448 u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,Z4586,Z1000,Z1000⟩,⟨(R u126 (R u94 Z1563 94) 126),(R Z5142 u78 78),(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,⟨(R u113 Z2508 113),Z5806,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z318,Z3715,Z318,Z318⟩,⟨(R u94 Z1139 94),Z4798,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5268,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2712 113),Z6823,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z485,Z4002,Z485,Z485⟩,⟨Z1230,(R Z4918 u78 78),Z1230,Z1230⟩,⟨(R u38 Z1965 38),Z5440,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u126 Z2978 126),Z7036,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z776 u111 111),Z4266,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1385,Z5018,Z1385,Z1385⟩,⟨(R u107 Z2229 107),Z5599,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3234,(R Z7568 u92 92),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R u112 Z3302 112) 126),Z7662,(R u1 Z18 1)⟩,⟨Z883,Z4382,Z883,Z883⟩,⟨Z1421,(R Z5067 u78 78),Z1421,Z1421⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5657,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z182,Z3570,Z182,Z182⟩,⟨(R Z1039 u92 92),Z4737,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1590,Z5198,Z1590,Z1590⟩,⟨(R u113 Z2549 113),Z6402,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z351,Z3797,Z351,Z351⟩,⟨Z1164,Z4828,Z1164,Z1164⟩,⟨(R u43 Z1793 43),Z5318,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u56 Z2796 56),(R Z6907 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4082,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1281,Z4946,Z1281,Z1281⟩,⟨(R u38 Z2050 38),Z5480,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z3047,Z7247,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R Z7747 u92 92),(R u1 Z37 1)⟩,⟨Z933,Z4476,Z933,Z933⟩,⟨Z1439,(R Z5095 u78 78),Z1439,Z1439⟩,⟨(R u109 Z2323 109),Z5708,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1090,(R Z4757 u78 78),Z1090,Z1090⟩,⟨Z1611,Z5224,Z1611,Z1611⟩,⟨(R u113 Z2603 113),(R Z6557 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z382,Z3859,Z382,Z382⟩,⟨Z1186,Z4853,Z1186,Z1186⟩,⟨Z1858,Z5367,Z1858,Z1858⟩,⟨(R u56 Z2849 56),Z6955,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4144 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1316,Z4970,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5525,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3100 u92 92),Z7407,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,Z7844,(R u65 Z70 65)⟩,⟨Z985,Z4554,Z985,Z985⟩,⟨(R u94 Z1500 94),(R Z5120 u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z5758,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z276,Z3675,Z276,Z276⟩,⟨(R Z1121 u30 30),Z4778,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1632,Z5248,Z1632,Z1632⟩,⟨(R Z2675 u120 120),Z6787,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3976,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1206,Z4902,Z1206,Z1206⟩,⟨Z1887,Z5419,Z1887,Z1887⟩,⟨(R u113 Z2934 113),(R Z6997 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4188 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u94 Z1352 94),Z4996,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u43 Z2211 43),Z5558,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3151 109),Z7464,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨Z1005,Z4600,Z1005,Z1005⟩,⟨Z1574,(R Z5150 u78 78),Z1574,Z1574⟩,⟨(R u113 Z2513 113),Z5851,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z329,Z3722,Z329,Z329⟩,⟨Z1148,Z4802,Z1148,Z1148⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5276,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2719 113),(R Z6843 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z4012,Z499,Z499⟩,⟨Z1239,Z4924,Z1239,Z1239⟩,⟨Z1996,Z5448,Z1996,Z1996⟩,⟨Z2986,Z7114,Z2986,Z2986⟩⟩,⟨⟨(R u16 Z782 16),Z4286,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1401,Z5026,Z1401,Z1401⟩,⟨(R u107 Z2234 107),Z5607,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3246,Z7577,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z7678,(R u65 Z22 65)⟩,⟨Z906,Z4412,Z906,Z906⟩,⟨Z1425,(R Z5075 u78 78),Z1425,Z1425⟩,⟨(R u45 Z2297 45),Z5665,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z186,Z3578,Z186,Z186⟩,⟨Z1044,Z4741,Z1044,Z1044⟩,⟨Z1597,Z5205,Z1597,Z1597⟩,⟨(R u113 Z2553 113),Z6422,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,Z3826,Z356,Z356⟩,⟨Z1168,Z4835,Z1168,Z1168⟩,⟨(R u107 Z1818 107),Z5326,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2829,Z6914,Z2829,Z2829⟩⟩,⟨⟨(R u107 Z556 107),Z4100,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1292,Z4954,Z1292,Z1292⟩,⟨(R u56 (R u38 Z2061 38) 56),Z5498,(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨Z3067,(R Z7254 u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R Z7762 u92 92),(R u1 Z41 1)⟩,⟨Z956,Z4504,Z956,Z956⟩,⟨Z1481,(R Z5102 u78 78),Z1481,Z1481⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5716,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z231 65),Z3620,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,(R Z4762 u78 78),Z1095,Z1095⟩,⟨Z1615,Z5229,Z1615,Z1615⟩,⟨(R u113 Z2616 113),Z6687,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z389,Z3863,Z389,Z389⟩,⟨Z1190,Z4861,Z1190,Z1190⟩,⟨Z1864,Z5376,Z1864,Z1864⟩,⟨(R u56 Z2853 56),Z6967,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4152 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1327,Z4978,Z1327,Z1327⟩,⟨Z2155,Z5533,Z2155,Z2155⟩,⟨(R Z3104 u92 92),Z7415,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z7848,(R u1 Z89 1)⟩,⟨Z990,Z4562,Z990,Z990⟩,⟨(R u94 Z1546 94),(R Z5128 u78 78),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2493 49),Z5773,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3683,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u94 Z1130 94),Z4785,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u16 Z1644 16),Z5255,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2679 u120 120),Z6798,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,⟨(R u56 Z1214 56),(R Z4907 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z1931 109),Z5424,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2949,Z7018,Z2949,Z2949⟩⟩,⟨⟨(R u16 Z732 16),Z4226,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1361,Z5003,Z1361,Z1361⟩,⟨(R u43 Z2216 43),Z5574,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3195 126),(R Z7502 u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z164,Z3525,Z164,Z164⟩,⟨Z1016,Z4652,Z1016,Z1016⟩,⟨Z1578,(R Z5158 u78 78),Z1578,Z1578⟩,⟨(R u113 Z2517 113),Z6006,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3741,Z335,Z335⟩,⟨Z1152,Z4810,Z1152,Z1152⟩,⟨(R u38 Z1744 38),Z5284,(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨Z2734,Z6864,Z2734,Z2734⟩⟩,⟨⟨(R Z506 u78 78),Z4026,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1251 u120 120),Z4928,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2021,Z5455,Z2021,Z2021⟩,⟨Z2999,Z7190,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z789 16),Z4304,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1408 u92 92),Z5041,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2244 43),Z5614,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3261 u111 111),Z7607,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,Z7686,(R u65 Z27 65)⟩,⟨Z921,Z4431,Z921,Z921⟩,⟨Z1429,(R Z5085 u78 78),Z1429,Z1429⟩,⟨(R u45 Z2306 45),Z5673,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z191,Z3585,Z191,Z191⟩,⟨Z1063,Z4748,Z1063,Z1063⟩,⟨Z1603,Z5210,Z1603,Z1603⟩,⟨(R u113 Z2557 113),Z6434,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨Z1178,Z4840,Z1178,Z1178⟩,⟨Z1837,Z5337,Z1837,Z1837⟩,⟨(R Z2836 u120 120),Z6933,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4124 u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1304,Z4959,Z1304,Z1304⟩,⟨(R u112 Z2080 112),Z5512,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3075,Z7283,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,Z7814,(R u65 Z62 65)⟩,⟨Z960,Z4520,Z960,Z960⟩,⟨(R Z1490 u30 30),(R Z5108 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5732,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,Z4769,Z1101,Z1101⟩,⟨Z1619,Z5236,Z1619,Z1619⟩,⟨(R u56 Z2639 56),Z6718,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z398,Z3875,Z398,Z398⟩,⟨Z1194,Z4870,Z1194,Z1194⟩,⟨Z1875,Z5387,Z1875,Z1875⟩,⟨(R u56 Z2859 56),Z6975,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4163 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1338 94),Z4982,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2178,Z5542,Z2178,Z2178⟩,⟨(R u45 Z3121 45),Z7429,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z994,Z4568,Z994,Z994⟩,⟨(R u126 (R u94 Z1554 94) 126),(R Z5137 u78 78),(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,⟨(R u49 Z2499 49),Z5796,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨Z1134,Z4789,Z1134,Z1134⟩,⟨Z1660,Z5261,Z1660,Z1660⟩,⟨(R u49 Z2688 49),Z6810,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,Z3992,Z478,Z478⟩,⟨(R u56 Z1219 56),(R Z4911 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u38 Z1956 38),Z5431,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R Z2968 u62 62),Z7030,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4252,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1381,Z5011,Z1381,Z1381⟩,⟨(R u43 Z2224 43),Z5591,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7511,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨Z172,Z3545,Z172,Z172⟩,⟨Z1025,Z4684,Z1025,Z1025⟩,⟨Z1582,(R Z5172 u78 78),Z1582,Z1582⟩,⟨(R u49 Z2524 49),Z6086,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z342,Z3767,Z342,Z342⟩,⟨Z1156,Z4815,Z1156,Z1156⟩,⟨(R Z1778 u102 102),Z5300,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u126 Z2769 126),Z6872,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z510 u78 78),Z4046,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1255,Z4936,Z1255,Z1255⟩,⟨Z2035,Z5464,Z2035,Z2035⟩,⟨(R u107 Z3028 107),Z7215,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4331,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1412,(R Z5058 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2251 43),Z5622,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3271,Z7631,Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z3294 126),(R Z7648 u92 92),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4368,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1418,(R Z5063 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2272 107),Z5642,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z178,Z3559,Z178,Z178⟩,⟨(R Z1036 u92 92),Z4734,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1587,(R Z5191 u78 78),Z1587,Z1587⟩,⟨(R u49 Z2530 49),(R Z6195 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z347,Z3787,Z347,Z347⟩,⟨Z1161,Z4825,Z1161,Z1161⟩,⟨Z1784,Z5315,Z1784,Z1784⟩,⟨(R u56 Z2792 56),Z6889,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4072,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1276,Z4942,Z1276,Z1276⟩,⟨(R Z2047 u111 111),Z5474,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u107 Z3042 107),Z7234,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,Z7723,(R u65 Z34 65)⟩,⟨Z930,Z4466,Z930,Z930⟩,⟨Z1434,(R Z5091 u78 78),Z1434,Z1434⟩,⟨(R u45 Z2311 45),Z5695,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1070,(R Z4754 u78 78),Z1070,Z1070⟩,⟨Z1608,Z5219,Z1608,Z1608⟩,⟨(R u49 Z2588 49),(R Z6537 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3848,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1183,Z4849,Z1183,Z1183⟩,⟨Z1850,Z5353,Z1850,Z1850⟩,⟨(R u56 Z2844 56),Z6943,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4138 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1310,Z4967,Z1310,Z1310⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5521,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3089,Z7399,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,Z7833,(R u65 Z67 65)⟩,⟨Z980,Z4544,Z980,Z980⟩,⟨(R u94 Z1497 94),(R Z5116 u78 78),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z5751,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u38 Z263 38),Z3671,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1111,Z4774,Z1111,Z1111⟩,⟨Z1625,Z5244,Z1625,Z1625⟩,⟨Z2652,Z6758,Z2652,Z2652⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨Z1199,Z4888,Z1199,Z1199⟩,⟨Z1884,Z5407,Z1884,Z1884⟩,⟨Z2893,Z6981,Z2893,Z2893⟩⟩,⟨⟨(R u109 Z664 109),(R Z4180 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1343,Z4992,Z1343,Z1343⟩,⟨(R Z2204 u110 110),Z5552,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7449 u92 92),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1002,Z4587,Z1002,Z1002⟩,⟨(R u94 (R Z1566 u78 78) 94),(R Z5145 u78 78),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u113 Z2509 113),Z5815,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z3716,Z320,Z320⟩,⟨Z1140,Z4799,Z1140,Z1140⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5270,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2713 113),Z6833,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,Z4006,Z488,Z488⟩,⟨Z1232,(R Z4920 u78 78),Z1232,Z1232⟩,⟨(R u38 Z1966 38),Z5442,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u126 Z2983 126),Z7070,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z778 16),Z4270,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1397,Z5020,Z1397,Z1397⟩,⟨(R u107 Z2230 107),Z5601,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3235,Z7570,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z3303 126),Z7666,(R u65 Z19 65)⟩,⟨Z894,Z4384,Z894,Z894⟩,⟨Z1422,(R Z5070 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2276 107),Z5660,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z183,Z3572,Z183,Z183⟩,⟨(R Z1040 u92 92),Z4738,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1591,Z5199,Z1591,Z1591⟩,⟨(R u113 Z2550 113),Z6406,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,Z3799,Z353,Z353⟩,⟨Z1165,Z4829,Z1165,Z1165⟩,⟨(R u43 Z1801 43),Z5320,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u56 Z2797 56),Z6910,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4084,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1283,Z4949,Z1283,Z1283⟩,⟨(R u56 (R u38 Z2052 38) 56),Z5491,(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨Z3052,(R Z7250 u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R Z7754 u92 92),(R u1 Z38 1)⟩,⟨Z934,Z4488,Z934,Z934⟩,⟨Z1466,(R Z5096 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z5710,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3617,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1091,(R Z4758 u78 78),Z1091,Z1091⟩,⟨Z1612,Z5225,Z1612,Z1612⟩,⟨(R u113 Z2604 113),Z6609,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z383,Z3860,Z383,Z383⟩,⟨Z1187,Z4856,Z1187,Z1187⟩,⟨Z1859,Z5370,Z1859,Z1859⟩,⟨(R u56 Z2850 56),Z6959,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4146 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1321,Z4972,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5526,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3101 u92 92),Z7410,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,Z7845,(R u65 Z71 65)⟩,⟨Z986,Z4555,Z986,Z986⟩,⟨(R u94 Z1501 94),(R Z5124 u78 78),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u49 Z2490 49),Z5760,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z3677,Z285,Z285⟩,⟨(R u94 Z1123 94),Z4781,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u16 Z1633 16),Z5249,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2676 u120 120),Z6790,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3980 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1208 56),(R Z4904 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1889,Z5420,Z1889,Z1889⟩,⟨(R u113 Z2937 113),(R Z7000 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z696 u30 30),Z4212,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1353,Z4999,Z1353,Z1353⟩,⟨(R u43 Z2212 43),Z5566,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u94 Z3188 94) 126),Z7467,(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩⟩,⟨⟨⟨Z159,Z3519,Z159,Z159⟩,⟨Z1006,Z4612,Z1006,Z1006⟩,⟨Z1575,(R Z5151 u78 78),Z1575,Z1575⟩,⟨(R u113 Z2514 113),Z5861,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z331,Z3733,Z331,Z331⟩,⟨Z1149,Z4803,Z1149,Z1149⟩,⟨Z1731,Z5278,Z1731,Z1731⟩,⟨(R u113 Z2720 113),(R Z6844 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z4014,Z500,Z500⟩,⟨Z1244,Z4925,Z1244,Z1244⟩,⟨Z2017,Z5451,Z2017,Z2017⟩,⟨(R u126 Z2989 126),(R Z7132 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u16 Z783 16),Z4290,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1403,Z5028,Z1403,Z1403⟩,⟨(R u107 Z2240 107),Z5608,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3255,(R Z7589 u92 92),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,Z7679,(R u65 Z23 65)⟩,⟨Z907,Z4418,Z907,Z907⟩,⟨Z1426,(R Z5078 u78 78),Z1426,Z1426⟩,⟨(R u45 Z2298 45),Z5666,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z187,Z3579,Z187,Z187⟩,⟨Z1056,Z4742,Z1056,Z1056⟩,⟨Z1599,Z5207,Z1599,Z1599⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3827,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1175,Z4837,Z1175,Z1175⟩,⟨(R u107 Z1819 107),Z5327,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2833,Z6915,Z2833,Z2833⟩⟩,⟨⟨(R u107 Z557 107),Z4112,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1293,Z4955,Z1293,Z1293⟩,⟨(R u38 Z2062 38),Z5507,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z3070,(R Z7255 u92 92),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R Z7765 u92 92),(R u1 Z43 1)⟩,⟨Z957,Z4514,Z957,Z957⟩,⟨(R Z1487 u30 30),(R Z5104 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z5719,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,(R Z4765 u78 78),Z1096,Z1096⟩,⟨Z1616,Z5232,Z1616,Z1616⟩,⟨(R u113 Z2617 113),Z6705,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z391,Z3864,Z391,Z391⟩,⟨Z1191,Z4862,Z1191,Z1191⟩,⟨Z1866,Z5379,Z1866,Z1866⟩,⟨(R u56 Z2855 56),Z6968,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z618,(R Z4153 u78 78),Z618,Z618⟩,⟨(R Z1328 u30 30),Z4979,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2175,Z5535,Z2175,Z2175⟩,⟨Z3105,Z7419,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3470,Z7849,(R u1 Z91 1)⟩,⟨Z991,Z4563,Z991,Z991⟩,⟨(R u94 Z1547 94),(R Z5129 u78 78),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u49 Z2495 49),Z5776,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3684,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1131,Z4786,Z1131,Z1131⟩,⟨(R Z1647 u30 30),Z5257,(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R Z2680 u120 120),Z6800,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z471,Z3984,Z471,Z471⟩,⟨Z1215,(R Z4908 u78 78),Z1215,Z1215⟩,⟨(R Z1939 u102 102),Z5425,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2960,Z7021,Z2960,Z2960⟩⟩,⟨⟨Z750,Z4228,Z750,Z750⟩,⟨Z1362,Z5005,Z1362,Z1362⟩,⟨(R u43 Z2217 43),Z5576,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z7504,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩⟩,⟨⟨⟨Z165,Z3527,Z165,Z165⟩,⟨Z1019,Z4664,Z1019,Z1019⟩,⟨Z1579,(R Z5159 u78 78),Z1579,Z1579⟩,⟨(R u113 Z2518 113),Z6007,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3756,Z336,Z336⟩,⟨Z1153,Z4812,Z1153,Z1153⟩,⟨Z1755,Z5292,Z1755,Z1755⟩,⟨(R u56 (R u38 Z2737 38) 56),Z6869,(R u56 (R u38 Z2737 38) 56),(R u56 (R u38 Z2737 38) 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4028,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1252 u120 120),Z4930,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2025,Z5457,Z2025,Z2025⟩,⟨(R u43 Z3005 43),Z7198,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z791 16),Z4319,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1409 u92 92),Z5044,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2245 43),Z5616,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3263 u111 111),Z7608,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3322,(R Z7692 u92 92),(R u65 Z28 65)⟩,⟨Z923,Z4444,Z923,Z923⟩,⟨Z1430,(R Z5087 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2307 45),Z5677,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z192,Z3589,Z192,Z192⟩,⟨Z1064,Z4750,Z1064,Z1064⟩,⟨Z1604,Z5212,Z1604,Z1604⟩,⟨(R u113 Z2558 113),Z6438,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3831,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1179,Z4842,Z1179,Z1179⟩,⟨Z1840,Z5339,Z1840,Z1840⟩,⟨(R Z2837 u120 120),Z6934,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z573,(R Z4128 u78 78),Z573,Z573⟩,⟨Z1305,Z4960,Z1305,Z1305⟩,⟨Z2082,Z5514,Z2082,Z2082⟩,⟨Z3076,Z7286,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3418,Z7816,(R u65 Z63 65)⟩,⟨Z962,Z4526,Z962,Z962⟩,⟨Z1492,(R Z5109 u78 78),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5735,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z244,Z3653,Z244,Z244⟩,⟨Z1102,Z4770,Z1102,Z1102⟩,⟨Z1620,Z5237,Z1620,Z1620⟩,⟨(R u56 Z2645 56),Z6725,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z400 u80 80),Z3880,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1195,Z4873,Z1195,Z1195⟩,⟨Z1876,Z5389,Z1876,Z1876⟩,⟨(R u56 Z2861 56),Z6977,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4164 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1339 94),Z4984,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2179,Z5544,Z2179,Z2179⟩,⟨(R u45 Z3125 45),Z7430,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,Z4578,Z996,Z996⟩,⟨(R u94 Z1556 94),(R Z5138 u78 78),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u49 Z2505 49),Z5799,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,Z3710,Z309,Z309⟩,⟨(R u94 Z1135 94),Z4790,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u94 Z1666 94),Z5262,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u49 Z2694 49),Z6812,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z480,Z3996,Z480,Z480⟩,⟨(R u56 Z1220 56),(R Z4912 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u38 Z1960 38),Z5432,(R u38 Z1960 38),(R u38 Z1960 38)⟩,⟨Z2970,Z7031,Z2970,Z2970⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4254,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1382,Z5012,Z1382,Z1382⟩,⟨(R u43 Z2225 43),Z5592,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3211,(R Z7526 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z173,Z3546,Z173,Z173⟩,⟨Z1027,Z4692,Z1027,Z1027⟩,⟨Z1583,(R Z5175 u78 78),Z1583,Z1583⟩,⟨(R u49 Z2525 49),Z6089,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3769,Z343,Z343⟩,⟨Z1157,Z4816,Z1157,Z1157⟩,⟨(R Z1779 u102 102),Z5302,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u126 Z2778 126),Z6873,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z511 u78 78),Z4048,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1258,Z4937,Z1258,Z1258⟩,⟨Z2041,Z5466,Z2041,Z2041⟩,⟨(R u107 Z3031 107),Z7219,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4332,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1414,(R Z5059 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2252 43),Z5624,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u56 Z3273 56),(R Z7633 u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32428 ok32428)
