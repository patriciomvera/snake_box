import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s23129 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123156241842252) (lf 155653) (lf 155653)) (node (lf 33538661720085) (lf 4295344168) (lf 33538661720085) (lf 33538661720085)) (node (lf 2056347) (lf 950336496316022792) (lf 2056347) (lf 2056347)) (node (lf 3440943) (lf 855787294031331388) (lf 3440943) (lf 3440943))) (node (node (lf 42334217805837) (lf 7600896311467144855576) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356211743) (lf 136347495432236) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 1062965521945559082) (lf 15369543845) (lf 15369543845)) (node (lf 3539297) (lf 7674692304856976687146) (lf 3539297) (lf 3539297))) (node (node (lf 1261021641035644936) (lf 123151745138716) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 128106595131529) (lf 102258876825652) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908945) (lf 6124985642184786214924) (lf 1908945) (lf 1908945)) (lf 109964249595932)) (node (node (lf 125355399856260) (lf 819741997224280094) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002018649834406036) (lf 7822320309438543102010) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800639) (lf 8560136005003482988558) (lf 8523800639) (lf 8523800639)) (lf 116559171977262))) (node (node (node (lf 7158066364012550996100) (lf 1117015865977405536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819292327) (lf 136347495432232) (lf 12819292327) (lf 12819292327)) (node (lf 1827023) (lf 950367282910494732) (lf 1827023) (lf 1827023)) (node (lf 3506491) (lf 1098992669026058320) (lf 3506491) (lf 3506491))) (node (node (lf 10805698697) (lf 7822347312344609701912) (lf 10805698697) (lf 10805698697)) (node (lf 140200551866551) (lf 1008922871206674476) (lf 140200551866551) (lf 140200551866551)) (node (lf 66527500509225) (lf 8707493781512778776584) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408249) (lf 8707800054874742849596) (lf 3408249) (lf 3408249))) (node (node (lf 2080612379) (lf 954863182198259740) (lf 2080612379) (lf 2080612379)) (node (lf 100344827939109294114947140) (lf 116553870311476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547861) (lf 6272631652368769122316) (lf 16443547861) (lf 16443547861)) (lf 107212987334686)) (node (node (lf 32438747488267) (lf 1116979577059967006) (lf 32438747488267) (lf 32438747488267)) (node (lf 1827015) (lf 927851479636181056) (lf 1827015) (lf 1827015)) (node (lf 3318163) (lf 6567779561946705330196) (lf 3318163) (lf 3318163)) (lf 139648916504628))) (node (node (node (lf 13221798021) (lf 8264852997332330070040) (lf 13221798021) (lf 13221798021)) (node (lf 105016045559987) (lf 102258474074156) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892581) (lf 122606553661476) (lf 1892581) (lf 1892581)) (node (lf 3457353) (lf 9002812838871671652388) (lf 3457353) (lf 3457353))) (node (node (lf 12013756563) (lf 954849988058529820) (lf 12013756563) (lf 12013756563)) (node (lf 46734412161093) (lf 102258876825646) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 1098966279136378888) (lf 15906726091) (lf 15906726091)) (lf 107212584681496)) (node (node (lf 10478164998020038557708) (lf 954873077803057180) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1712209) (lf 9150422830154240180278) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7231970430594467725324) (lf 2039929) (lf 2039929)) (lf 13086588968)) (node (node (lf 59926403915789) (lf 927828389891932190) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286937) (lf 1144030862041055296) (lf 5973286937) (lf 5973286937)) (node (lf 3293461) (lf 882795697656070180) (lf 3293461) (lf 3293461)) (lf 102265520750650))) (node (node (node (lf 10268778631) (lf 83566373748760) (lf 10268778631) (lf 10268778631)) (node (lf 35738222026797) (lf 1008906378532012076) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 134155385176180) (lf 7852597349) (lf 7852597349)) (node (lf 3424597) (lf 6936741474914936373286) (lf 3424597) (lf 3424597))) (node (node (lf 954846693886673028) (lf 139646432772124) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15503843527) (lf 1008916274136809518) (lf 15503843527) (lf 15503843527)) (node (lf 69826438324303) (lf 7231970428395444469768) (lf 69826438324303) (lf 69826438324303)) (lf 1144021517937393688)) (node (node (lf 15100813465) (lf 1144050653250650140) (lf 15100813465) (lf 15100813465)) (node (lf 1843409) (lf 7822347328837284118582) (lf 1843409) (lf 1843409)) (node (lf 17114816747) (lf 855771899660582926) (lf 17114816747) (lf 17114816747)) (lf 107214597963820)) (node (node (lf 32439284441139) (lf 9371900839435329765406) (lf 32439284441139) (lf 32439284441139)) (node (lf 1007691) (lf 1008922871206674508) (lf 1007691) (lf 1007691)) (node (lf 3473695) (lf 846770199171924010) (lf 3473695) (lf 3473695)) (lf 116561319460928)))) (node (node (node (node (lf 1204357) (lf 954876381639639118) (lf 1204357) (lf 1204357)) (node (lf 11363716799950764785684) (lf 4295393320) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510321693) (lf 950337596096102412) (lf 6510321693) (lf 6510321693)) (node (lf 3227955) (lf 1062952876890751036) (lf 3227955) (lf 3227955))) (node (node (lf 9463480452) (lf 900803493190172696) (lf 9463480452) (lf 9463480452)) (node (lf 69823350956063) (lf 954873077803057196) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047274535) (lf 1062965523153518652) (lf 7047274535) (lf 7047274535)) (node (lf 3309929) (lf 8707718980185845383210) (lf 3309929) (lf 3309929))) (node (node (lf 1261056275853246472) (lf 102258474123292) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8560262138234951729288) (lf 109955995140148) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443662515) (lf 738678309214519308) (lf 16443662515) (lf 16443662515)) (lf 113262784528412)) (node (node (lf 88859811120682653817520134) (lf 954849988058660894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 729111) (lf 1116994970222952506) (lf 729111) (lf 729111)) (node (lf 1148555360443547838) (lf 738678309751390228) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 136352529055790))) (node (node (node (lf 4630585349) (lf 1144050657881211000) (lf 4630585349) (lf 4630585349)) (node (lf 9076653868811560468630) (lf 1008916274136809512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 1062972117002059788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440961) (lf 6272640672762163413028) (lf 3440961) (lf 3440961))) (node (node (lf 1712271) (lf 9371900836136794882072) (lf 1712271) (lf 1712271)) (node (lf 139650796044470) (lf 1144037459110920236) (lf 139650796044470) (lf 139650796044470)) (node (lf 13282196222757367775272) (lf 7010402333927667777544) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3219847) (lf 8781713131959281877052) (lf 3219847) (lf 3219847))) (node (node (lf 3959676955) (lf 102258876825628) (lf 3959676955) (lf 3959676955)) (node (lf 44535523106831) (lf 954876376337989684) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147447) (lf 8560027917512914272268) (lf 8121147447) (lf 8121147447)) (lf 900827138461597726)) (node (node (lf 102266058326154) (lf 7822239229252087496734) (lf 102266058326154) (lf 102266058326154)) (node (lf 1630359) (lf 1144024264971190336) (lf 1630359) (lf 1630359)) (node (lf 3178761) (lf 6936741465019331723284) (lf 3178761) (lf 3178761)) (lf 107214598045750))) (node (node (node (lf 2617368583) (lf 83567179005976) (lf 2617368583) (lf 2617368583)) (node (lf 103916399648923) (lf 113254932529196) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 122606956314666) (lf 1876131) (lf 1876131)) (node (lf 3440973) (lf 8560136017098110894116) (lf 3440973) (lf 3440973))) (node (node (lf 46731190509587) (lf 2953117724) (lf 46731190509587) (lf 46731190509587)) (node (lf 97926681115943859833552900) (lf 1008908577555300398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943787) (lf 8707601867903835865096) (lf 16040943787) (lf 16040943787)) (lf 89620398735384)) (node (node (lf 10551960982613777399830) (lf 116553870311452) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 53331750395977) (lf 927841584031465526) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130793) (lf 8781496932788888633356) (lf 16712130793) (lf 16712130793)) (lf 116559171977256)) (node (node (lf 25841409253391) (lf 1144001175226941470) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711885013) (lf 954873077803089992) (lf 16711885013) (lf 16711885013)) (node (lf 3473689) (lf 1071946882005975076) (lf 3473689) (lf 3473689)) (lf 954870335869190202))) (node (node (node (lf 13490135177) (lf 83567179104280) (lf 13490135177) (lf 13490135177)) (node (lf 33539064438813) (lf 900822184887795756) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 1004406082002976804) (lf 7315693637) (lf 7315693637)) (node (lf 3359063) (lf 8560136018197622521894) (lf 3359063) (lf 3359063))) (node (node (lf 2080579607) (lf 4295327772) (lf 2080579607) (lf 2080579607)) (node (lf 40136939708425) (lf 1117005965339246638) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 8781496930589865377800) (lf 16040943823) (lf 16040943823)) (lf 10939105308)) (node (node (lf 352291) (lf 1008893184392364062) (lf 352291) (lf 352291)) (node (lf 1990867) (lf 9150539923744552026166) (lf 1990867) (lf 1990867)) (node (lf 16846332093) (lf 1098966279539032078) (lf 16846332093) (lf 16846332093)) (lf 13086752812)) (node (node (lf 92487031319406406267060242) (lf 3087368232) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1827037) (lf 1144037459110920268) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 1044928582776586282) (lf 3227941) (lf 3227941)) (lf 136352529055808)))) (node (node (node (node (lf 1204359) (lf 1117005968225271886) (lf 1204359) (lf 1204359)) (node (lf 11437260579116744491030) (lf 100059853537320) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305045) (lf 1004392886252634124) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 936853186835775550) (lf 3506485) (lf 3506485))) (node (node (lf 9961593105863866925062) (lf 1008889885857677336) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34638576082975) (lf 113254932774956) (lf 34638576082975) (lf 34638576082975)) (node (lf 16577798375) (lf 1062965523690389572) (lf 16577798375) (lf 16577798375)) (node (lf 3342701) (lf 9002857882564526833714) (lf 3342701) (lf 3342701))) (node (node (lf 10805780629) (lf 113254932578332) (lf 10805780629) (lf 10805780629)) (node (lf 15772278987) (lf 123151745286196) (lf 15772278987) (lf 15772278987)) (node (lf 66528305913909) (lf 846764700271607820) (lf 66528305913909) (lf 66528305913909)) (lf 123158389325852)) (node (node (lf 1035927981061849222) (lf 819741997224329246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038938879508502) (lf 9371873833230728282170) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523817057) (lf 846764700808478740) (lf 8523817057) (lf 8523817057)) (lf 13086752820))) (node (node (node (lf 4630683653) (lf 1008889885857382424) (lf 4630683653) (lf 4630683653)) (node (lf 16644489368) (lf 139646433067048) (lf 16644489368) (lf 16644489368)) (node (lf 1013431976714764448) (lf 122606285127700) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178821) (lf 8781397866791225835556) (lf 3178821) (lf 3178821))) (node (node (lf 1319049) (lf 86864103194652) (lf 1319049) (lf 1319049)) (node (lf 4362592317) (lf 123151745187886) (lf 4362592317) (lf 4362592317)) (node (lf 16712016101) (lf 738678308946083848) (lf 16712016101) (lf 16712016101)) (lf 3441023)) (node (node (lf 12550627467) (lf 109955995140124) (lf 12550627467) (lf 12550627467)) (node (lf 100949364644900102929465358) (lf 1008922871206674484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130791) (lf 7010510422517748121612) (lf 16712130791) (lf 16712130791)) (lf 954870333990141982)) (node (node (lf 33538124898341) (lf 837756396404949022) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510288981) (lf 136347495530560) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 9002857866071852417044) (lf 3195149) (lf 3195149)) (lf 1008913531129298998))) (node (node (node (lf 11208417415) (lf 819738698689380376) (lf 11208417415) (lf 11208417415)) (node (lf 7010609527555859234970) (lf 139646432821292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 116011228725310) (lf 1925315) (lf 1925315)) (node (lf 3440975) (lf 7674701308757696561188) (lf 3440975) (lf 3440975))) (node (node (lf 46732801155093) (lf 102258474024988) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412670170696942895236) (lf 5100797998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 8707610875103090622472) (lf 1941613) (lf 1941613)) (lf 107212584878104)) (node (node (lf 8191075032088930599054) (lf 954876376337989660) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14027448521) (lf 1144014369366474806) (lf 14027448521) (lf 14027448521)) (node (lf 1121531563521933528) (lf 8707908114877520871436) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 136352529055784)) (node (node (lf 61026049810447) (lf 954849988058906654) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101272217) (lf 9150512912042392404040) (lf 15101272217) (lf 15101272217)) (node (lf 3391773) (lf 846768000148668454) (lf 3391773) (lf 3391773)) (lf 1116999922454822970))) (node (node (node (lf 2885804043) (lf 1008889885857579032) (lf 2885804043) (lf 2885804043)) (node (lf 33538661785629) (lf 1008908577555300396) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906709733) (lf 1062972118612672548) (lf 15906709733) (lf 15906709733)) (node (lf 3490139) (lf 8560145025396877279270) (lf 3490139) (lf 3490139))) (node (node (lf 10671562903) (lf 123151745122332) (lf 10671562903) (lf 10671562903)) (node (lf 57729796874249) (lf 1144030862041055278) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144045712696983758) (lf 8781505937789120135176) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 13086654492)) (node (node (lf 1400995) (lf 86865713922078) (lf 1400995) (lf 1400995)) (node (lf 102762974726248130400632900) (lf 9372062982216054931510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443482301) (lf 7010501416418004992014) (lf 16443482301) (lf 16443482301)) (lf 123158389325868)) (node (node (lf 1089971177395601554) (lf 4295327784) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810587) (lf 9371900865823608832078) (lf 1810587) (lf 1810587)) (node (lf 3162407) (lf 846774597218435122) (lf 3162407) (lf 3162407)) (lf 927851487487967304)))) (node (node (node (node (lf 1335435) (lf 1008922877850550356) (lf 1335435) (lf 1335435)) (node (lf 11437512784544503480342) (lf 5100797992) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778319) (lf 950362884863918092) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 1071964474192019524) (lf 3424567) (lf 3424567))) (node (node (lf 13892706439) (lf 9371846792941266337816) (lf 13892706439) (lf 13892706439)) (node (lf 69823216672815) (lf 954876376337989676) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577781927) (lf 6051162634893771505672) (lf 16577781927) (lf 16577781927)) (node (lf 3178869) (lf 8560172059089269456956) (lf 3178869) (lf 3178869))) (node (node (lf 14563942553) (lf 100059853537308) (lf 14563942553) (lf 14563942553)) (node (lf 59928820162629) (lf 954873077803057204) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662549) (lf 1062937482385784844) (lf 16443662549) (lf 16443662549)) (lf 139651063988252)) (node (node (lf 57727112241161) (lf 86866519293982) (lf 57727112241161) (lf 57727112241161)) (node (lf 2023641) (lf 9150593969139103825978) (lf 2023641) (lf 2023641)) (node (lf 3162371) (lf 1062937482922655764) (lf 3162371) (lf 3162371)) (lf 123156241842228))) (node (node (node (lf 11074117765) (lf 711652307498156056) (lf 11074117765) (lf 11074117765)) (node (lf 1531963) (lf 1144037459110920232) (lf 1531963) (lf 1531963)) (node (lf 827427) (lf 1062965520469164052) (lf 827427) (lf 827427)) (node (lf 3293509) (lf 8560054952304818077732) (lf 3293509) (lf 3293509))) (node (node (lf 3422724115) (lf 819741997224149020) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 100059853537326) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 855771899257929736) (lf 7449976939) (lf 7449976939)) (lf 878288798956634136)) (node (node (lf 10478164980977407000588) (lf 123151745286172) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8191291231262545068174) (lf 1144037459110920244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783975) (lf 8560054939110678544396) (lf 17114783975) (lf 17114783975)) (lf 1116999920575774750)) (node (node (lf 59927477723179) (lf 9150422816960100646942) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510288969) (lf 1117005965339246656) (lf 6510288969) (lf 6510288969)) (node (lf 3211535) (lf 765702107344224292) (lf 3211535) (lf 3211535)) (lf 102265520652346))) (node (node (node (lf 40134926082057) (lf 954846689523761176) (lf 40134926082057) (lf 40134926082057)) (node (lf 9224218816401005428890) (lf 123151745187884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1597603) (lf 129756533358700) (lf 1597603) (lf 1597603)) (node (lf 3211601) (lf 8707800041680603316260) (lf 3211601) (lf 3211601))) (node (node (lf 117108257235077) (lf 113254932480028) (lf 117108257235077) (lf 117108257235077)) (node (lf 98531217785703672605851654) (lf 136347495432238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639370194458083372) (lf 7231889363602151653384) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 1008895936929988632)) (node (node (lf 8191210140077751713934) (lf 1117009263874179100) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1712335) (lf 954863182198439990) (lf 1712335) (lf 1712335)) (node (lf 2056435) (lf 738678309348737038) (lf 2056435) (lf 2056435)) (lf 13086605356)) (node (node (lf 11142328850567594852390) (lf 7822347315643144585246) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 761931) (lf 9150593976835685220424) (lf 761931) (lf 761931)) (node (lf 3522845) (lf 1062940782262845478) (lf 3522845) (lf 3522845)) (lf 10939367488))) (node (node (node (lf 11476787339) (lf 9371765728147973521432) (lf 11476787339) (lf 11476787339)) (node (lf 35738356244527) (lf 5100797996) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906676933) (lf 950363986388828202) (lf 15906676933) (lf 15906676933)) (node (lf 3440993) (lf 8781532975879558823974) (lf 3440993) (lf 3440993))) (node (node (lf 10671546503) (lf 4295344156) (lf 10671546503) (lf 10671546503)) (node (lf 128106595147973) (lf 100059853537332) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958121) (lf 720654015100207116) (lf 1958121) (lf 1958121)) (lf 107214866432028)) (node (node (lf 88255274414891845003001860) (lf 954849988058644510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 134704738771141) (lf 954865381221597242) (lf 134704738771141) (lf 134704738771141)) (node (lf 137455329837244) (lf 6936741461720796839950) (lf 137455329837244) (lf 137455329837244)) (lf 10939269166)) (node (node (lf 64325524299827) (lf 116553870049320) (lf 64325524299827) (lf 64325524299827)) (node (lf 2056403) (lf 9150593983432754987092) (lf 2056403) (lf 2056403)) (node (lf 3244331) (lf 1044932980823097394) (lf 3244331) (lf 3244331)) (lf 1144024269602144328))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299813) (lf 123151745138728) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956932425629850) (lf 116009215262728) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457327) (lf 882808891795603516) (lf 3457327) (lf 3457327))) (node (node (lf 9887797112474035109892) (lf 8264979098121896673304) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 69823350956087) (lf 139646432968748) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 1062972119015325738) (lf 1892455) (lf 1892455)) (node (lf 3309923) (lf 8560136020396645777450) (lf 3309923) (lf 3309923))) (node (node (lf 10330573011789929414664) (lf 136347495284764) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8560262142083443769540) (lf 954865381221548084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130857723298000) (lf 6936642381429482881036) (lf 130857723298000) (lf 130857723298000)) (lf 10939367452)) (node (node (lf 125355399856260) (lf 837756396002197534) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002017000365523092) (lf 9371846811632964010042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523735103) (lf 8707709957593427836942) (lf 8523735103) (lf 8523735103)) (lf 123156241842222))) (node (node (node (lf 872488965) (lf 1144037461594194016) (lf 872488965) (lf 872488965)) (node (lf 12819292311) (lf 139646432968744) (lf 12819292311) (lf 12819292311)) (node (lf 2089183) (lf 950373879980359692) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 1062977066146562152) (lf 3350935) (lf 3350935))) (node (node (lf 1171593) (lf 9150512885654113337368) (lf 1171593) (lf 1171593)) (node (lf 140200551866527) (lf 1117009263874179116) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282196222757368004680) (lf 720654014831771656) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3449251) (lf 8781587031169715273788) (lf 3449251) (lf 3449251))) (node (node (lf 1946378259) (lf 1008906378532012060) (lf 1946378259) (lf 1946378259)) (node (lf 100344237589254090412032012) (lf 123151745384500) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117027414004498644) (lf 6936714439023520940044) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 878304192522305566)) (node (node (lf 90068884532267570048622626) (lf 1144001175226843166) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 2023647) (lf 954873077803057216) (lf 2023647) (lf 2023647)) (node (lf 3326211) (lf 6936714443421567451156) (lf 3326211) (lf 3326211)) (lf 139651063988276))) (node (node (node (lf 1105927) (lf 9150296712871999160344) (lf 1105927) (lf 1105927)) (node (lf 105016045559979) (lf 4295344172) (lf 105016045559979) (lf 105016045559979)) (node (lf 1925349) (lf 116009618112550) (lf 1925349) (lf 1925349)) (node (lf 3539273) (lf 7010609514903689986084) (lf 3539273) (lf 3539273))) (node (node (lf 7748434236364146507923) (lf 1008893184392282140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412128261) (lf 900822184887795758) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726059) (lf 6272631650169745866760) (lf 15906726059) (lf 15906726059)) (lf 878301993096364056)) (node (node (lf 1302559) (lf 1008916274136809500) (lf 1302559) (lf 1302559)) (node (lf 44535523156041) (lf 9371783759039157452854) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121131113) (lf 7674692288364302270476) (lf 8121131113) (lf 8121131113)) (lf 10939121704)) (node (node (lf 59927477723149) (lf 954849988058808350) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120901657) (lf 1117015860944044096) (lf 8120901657) (lf 8120901657)) (node (lf 3375385) (lf 936838893184614436) (lf 3375385) (lf 3375385)) (lf 107214866579514))) (node (node (node (lf 110511187370119) (lf 954846689523777560) (lf 110511187370119) (lf 110511187370119)) (node (lf 35738222026781) (lf 1116992771199516716) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 950352990869733412) (lf 7047258181) (lf 7047258181)) (node (lf 3473749) (lf 8560054953404329705510) (lf 3473749) (lf 3473749))) (node (node (lf 116558232961156) (lf 3087368220) (lf 116558232961156) (lf 116558232961156)) (node (lf 13893165191) (lf 1144024264971190318) (lf 13893165191) (lf 13893165191)) (node (lf 69826438094895) (lf 7674692286165279014920) (lf 69826438094895) (lf 69826438094895)) (lf 89620801110044)) (node (node (lf 123156108132504) (lf 86864371712030) (lf 123156108132504) (lf 123156108132504)) (node (lf 696403) (lf 8265069186607118663734) (lf 696403) (lf 696403)) (node (lf 17114816699) (lf 882793497424855054) (lf 17114816699) (lf 17114816699)) (lf 102265520603180)) (node (node (lf 92484965266054652776169490) (lf 9150593953745941037086) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 614427) (lf 1117009263874179148) (lf 614427) (lf 614427)) (node (lf 3490079) (lf 855777398426681386) (lf 3490079) (lf 3490079)) (lf 123156241842240)))) (node (node (node (node (lf 1335429) (lf 954876383787122766) (lf 1335429) (lf 1335429)) (node (lf 11363716799950764670996) (lf 5100699688) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 6241820749) (lf 950340894631034892) (lf 6241820749) (lf 6241820749)) (node (lf 3309875) (lf 1071960076145508412) (lf 3309875) (lf 3309875))) (node (node (lf 1171471) (lf 83567984508952) (lf 1171471) (lf 1171471)) (node (lf 34638576148527) (lf 1008916274136809516) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449927719) (lf 1062972120223285308) (lf 7449927719) (lf 7449927719)) (node (lf 3342697) (lf 8707800044979138199594) (lf 3342697) (lf 3342697))) (node (node (lf 10268893333) (lf 4295393308) (lf 10268893333) (lf 10268893333)) (node (lf 8560262142083443769480) (lf 5100798004) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846315699) (lf 747685508469276684) (lf 16846315699) (lf 16846315699)) (lf 116559171977244)) (node (node (lf 100066766635142) (lf 1008893184392413214) (lf 100066766635142) (lf 100066766635142)) (node (lf 679959) (lf 1144016568389828666) (lf 679959) (lf 679959)) (node (lf 1148555359906676926) (lf 747685509006147604) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 139648916504622))) (node (node (node (lf 1409392645) (lf 83565836730392) (lf 1409392645) (lf 1409392645)) (node (lf 16711606425) (lf 1117002666804314152) (lf 16711606425) (lf 16711606425)) (node (lf 123709622460577) (lf 1071972719187050508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506497) (lf 6936723459416915230756) (lf 3506497) (lf 3506497))) (node (node (lf 1155209) (lf 9150593950447406153752) (lf 1155209) (lf 1155209)) (node (lf 1144019321196298398) (lf 1144050653250650156) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13282196222757233557544) (lf 8781289765007005958152) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3416479) (lf 9003074060844199149628) (lf 3416479) (lf 3416479))) (node (node (lf 10671579283) (lf 1008908577555300380) (lf 10671579283) (lf 10671579283)) (node (lf 61028331806735) (lf 1008919572671742004) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523800631) (lf 8707601870102859120652) (lf 8523800631) (lf 8523800631)) (lf 107212987531294)) (node (node (lf 128655344099490) (lf 8264961087021922041886) (lf 128655344099490) (lf 128655344099490)) (node (lf 2023575) (lf 113254932774976) (lf 2023575) (lf 2023575)) (node (lf 3227913) (lf 6936777493816350752788) (lf 3227913) (lf 3227913)) (lf 927848737836482614))) (node (node (node (lf 4765048839) (lf 1008889885857480728) (lf 4765048839) (lf 4765048839)) (node (lf 103916399583387) (lf 116553870065708) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 116010423418930) (lf 1925351) (lf 1925351)) (node (lf 3457357) (lf 8707709969688055742500) (lf 3457357) (lf 3457357))) (node (node (lf 29139004497941) (lf 3087335452) (lf 29139004497941) (lf 29139004497941)) (node (lf 1026937276696404162) (lf 1116994970222805038) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846250155) (lf 8781388844198808289288) (lf 16846250155) (lf 16846250155)) (lf 83567380529176)) (node (node (lf 10551960982613777399822) (lf 123151745384476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1513254010252525640) (lf 954863182198341686) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16712114409) (lf 8707718963693170966540) (lf 16712114409) (lf 16712114409)) (lf 123156241842216)) (node (node (lf 61026049810471) (lf 7822320294045380313118) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564368537) (lf 1008916274136842312) (lf 14564368537) (lf 14564368537)) (node (lf 3490073) (lf 1098968479770247204) (lf 3490073) (lf 3490073)) (lf 1008908582051905594))) (node (node (node (lf 900803497552822404) (lf 900803493190074392) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35738221977645) (lf 102259682132012) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 950363985986175012) (lf 7315693605) (lf 7315693605)) (node (lf 3539287) (lf 8707709970787567370278) (lf 3539287) (lf 3539287))) (node (node (lf 3691192343) (lf 109955994976284) (lf 3691192343) (lf 3691192343)) (node (lf 57729796874309) (lf 1144027563506122798) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 9002857859474782650376) (lf 17114718439) (lf 17114718439)) (lf 13086588956)) (node (node (lf 417827) (lf 1144001175226744862) (lf 417827) (lf 417827)) (node (lf 1728659) (lf 9371900852629469298742) (lf 1728659) (lf 1728659)) (node (lf 16846266557) (lf 6125057700878335901710) (lf 16846266557) (lf 16846266557)) (lf 116559171977260)) (node (node (lf 133603213631667) (lf 3490021416) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810643) (lf 1144050653250650188) (lf 1810643) (lf 1810643)) (node (lf 3260709) (lf 1062942981286101034) (lf 3260709) (lf 3260709)) (lf 139648916504640)))) (node (node (node (node (lf 1335431) (lf 1117005970372755534) (lf 1335431) (lf 1335431)) (node (lf 11437512784544503578662) (lf 1144014369366392872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843421) (lf 950350790235832332) (lf 1843421) (lf 1843421)) (node (lf 3522869) (lf 1062953976402378814) (lf 3522869) (lf 3522869))) (node (node (lf 10671480971) (lf 1116976278525181976) (lf 10671480971) (lf 10671480971)) (node (lf 69823216705583) (lf 123151745384492) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638257863) (lf 1062965524495695952) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 8560145037491505184828) (lf 3285391) (lf 3285391))) (node (node (lf 10268876937) (lf 123151745187868) (lf 10268876937) (lf 10268876937)) (node (lf 13893197963) (lf 136347495432244) (lf 13893197963) (lf 13893197963)) (node (lf 13724918087124272316468) (lf 855771899526365196) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 136350381572124)) (node (node (lf 1035927981061849222) (lf 837756396002246686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1777875) (lf 8265096210403906191418) (lf 1777875) (lf 1777875)) (node (lf 8523817025) (lf 855771900063236116) (lf 8523817025) (lf 8523817025)) (lf 113262784528436))) (node (node (node (lf 11074084997) (lf 1116976278524887064) (lf 11074084997) (lf 11074084997)) (node (lf 16644489368) (lf 1008922871206674472) (lf 16644489368) (lf 16644489368)) (node (lf 1013431976714698912) (lf 950349691261059092) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195205) (lf 6936741473815424745508) (lf 3195205) (lf 3195205))) (node (node (lf 1712265) (lf 86864371630108) (lf 1712265) (lf 1712265)) (node (lf 175926223028284) (lf 136347495333934) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241481) (lf 765699906710355976) (lf 15638241481) (lf 15638241481)) (lf 3473791)) (node (node (lf 837756402512576650) (lf 5100797980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100949364644900102929432590) (lf 1117009263874179124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130743) (lf 6936741460621285212172) (lf 16712130743) (lf 16712130743)) (lf 1008895937332641822)) (node (node (lf 24741897609229) (lf 7379535385880762466334) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973385289) (lf 139646433067072) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301)) (lf 1116999922186387510))) (node (node (node (lf 13356032135) (lf 837753097467297816) (lf 13356032135) (lf 13356032135)) (node (lf 9224227824150620029098) (lf 4295393324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 122608298491966) (lf 1925283) (lf 1925283)) (node (lf 3457359) (lf 8560145024297365651492) (lf 3457359) (lf 3457359))) (node (node (lf 46732801187861) (lf 4295295004) (lf 46732801187861) (lf 46732801187861)) (node (lf 1026937276495052932) (lf 113254932676654) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639370194860933196) (lf 8781397851398063046664) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 927848735823216664)) (node (node (lf 8191210140627843104918) (lf 1117005965339246620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027448521) (lf 7822320307239519846454) (lf 14027448521) (lf 14027448521)) (node (lf 2056315) (lf 8781713105571002810380) (lf 2056315) (lf 2056315)) (lf 139648916504616)) (node (node (lf 61026049777679) (lf 1008893184392658974) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711885001) (lf 9371873840927309676616) (lf 16711885001) (lf 16711885001)) (node (lf 3440925) (lf 855775199403425830) (lf 3440925) (lf 3440925)) (lf 1144021520219095098))) (node (node (node (lf 10403029131) (lf 1116976278525083672) (lf 10403029131) (lf 10403029131)) (node (lf 1548474) (lf 1116994970222805036) (lf 1548474) (lf 1548474)) (node (lf 16443580645) (lf 950357389318963242) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 8707718977986822127654) (lf 3318163) (lf 3318163))) (node (node (lf 10268893319) (lf 136347495268380) (lf 10268893319) (lf 10268893319)) (node (lf 99135754527527676485877828) (lf 1117015860944044078) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960233) (lf 8560172030501967134728) (lf 16040960233) (lf 16040960233)) (lf 100066497314844)) (node (node (lf 1466531) (lf 900806791724892190) (lf 1466531) (lf 1466531)) (node (lf 102762089264516544363790356) (lf 900822184887844922) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15906611389) (lf 6936723447322287325198) (lf 15906611389) (lf 15906611389)) (lf 139648916504620)) (node (node (lf 1089973376418857106) (lf 109955994976296) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827027) (lf 9150593980134220103758) (lf 1827027) (lf 1827027)) (node (lf 3326247) (lf 855781796473192498) (lf 3326247) (lf 3326247)) (lf 954873085252239432)))) (node (node (node (node (lf 1597579) (lf 1117009268907638868) (lf 1597579) (lf 1597579)) (node (lf 12819292339) (lf 113254932676648) (lf 12819292339) (lf 12819292339)) (node (lf 1040479) (lf 1004406080392364044) (lf 1040479) (lf 1040479)) (node (lf 3506487) (lf 1098986071956291652) (lf 3506487) (lf 3506487))) (node (node (lf 13892837519) (lf 954846689524023320) (lf 13892837519) (lf 13892837519)) (node (lf 69823216672799) (lf 1008919572671741996) (lf 69823216672799) (lf 69823216672799)) (node (lf 15503777959) (lf 6272523563778688778248) (lf 15503777959) (lf 15503777959)) (node (lf 3277173) (lf 8707746011679214305340) (lf 3277173) (lf 3277173))) (node (node (lf 14563877001) (lf 900819985864507420) (lf 14563877001) (lf 14563877001)) (node (lf 44535388872717) (lf 1008916274136809524) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712114405) (lf 1071944681640542220) (lf 16712114405) (lf 16712114405)) (lf 89620801224734)) (node (node (lf 57727112224777) (lf 927828389891833886) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777815) (lf 9371954898024021098554) (lf 1777815) (lf 1777815)) (node (lf 3195139) (lf 1071944682177413140) (lf 3195139) (lf 3195139)) (lf 123158389325876))) (node (node (node (lf 13221601413) (lf 6862900447727854010392) (lf 13221601413) (lf 13221601413)) (node (lf 34638576115755) (lf 1144050653250650152) (lf 34638576115755) (lf 34638576115755)) (node (lf 942183) (lf 90170691575844) (lf 942183) (lf 942183)) (node (lf 3342663) (lf 8707628904894762926116) (lf 3342663) (lf 3342663))) (node (node (lf 10134659219) (lf 86865713807388) (lf 10134659219) (lf 10134659219)) (node (lf 1630403) (lf 1008906378532012078) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 936836692550746120) (lf 7315742763) (lf 7315742763)) (lf 89620398571544)) (node (node (lf 10478164998020038606868) (lf 136347495432220) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8781650092566125297806) (lf 1144050653250650164) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783927) (lf 8707628891700623392780) (lf 17114783927) (lf 17114783927)) (lf 1144003926154002462)) (node (node (lf 59926403964941) (lf 9371783745845017919518) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120967257) (lf 1144027563506122816) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 801730904363253796) (lf 3293455) (lf 3293455)) (lf 107214866481210))) (node (node (node (lf 9740061028098481635332) (lf 1008889885857513496) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9224227823600260169882) (lf 136347495333932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 129757338665068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244369) (lf 8707908128071660404772) (lf 3244369) (lf 3244369))) (node (node (lf 83572884127876) (lf 116553870016540) (lf 83572884127876) (lf 83572884127876)) (node (lf 13893181639) (lf 139646432968750) (lf 13893181639) (lf 13893181639)) (node (lf 1941739) (lf 8707628889501600137224) (lf 1941739) (lf 1941739)) (lf 1008913529116033048)) (node (node (lf 10805829785) (lf 1144030862041055260) (lf 10805829785) (lf 10805829785)) (node (lf 15101206729) (lf 1008906378532192310) (lf 15101206729) (lf 15101206729)) (node (lf 2056427) (lf 765699907113009166) (lf 2056427) (lf 2056427)) (lf 10939170860)) (node (node (lf 11142328850567594819598) (lf 9150512888952648220702) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1007709) (lf 9371954905720602493000) (lf 1007709) (lf 1007709)) (node (lf 3359007) (lf 1071947981517602854) (lf 3359007) (lf 3359007)) (lf 13086851136))) (node (node (node (lf 11476885643) (lf 837753097870065688) (lf 11476885643) (lf 11476885643)) (node (lf 35738356244511) (lf 113254932676652) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906676901) (lf 950367284923760682) (lf 15906676901) (lf 15906676901)) (node (lf 3473761) (lf 8781695105466144456742) (lf 3473761) (lf 3473761))) (node (node (lf 12282224791) (lf 5100650524) (lf 12282224791) (lf 12282224791)) (node (lf 128106595147913) (lf 1008906378532012084) (lf 128106595147913) (lf 128106595147913)) (node (lf 1958097) (lf 6936615359831718608908) (lf 1958097) (lf 1958097)) (lf 10939269148)) (node (node (lf 88255274414894044026257412) (lf 1008893184392396830) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 134704470204565) (lf 1008908577555349562) (lf 134704470204565) (lf 134704470204565)) (node (lf 137454792966332) (lf 8560054940210190172174) (lf 137454792966332) (lf 137454792966332)) (lf 13086752814)) (node (node (lf 29140480991253) (lf 123151745122344) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728667) (lf 9371954912317672259668) (lf 1728667) (lf 1728667)) (node (lf 3309867) (lf 1062947379332612146) (lf 3309867) (lf 3309867)) (lf 113262784528460))))) (node (node (node (node (node (lf 1106053) (lf 136352529055820) (lf 1106053) (lf 1106053)) (node (lf 64325524299797) (lf 139646432821288) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510321749) (lf 950352988990685192) (lf 6510321749) (lf 6510321749)) (node (lf 3522863) (lf 936852087324147772) (lf 3522863) (lf 3522863))) (node (node (lf 9887797121270128132100) (lf 9150422813661565763608) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35738356146207) (lf 109956263641132) (lf 35738356146207) (lf 35738356146207)) (node (lf 7449944167) (lf 1071972721200316458) (lf 7449944167) (lf 7449944167)) (node (lf 3228009) (lf 8707709972986590625834) (lf 3228009) (lf 3228009))) (node (node (lf 1261056275853262868) (lf 139646432821276) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 7969930299079227113608) (lf 1116994970222805044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771)) (lf 13086851100)) (node (node (lf 30239724216359) (lf 86865713938462) (lf 30239724216359) (lf 30239724216359)) (node (lf 729159) (lf 954865381221695546) (lf 729159) (lf 729159)) (node (lf 115457101795695841518534718) (lf 8781496933888400261134) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 123158389325870))) (node (node (node (lf 1409359877) (lf 1144037463741677664) (lf 1409359877) (lf 1409359877)) (node (lf 12282290327) (lf 109956263641128) (lf 12282290327) (lf 12282290327)) (node (lf 1826975) (lf 1044951121422778380) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 1071986464424575084) (lf 3375425) (lf 3375425))) (node (node (lf 1319055) (lf 8265096191712208519192) (lf 1319055) (lf 1319055)) (node (lf 140200551833759) (lf 1144030862041055276) (lf 140200551833759) (lf 140200551833759)) (node (lf 13282196222757368004648) (lf 6272532570977943535624) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506553) (lf 8707908141265799938108) (lf 3506553) (lf 3506553))) (node (node (lf 1946378251) (lf 1116992771199516700) (lf 1946378251) (lf 1946378251)) (node (lf 100344827885064449117683724) (lf 136347495530548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023543) (lf 7010501415318493364236) (lf 2023543) (lf 2023543)) (lf 89620801388574)) (node (node (lf 90068884478223274941366282) (lf 6863008537417445982238) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1826967) (lf 1008916274136809536) (lf 1826967) (lf 1826967)) (node (lf 3350935) (lf 7010501419716539875348) (lf 3350935) (lf 3350935)) (lf 878304194132918326))) (node (node (node (lf 1006706695) (lf 9371657641756916432920) (lf 1006706695) (lf 1006706695)) (node (lf 105016045559963) (lf 109955994992684) (lf 105016045559963) (lf 105016045559963)) (node (lf 1990885) (lf 122606687879206) (lf 1990885) (lf 1990885)) (node (lf 3375437) (lf 7231970443788607258660) (lf 3375437) (lf 3375437))) (node (node (lf 1220629) (lf 1116979577059786780) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 102259682132014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846282987) (lf 6936714436824497684488) (lf 16846282987) (lf 16846282987)) (lf 878304192119652376)) (node (node (lf 34636696838159) (lf 1117002666804314140) (lf 34636696838159) (lf 34636696838159)) (node (lf 53331750412365) (lf 900819985864589366) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496543863466164312) (lf 8560136003903971360780) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 10939269160)) (node (node (lf 11068532865973856010252) (lf 1008893184392560670) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15101272277) (lf 1144037459110920256) (lf 15101272277) (lf 15101272277)) (node (lf 3408153) (lf 1044925284241702948) (lf 3408153) (lf 3408153)) (lf 927848738104918074))) (node (node (node (lf 10268778629) (lf 1116976278525034520) (lf 10268778629) (lf 10268778629)) (node (lf 33539064504365) (lf 1144014369366392876) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258149) (lf 1004396186398179364) (lf 7047258149) (lf 7047258149)) (node (lf 3490133) (lf 7231970444888118886438) (lf 3490133) (lf 3490133))) (node (node (lf 116558434312324) (lf 3490021404) (lf 116558434312324) (lf 116558434312324)) (node (lf 8486430125394151096454) (lf 116553870311470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503516619794991923246) (lf 8560136001704948105224) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 107212987154460)) (node (node (lf 303139) (lf 837756396002148382) (lf 303139) (lf 303139)) (node (lf 1745107) (lf 9150512902146787754038) (lf 1745107) (lf 1745107)) (node (lf 16846315707) (lf 936836692953399310) (lf 16846315707) (lf 16846315707)) (lf 107214866432044)) (node (node (lf 92487031301390908245950482) (lf 9371954882630858309662) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1007643) (lf 1144030862041055308) (lf 1007643) (lf 1007643)) (node (lf 3522847) (lf 882798996190953514) (lf 3522847) (lf 3522847)) (lf 123158389325888)))) (node (node (node (node (lf 1597573) (lf 1008919577168183374) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 123151745187880) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 116009215295500) (lf 6241820701) (lf 6241820701)) (node (lf 3326259) (lf 1098981673909780540) (lf 3326259) (lf 3326259))) (node (node (lf 43433863667727) (lf 927825091357048856) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638576148511) (lf 1117002666804314156) (lf 34638576148511) (lf 34638576148511)) (node (lf 6912794663) (lf 1062972120357503038) (lf 6912794663) (lf 6912794663)) (node (lf 3244397) (lf 8707908131370195288106) (lf 3244397) (lf 3244397))) (node (node (lf 10805780631) (lf 109955995041820) (lf 10805780631) (lf 10805780631)) (node (lf 8560262142083443753096) (lf 113254932676660) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224480056519836713138) (lf 765699906978791436) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 116561319460892)) (node (node (lf 126456052375714) (lf 1116979577059917854) (lf 126456052375714) (lf 126456052375714)) (node (lf 581655) (lf 7822347331036307374138) (lf 581655) (lf 581655)) (node (lf 1148553160883421374) (lf 765699907515662356) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 139651063988270))) (node (node (node (lf 4630618117) (lf 83566373601304) (lf 4630618117) (lf 4630618117)) (node (lf 1491096) (lf 1144024264971190312) (lf 1491096) (lf 1491096)) (node (lf 1013431976714764496) (lf 122606285078542) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522881) (lf 7010510435711887654948) (lf 3522881) (lf 3522881))) (node (node (lf 1319053) (lf 9371954879332323426328) (lf 1319053) (lf 1319053)) (node (lf 139650796044446) (lf 4295393326) (lf 139650796044446) (lf 139650796044446)) (node (lf 16712016103) (lf 720657313366704136) (lf 16712016103) (lf 16712016103)) (lf 3359103)) (node (node (lf 10671579275) (lf 1116994970222805020) (lf 10671579275) (lf 10671579275)) (node (lf 100949364644900102929465414) (lf 1117005965339246644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130803) (lf 8781388846397831544844) (lf 16712130803) (lf 16712130803)) (lf 927848736225869854)) (node (node (lf 128654337392778) (lf 9150404802561591132190) (lf 128654337392778) (lf 128654337392778)) (node (lf 9076798002143725928598) (lf 116553870311488) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293449) (lf 9002812830075578630164) (lf 3293449) (lf 3293449)) (lf 954863187500105782))) (node (node (node (lf 11208302727) (lf 83565971079192) (lf 11208302727) (lf 11208302727)) (node (lf 138001394393259) (lf 123151745138732) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 122607493185586) (lf 1892547) (lf 1892547)) (node (lf 3359055) (lf 8781496945983028166692) (lf 3359055) (lf 3359055))) (node (node (lf 46731190542357) (lf 3489988636) (lf 46731190542357) (lf 46731190542357)) (node (lf 954873085387358340) (lf 1144016568389681198) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15772246187) (lf 6936723444023752441864) (lf 15772246187) (lf 15772246187)) (lf 107212584779800)) (node (node (lf 10551960982613777367054) (lf 136347495530524) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1513262256791060552) (lf 1008906378532094006) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16712114393) (lf 7674728317161321299980) (lf 16712114393) (lf 16712114393)) (lf 123158389325864)) (node (node (lf 34637770743823) (lf 9150485867354883948574) (lf 34637770743823) (lf 34637770743823)) (node (lf 15101272265) (lf 1144024264971223112) (lf 15101272265) (lf 15101272265)) (node (lf 3522841) (lf 765703206855852070) (lf 3522841) (lf 3522841)) (lf 1008913531397734458))) (node (node (node (lf 1138699) (lf 83567984410648) (lf 1138699) (lf 1138699)) (node (lf 35738221977629) (lf 927843783054671916) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 1004407181514620964) (lf 7852564549) (lf 7852564549)) (node (lf 3359067) (lf 8781496947082539794470) (lf 3359067) (lf 3359067))) (node (node (lf 3691241495) (lf 5100634140) (lf 3691241495) (lf 3691241495)) (node (lf 44535120437257) (lf 1008922871206674478) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 8560145008904202862600) (lf 16040911055) (lf 16040911055)) (lf 13086605340)) (node (node (lf 1351843) (lf 86864505962526) (lf 1351843) (lf 1351843)) (node (lf 1744981) (lf 9150593966940080570422) (lf 1744981) (lf 1744981)) (node (lf 16443613405) (lf 6272631653468280750094) (lf 16443613405) (lf 16443613405)) (lf 116561319460908)) (node (node (lf 837769598262853778) (lf 100059182366760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810635) (lf 8265096221399022469198) (lf 1810635) (lf 1810635)) (node (lf 3309861) (lf 1071950180540858410) (lf 3309861) (lf 3309861)) (lf 139651063988288)))) (node (node (node (node (lf 1597575) (lf 1144027568137027662) (lf 1597575) (lf 1597575)) (node (lf 11437512784544503578646) (lf 102258876825640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810645) (lf 950352989259120652) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 1098982773421408318) (lf 3359031) (lf 3359031))) (node (node (lf 13892706443) (lf 7822320290746845429784) (lf 13892706443) (lf 13892706443)) (node (lf 69823216705567) (lf 136347495530540) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257831) (lf 5460866824533992112136) (lf 15638257831) (lf 15638257831)) (node (lf 3342703) (lf 8707718990081450033212) (lf 3342703) (lf 3342703))) (node (node (lf 14563877013) (lf 136347495333916) (lf 14563877013) (lf 14563877013)) (node (lf 1053955576127045770) (lf 139646432968756) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724904574675183108148) (lf 882793497290637324) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 136352529055772)) (node (node (lf 22542605918217) (lf 86865713987614) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827033) (lf 9150539925943575281722) (lf 1827033) (lf 1827033)) (node (lf 8523620417) (lf 882793497827508244) (lf 8523620417) (lf 8523620417)) (lf 116559171977268))) (node (node (node (lf 13221568645) (lf 1143997876691763224) (lf 13221568645) (lf 13221568645)) (node (lf 16644489368) (lf 1144030862041055272) (lf 16644489368) (lf 16644489368)) (node (lf 1013431976446263456) (lf 1004392886789505044) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227973) (lf 7010528450110397169700) (lf 3227973) (lf 3227973))) (node (node (lf 1712289) (lf 86864505847836) (lf 1712289) (lf 1712289)) (node (lf 565315) (lf 139646432870446) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 801728703729385480) (lf 16712016073) (lf 16712016073)) (lf 89620398440472)) (node (node (lf 33537050976269) (lf 113254932676636) (lf 33537050976269) (lf 33537050976269)) (node (lf 100949364644899552838074382) (lf 1144030862041055284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114783987) (lf 7010528436916257636364) (lf 17114783987) (lf 17114783987)) (lf 1008913529518686238)) (node (node (lf 59926403964965) (lf 7822257243650597011486) (lf 59926403964965) (lf 59926403964965)) (node (lf 8120901717) (lf 954876376337989696) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 8781532965983954173972) (lf 3293453) (lf 3293453)) (lf 1144014371850010678))) (node (node (node (lf 7305658333200028598407) (lf 83567179038744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9224227824150620029082) (lf 109955995041836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 116011631378500) (lf 1990851) (lf 1990851)) (node (lf 3490127) (lf 8707718976887310499876) (lf 3490127) (lf 3490127))) (node (node (lf 83418980840614172431630340) (lf 109955994943516) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1630279) (lf 116553870213166) (lf 1630279) (lf 1630279)) (node (lf 1639370194860933164) (lf 6936741458422261956616) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 954852741401444376)) (node (node (lf 8191210140627843104910) (lf 1144027563506122780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15101206735) (lf 8265042165009354391606) (lf 15101206735) (lf 15101206735)) (node (lf 8523833403) (lf 720657313769357326) (lf 8523833403) (lf 8523833403)) (lf 139651063988264)) (node (node (lf 61027123585039) (lf 1116979577060163614) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564270233) (lf 8265096218100487585864) (lf 14564270233) (lf 14564270233)) (node (lf 3473693) (lf 882796797167697958) (lf 3473693) (lf 3473693)) (lf 109962102112320))) (node (node (node (lf 11476770955) (lf 1143997876691959832) (lf 11476770955) (lf 11476770955)) (node (lf 1564735) (lf 1144016568389681196) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 950362886877184042) (lf 15638241477) (lf 15638241477)) (node (lf 3375457) (lf 7674728331454972461094) (lf 3375457) (lf 3375457))) (node (node (lf 12282175639) (lf 139646432804892) (lf 12282175639) (lf 12282175639)) (node (lf 99135164195684672269221896) (lf 1144037459110920238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960209) (lf 8707745983091911983112) (lf 16040960209) (lf 16040960209)) (lf 107214597963804)) (node (node (lf 1351717) (lf 86866519228446) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400632852) (lf 102259682181178) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 137455329968348) (lf 8560036925811680657422) (lf 137455329968348) (lf 137455329968348)) (lf 107214597963822)) (node (node (lf 33538661834789) (lf 5100634152) (lf 33538661834789) (lf 33538661834789)) (node (lf 2056415) (lf 9371954909019137376334) (lf 2056415) (lf 2056415)) (node (lf 3162411) (lf 882803394237464626) (lf 3162411) (lf 3162411)) (lf 1008916280780783688)))) (node (node (node (node (lf 1335443) (lf 1144030866671910996) (lf 1335443) (lf 1335443)) (node (lf 12282388647) (lf 116553870213160) (lf 12282388647) (lf 12282388647)) (node (lf 778271) (lf 950363984375562252) (lf 778271) (lf 778271)) (node (lf 3359035) (lf 1062963872007028816) (lf 3359035) (lf 3359035))) (node (node (lf 927828394254614662) (lf 1116976278525280280) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823216607263) (lf 1117005965339246636) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266164902) (lf 6936606350433440595976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342709) (lf 8781532987974186729532) (lf 3342709) (lf 3342709))) (node (node (lf 7969714099905612644488) (lf 100060658843676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 59928820162573) (lf 1117002666804314164) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712114389) (lf 1098966279404814348) (lf 16712114389) (lf 16712114389)) (lf 107212987269150)) (node (node (lf 1400875) (lf 954849988058710046) (lf 1400875) (lf 1400875)) (node (lf 1728711) (lf 9372062984415078187066) (lf 1728711) (lf 1728711)) (node (lf 3227907) (lf 1098966279941685268) (lf 3227907) (lf 3227907)) (lf 136350381572148))) (node (node (node (lf 11074183301) (lf 711652308303462424) (lf 11074183301) (lf 11074183301)) (node (lf 94905178124558541550665754) (lf 3490037804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942147) (lf 116009483894820) (lf 942147) (lf 942147)) (node (lf 3375433) (lf 8781415881189735350308) (lf 3375433) (lf 3375433))) (node (node (lf 12013707411) (lf 900806791724777500) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 1116992771199516718) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 1062937482117349384) (lf 7449960491) (lf 7449960491)) (lf 107212584632344)) (node (node (lf 10478164998020038606860) (lf 139646432968732) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8781650092566125265038) (lf 837769590544482358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781943) (lf 8781415867995595816972) (lf 16577781943) (lf 16577781943)) (lf 1144021518340046878)) (node (node (lf 33538124849165) (lf 900806791725056030) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510288921) (lf 1008922871206674496) (lf 6510288921) (lf 6510288921)) (node (lf 3326223) (lf 846766900637040676) (lf 3326223) (lf 3326223)) (lf 900822190994817082))) (node (node (node (lf 9740205143286557491204) (lf 1116976278525018136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1548349) (lf 139646432870444) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 130856850292846) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 8781695104366632828964) (lf 3375445) (lf 3375445))) (node (node (lf 954846693886673028) (lf 123151745089564) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15503794375) (lf 109956263641134) (lf 15503794375) (lf 15503794375)) (node (lf 1941733) (lf 8781415865796572561416) (lf 1941733) (lf 1941733)) (lf 1116982327987077144)) (node (node (lf 123705863954585) (lf 1117015860944044060) (lf 123705863954585) (lf 123705863954585)) (node (lf 15101206729) (lf 1116992771199696950) (lf 15101206729) (lf 15101206729)) (node (lf 2056379) (lf 801728704132038670) (lf 2056379) (lf 2056379)) (lf 13086654508)) (node (node (lf 91277957943849737030778894) (lf 8265096195010743402526) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 761883) (lf 954876376337989708) (lf 761883) (lf 761883)) (node (lf 3408159) (lf 1098969579281874982) (lf 3408159) (lf 3408159)) (lf 113262784528448))) (node (node (node (lf 13624500363) (lf 7379535382582227583000) (lf 13624500363) (lf 13624500363)) (node (lf 69823350956091) (lf 116553870213164) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443547845) (lf 950373881993625642) (lf 16443547845) (lf 16443547845)) (node (lf 3490145) (lf 7010609518202224869418) (lf 3490145) (lf 3490145))) (node (node (lf 6715326495144419672198) (lf 113254932529180) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 128107132035269) (lf 1116992771199516724) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941737) (lf 720657313635139596) (lf 1941737) (lf 1941737)) (lf 13086752796)) (node (node (lf 11074289796) (lf 1116979577059901470) (lf 11074289796) (lf 11074289796)) (node (lf 9003002018649834406084) (lf 1116994970222854202) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134156258083004) (lf 7231970431693979353102) (lf 134156258083004) (lf 134156258083004)) (lf 109964249595950)) (node (node (lf 64324987412517) (lf 136347495268392) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056395) (lf 9372062998708729348180) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 1071954578587369522) (lf 3457325) (lf 3457325)) (lf 116559171977292))))) (node (node (node (node (node (lf 1138821) (lf 139651063988300) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 102258474123304) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321741) (lf 1044951121154342920) (lf 6510321741) (lf 6510321741)) (node (lf 3162419) (lf 1044938478381236284) (lf 3162419) (lf 3162419))) (node (node (lf 9887797121271134789636) (lf 9371783742546483036184) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 69823350956079) (lf 927851479636181036) (lf 69823350956079) (lf 69823350956079)) (node (lf 7986815079) (lf 1098994318964588586) (lf 7986815079) (lf 7986815079)) (node (lf 3260777) (lf 8781496949281563050026) (lf 3260777) (lf 3260777))) (node (node (lf 1261056275853262856) (lf 100059182432284) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8560226109437932765320) (lf 1144016568389681204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852679219) (lf 8559955859918876213260) (lf 7852679219) (lf 7852679219)) (lf 113260637044764)) (node (node (lf 88859811084653856798556166) (lf 900806791724908574) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 974937) (lf 1008908577555447866) (lf 974937) (lf 974937)) (node (lf 1148555360443678942) (lf 8560145012202737745934) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 136350381572142))) (node (node (node (lf 2483101701) (lf 1144050655733727352) (lf 2483101701) (lf 2483101701)) (node (lf 16577388711) (lf 927851479636181032) (lf 16577388711) (lf 16577388711)) (node (lf 1843297) (lf 1062965519932293132) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 1099008062188847212) (lf 3408193) (lf 3408193))) (node (node (lf 14027071631) (lf 9150539907251877609496) (lf 14027071631) (lf 14027071631)) (node (lf 105015844192414) (lf 1117015860944044076) (lf 105015844192414) (lf 105015844192414)) (node (lf 13282128667113555558440) (lf 6936615357632695353352) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3187075) (lf 8781695117560772362300) (lf 3187075) (lf 3187075))) (node (node (lf 3959660571) (lf 1144014369366392860) (lf 3959660571) (lf 3959660571)) (node (lf 100344827939109294114897932) (lf 139646433067060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523817079) (lf 7674584201973245181964) (lf 8523817079) (lf 8523817079)) (lf 107212987432990)) (node (node (lf 90068884532267569981440010) (lf 819741997895434270) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 2023623) (lf 1117002666804314176) (lf 2023623) (lf 2023623)) (node (lf 3547567) (lf 9002749779680795328532) (lf 3547567) (lf 3547567)) (lf 100066497396790))) (node (node (node (lf 2617319431) (lf 83565836828696) (lf 2617319431) (lf 2617319431)) (node (lf 103916399648939) (lf 5100650540) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 116009886548010) (lf 1876163) (lf 1876163)) (node (lf 3391821) (lf 7674692301558441803812) (lf 3391821) (lf 3391821))) (node (node (lf 46730922074131) (lf 1144001175226662940) (lf 46730922074131) (lf 46730922074131)) (node (lf 97926681115941660810297348) (lf 927843783054671918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 7010501413119470108680) (lf 16040943819) (lf 16040943819)) (lf 83567178965016)) (node (node (lf 10551960965571011592206) (lf 1144024264971190300) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 53331750412361) (lf 100060658925622) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130805) (lf 8707709956493916209164) (lf 16712130805) (lf 16712130805)) (lf 13086752808)) (node (node (lf 34637770743847) (lf 1116979577060065310) (lf 34637770743847) (lf 34637770743847)) (node (lf 14564368585) (lf 1144050653250650176) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 1062939682751217700) (lf 3424537) (lf 3424537)) (lf 954865386523361338))) (node (node (node (lf 13490004101) (lf 819738698689445912) (lf 13490004101) (lf 13490004101)) (node (lf 33539064504349) (lf 102258876825644) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 950362886474530852) (lf 7852630117) (lf 7852630117)) (node (lf 3539285) (lf 7674692302657953431590) (lf 3539285) (lf 3539285))) (node (node (lf 1237015) (lf 102258474057756) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 136347495530542) (lf 1646665) (lf 1646665)) (node (lf 17114718443) (lf 8707709954294892953608) (lf 17114718443) (lf 17114718443)) (lf 10939072540)) (node (node (lf 319523) (lf 86865713889310) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 8265096208204882935862) (lf 1728707) (lf 1728707)) (node (lf 16846250171) (lf 1062937482520002574) (lf 16846250171) (lf 16846250171)) (lf 10939269164)) (node (node (lf 92487031319405306755432466) (lf 9372062969021915398174) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608356753915930) (lf 1117015860944044108) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178789) (lf 936842191719497770) (lf 3178789) (lf 3178789)) (lf 136350381572160)))) (node (node (node (node (lf 1138823) (lf 1008919579315667022) (lf 1138823) (lf 1138823)) (node (lf 34638307680295) (lf 139646432870440) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241755165) (lf 950349690724188172) (lf 6241755165) (lf 6241755165)) (node (lf 3424565) (lf 882809991307231294) (lf 3424565) (lf 3424565))) (node (node (lf 9961448981879698046982) (lf 954846689523925016) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 69823216705591) (lf 1144024264971190316) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040927463) (lf 950373883738456132) (lf 16040927463) (lf 16040927463)) (node (lf 3309933) (lf 8781713122063677227050) (lf 3309933) (lf 3309933))) (node (node (lf 10268893321) (lf 5100699676) (lf 10268893321) (lf 10268893321)) (node (lf 5302231115) (lf 116553870213172) (lf 5302231115) (lf 5302231115)) (node (lf 2007157) (lf 801728703997820940) (lf 2007157) (lf 2007157)) (lf 123156241842204)) (node (node (lf 126455045701766) (lf 1144001175226794014) (lf 126455045701766) (lf 126455045701766)) (node (lf 974871) (lf 9150512904345811009594) (lf 974871) (lf 974871)) (node (lf 9408965512754617893054) (lf 801728704534691860) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 10939269172))) (node (node (node (lf 2483200005) (lf 83567178907672) (lf 2483200005) (lf 2483200005)) (node (lf 2031798) (lf 123151745384488) (lf 2031798) (lf 2031798)) (node (lf 8302034753247350751392) (lf 116009215361044) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3547567) (lf 8707610890496253411364) (lf 3547567) (lf 3547567))) (node (node (lf 1712269) (lf 9372062965723380514840) (lf 1712269) (lf 1712269)) (node (lf 139650796011678) (lf 116553870114862) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638257865) (lf 6936642379230459625480) (lf 15638257865) (lf 15638257865)) (lf 3383707)) (node (node (lf 12550660251) (lf 1144016568389681180) (lf 12550660251) (lf 12550660251)) (node (lf 100948774286038799349235726) (lf 1144027563506122804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114800375) (lf 6936723446222775697420) (lf 17114800375) (lf 17114800375)) (lf 954852741804097566)) (node (node (lf 1053944578863022218) (lf 9371765731446508404766) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1777753) (lf 123151745384512) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 8707709960891962720276) (lf 3326217) (lf 3326217)) (lf 954870335600754742))) (node (node (node (lf 11208351879) (lf 83566373732376) (lf 11208351879) (lf 11208351879)) (node (lf 138001528610987) (lf 136347495284780) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990891) (lf 116011094507580) (lf 1990891) (lf 1990891)) (node (lf 3408207) (lf 9002857874867945439268) (lf 3408207) (lf 3408207))) (node (node (lf 46730922074117) (lf 100059182333980) (lf 46730922074117) (lf 46730922074117)) (node (lf 1026930679425286276) (lf 109955995140142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 7010510420318724866056) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 900827138058944536)) (node (node (lf 105014166282395) (lf 139646433067036) (lf 105014166282395) (lf 105014166282395)) (node (lf 123709085573321) (lf 1116992771199598646) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712016089) (lf 8707800028486463782924) (lf 16712016089) (lf 16712016089)) (lf 136350381572136)) (node (node (lf 61027123585067) (lf 9371846796239801221150) (lf 61027123585067) (lf 61027123585067)) (node (lf 16711950553) (lf 8265069196502723313736) (lf 16711950553) (lf 16711950553)) (node (lf 3375389) (lf 801732003874881574) (lf 3375389) (lf 3375389)) (lf 1116994973108994106))) (node (node (node (lf 1006739467) (lf 927825091356950552) (lf 1006739467) (lf 1006739467)) (node (lf 35738221912093) (lf 954865381221548076) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564517) (lf 1062965521542905892) (lf 7852564517) (lf 7852564517)) (node (lf 3391835) (lf 7231979452087373643814) (lf 3391835) (lf 3391835))) (node (node (lf 10268893331) (lf 116553870049308) (lf 10268893331) (lf 10268893331)) (node (lf 57729259970569) (lf 1117009263874179118) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718415) (lf 8707718961494147710984) (lf 17114718415) (lf 17114718415)) (lf 10939170844)) (node (node (lf 1368227) (lf 86864908615710) (lf 1368227) (lf 1368227)) (node (lf 64327135043605) (lf 9371954895824997842998) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443613373) (lf 6936714440123032567822) (lf 16443613373) (lf 16443613373)) (lf 123156241842220)) (node (node (lf 1089973376620322978) (lf 102258474057768) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2056413) (lf 9150539936938691559502) (lf 2056413) (lf 2056413)) (node (lf 3326245) (lf 1098971778305130538) (lf 3326245) (lf 3326245)) (lf 109964249628744)))) (node (node (node (node (lf 1204363) (lf 1008922875703066708) (lf 1204363) (lf 1204363)) (node (lf 11437512780695877238806) (lf 109955995140136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794719) (lf 1004396184787566604) (lf 794719) (lf 794719)) (node (lf 3408183) (lf 1062957274937262148) (lf 3408183) (lf 3408183))) (node (node (lf 10671480967) (lf 9150485864056349065240) (lf 10671480967) (lf 10671480967)) (node (lf 34638307647519) (lf 139646433067052) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911015) (lf 720652915320127496) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 7674728343549600366652) (lf 3482023) (lf 3482023))) (node (node (lf 10805780617) (lf 139646432870428) (lf 10805780617) (lf 10805780617)) (node (lf 42336231399437) (lf 109956263641140) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114419) (lf 1044923083876270092) (lf 16712114419) (lf 16712114419)) (lf 139648916504604)) (node (node (lf 57727112241189) (lf 900806791724957726) (lf 57727112241189) (lf 57727112241189)) (node (lf 1777863) (lf 9371900854828492554298) (lf 1777863) (lf 1777863)) (node (lf 8120967233) (lf 936836693356052500) (lf 8120967233) (lf 8120967233)) (lf 116561319460916))) (node (node (node (lf 10000375941) (lf 711652306961285144) (lf 10000375941) (lf 10000375941)) (node (lf 2031768) (lf 1117015860944044072) (lf 2031768) (lf 2031768)) (node (lf 843877) (lf 950352989795991572) (lf 843877) (lf 843877)) (node (lf 3260741) (lf 7674611236765148987428) (lf 3260741) (lf 3260741))) (node (node (lf 936836692953890952) (lf 86864908501020) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 581699) (lf 837769590141796398) (lf 581699) (lf 581699)) (node (lf 1117020816129425608) (lf 846764700003172360) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 107212584484888)) (node (node (lf 10478020865789331144716) (lf 116553870213148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8781650092566125297862) (lf 1117015860944044084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880247) (lf 7674611223571009454092) (lf 16577880247) (lf 16577880247)) (lf 1116982328389730334)) (node (node (lf 33538124898317) (lf 8264979101420431556638) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973385241) (lf 1008919572671742016) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 747687708834709540) (lf 3326221) (lf 3326221)) (lf 1144021519950659638))) (node (node (node (lf 1122313) (lf 927825091356885016) (lf 1122313) (lf 1122313)) (node (lf 9224227824150619963546) (lf 113254932578348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 116012436684880) (lf 1990819) (lf 1990819)) (node (lf 3539279) (lf 8781505953182282924068) (lf 3539279) (lf 3539279))) (node (node (lf 117108257235091) (lf 5100601372) (lf 117108257235091) (lf 117108257235091)) (node (lf 5302198343) (lf 123151745286190) (lf 5302198343) (lf 5302198343)) (node (lf 13429720636300764741676) (lf 7010528434717234380808) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 954870333587488792)) (node (node (lf 8191210140627843072142) (lf 1008922871206674460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15101206735) (lf 9150485880549023481910) (lf 15101206735) (lf 15101206735)) (node (lf 2089211) (lf 6124985643284297842702) (lf 2089211) (lf 2089211)) (lf 10939121708)) (node (node (lf 11142112669538808283150) (lf 1144001175227039774) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16711884953) (lf 9371900862525073948744) (lf 16711884953) (lf 16711884953)) (node (lf 3490077) (lf 936839992696242214) (lf 3490077) (lf 3490077)) (lf 109964249595968))) (node (node (node (lf 13624254603) (lf 8264961083723387158552) (lf 13624254603) (lf 13624254603)) (node (lf 35738356244535) (lf 109955995140140) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241445) (lf 1004406082405629994) (lf 15638241445) (lf 15638241445)) (node (lf 3408225) (lf 8560172046994641551398) (lf 3408225) (lf 3408225))) (node (node (lf 10671546515) (lf 3490037788) (lf 10671546515) (lf 10671546515)) (node (lf 99135754527527676485877768) (lf 1144050653250650158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1958125) (lf 8781695088973470040072) (lf 1958125) (lf 1958125)) (lf 102265520603164)) (node (node (lf 29140078370853) (lf 927828389891768350) (lf 29140078370853) (lf 29140078370853)) (node (lf 102762974726246480931749908) (lf 927843783054721082) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 137455329968316) (lf 8781397854696597929998) (lf 137455329968316) (lf 137455329968316)) (lf 107214866432046)) (node (node (lf 33538661834773) (lf 113254932512808) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728715) (lf 9372062995410194464846) (lf 1728715) (lf 1728715)) (node (lf 3195179) (lf 936846589766008882) (lf 3195179) (lf 3195179)) (lf 1117002671837872200)))) (node (node (node (node (lf 1597587) (lf 1117015863829921888) (lf 1597587) (lf 1597587)) (node (lf 12282388631) (lf 123151745286184) (lf 12282388631) (lf 12282388631)) (node (lf 1843423) (lf 1004407179904008204) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 1071971071261786192) (lf 3391803) (lf 3391803))) (node (node (lf 1171597) (lf 1143997876692156440) (lf 1171597) (lf 1171597)) (node (lf 105015911309471) (lf 1144027563506122796) (lf 105015911309471) (lf 105015911309471)) (node (lf 1908841) (lf 7231754255613330292744) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 8560226102284798001212) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 927841584031383580) (lf 1269787) (lf 1269787)) (node (lf 59928551661581) (lf 1144024264971190324) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641205973) (lf 6125057699778824273932) (lf 136905641205973) (lf 136905641205973)) (lf 89620801290270)) (node (node (lf 32438747504683) (lf 1008893184392462366) (lf 32438747504683) (lf 32438747504683)) (node (lf 2023635) (lf 109956263641152) (lf 2023635) (lf 2023635)) (node (lf 3293443) (lf 6125057704176870785044) (lf 3293443) (lf 3293443)) (lf 136352529055796))) (node (node (node (lf 13221666949) (lf 7822131139562495524888) (lf 13221666949) (lf 13221666949)) (node (lf 94905178124558541550600218) (lf 100059182383148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 90170691674148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424585) (lf 6936777502612443775012) (lf 3424585) (lf 3424585))) (node (node (lf 12013723795) (lf 86866519113756) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 1144014369366392878) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1071944681372106760) (lf 16846266603) (lf 16846266603)) (lf 89620398637080)) (node (node (lf 85837127663780156267462668) (lf 109956263641116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8781650092016033906830) (lf 8264979114614571089974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372063017957968363702) (lf 7010609501709550452748) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 10939105320)) (node (node (lf 59927477723173) (lf 86866519392286) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120901705) (lf 1117009263874179136) (lf 8120901705) (lf 8120901705)) (node (lf 3277077) (lf 855774099891798052) (lf 3277077) (lf 3277077)) (lf 900827140340645946))) (node (node (node (lf 9740205152082650513412) (lf 1143997876691894296) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35738222026805) (lf 100059853537324) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 134154579869812) (lf 7315726437) (lf 7315726437)) (node (lf 3391829) (lf 8781713118765142343716) (lf 3391829) (lf 3391829))) (node (node (lf 116558434312338) (lf 136347495235612) (lf 116558434312338) (lf 116558434312338)) (node (lf 13490512007) (lf 927851479636181038) (lf 13490512007) (lf 13490512007)) (node (lf 1957999) (lf 7010609499510527197192) (lf 1957999) (lf 1957999)) (lf 1116999920173121560)) (node (node (lf 15100813471) (lf 1144037459110920220) (lf 15100813471) (lf 15100813471)) (node (lf 1712329) (lf 1144014369366573110) (lf 1712329) (lf 1712329)) (node (lf 17114816755) (lf 846764700405825550) (lf 17114816755) (lf 17114816755)) (lf 100066497314860)) (node (node (lf 1466419) (lf 9150539910550412492830) (lf 1466419) (lf 1466419)) (node (lf 679963) (lf 1117005965339246668) (lf 679963) (lf 679963)) (node (lf 3440927) (lf 801734202898137130) (lf 3440927) (lf 3440927)) (lf 116559171977280))) (node (node (node (lf 1155085) (lf 837753098675372056) (lf 1155085) (lf 1155085)) (node (lf 35738356211759) (lf 123151745286188) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443547813) (lf 1044951123436044330) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 7231970447087142141994) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 116553870065692) (lf 1253401) (lf 1253401)) (node (lf 128107668906181) (lf 1144014369366392884) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941713) (lf 6051198665889813790732) (lf 1941713) (lf 1941713)) (lf 109962102112284)) (node (node (lf 15302172834) (lf 1144001175226777630) (lf 15302172834) (lf 15302172834)) (node (lf 8117540287063797563540) (lf 1144016568389730362) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 7674692289463813898254) (lf 2089087) (lf 2089087)) (lf 13086851118)) (node (node (lf 64324987412501) (lf 139646432804904) (lf 64324987412501) (lf 64324987412501)) (node (lf 1663131) (lf 9372063005305799114848) (lf 1663131) (lf 1663131)) (node (lf 3359023) (lf 1098976176351641650) (lf 3359023) (lf 3359023)) (lf 116561319460940))))))
set_option maxRecDepth 524288 in
private def p23129 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5fa7c7c41507013c361b28f0c8bcb18bc2f24f8d8d4618627c5c6790b8f1a8c2e34f898a6214b422d456193e215844ff859513f63e1e2098f85883e3e0e1e78f8186c210b27bec25d082615742bc4f6f89de0cda2b0c56113e13d5e20b8129085219d435780e905223d5a7accf590bb53da601b80db002e02227a3c3690abe143279cc417069210a279bc4230ac60a8c2c749f586ca0e024f6c0ed1e8527ae31585e302951d0602b810686fb0d941be473f8cfe19f22b0c55713da1d0439f8f390a5e3dbc2a888c913d6258c7a38f3713f215841b284230b0e123c29784e70962116c153821b0a1927b63a0873f1e7214bc7b78551119227ac4b18f471e6e27e42b08121083a108c2b182a10b0e27b44f484df1d5e178434b8653096a13bc4f989f705ae023419a830f13e93d1e211825d04c627bc2b18f689e6f3cdc20681211e4604ec4f685d104561aac42385c51e5b03a41db810493d723242118f7d108e08ac0ad89eb04da3cb44fc80d31e8e27b44f5873f13de09cc0f08d911be23dfe05e81ec9e5b232479c852f1ede3df442389eb04da08ac4f6815b01e21544211873f0e820d942b08f2d075a0a8c2c3849313de09cc0f08df103da12d4277801105c93df64648f390a5e3dbc2a8873f0e8203fc7be89f90ac20a941164f2d8e821cfc79c852f1ede15441b283ef0abe0df423a8f2c8ac30d9421185890b1a0fbc2b0855f091e0df423a845a9efb14bc21183b7019a3df42e886ab0b8a041407589ed1ebf0a947af4f7d819a103421185570b120a8c4f78f7b824e098c09d4f6f875e0f5c1e483cf07a63dba7bcc1051eef04ec7bacf290b893c8609080e91e4205227b9cec702093dc60748f429edf27ec4fc89f3108e105c2028363119227d4066834905820dcc2558f1a9edb155c7b5c4130af13da62c384f30aed3d9e2588f2c9ebb14bc2118f5c9e733ce44ff852f08461cfc3a08f5d8a2e146c2ab8f5c9ecb0334798c3631e613d8e2978f6188463d7e2ab85889ebb161c7adc4e709d6116a7acc6af0ce93d5e2ed81489e7f04b404981509e7327ac46489f11e7e258c28e89f904da3ce279ec3b706c63cf27aac67d0cfe18aa7a9c363076e03a406881050b86171435786ab0bb6197c0a483dd06e93d4626181ac8d5b1abc3564f3f93e23cfc2128f3313f616544f84f4f853e03ec75c4f4d93fe3d2e1508f189e93107c7994f4785463c727a2c2db06153d0e20e827b025205227a0c6a30cc13ce61448f389e7f16540af89fa9e7b0dd40828f3b8cbe1aac2e24f39883610341b1850f024227ac069813b0ba2174c35586a30bba19840a4838906e93cde06989ea9e6b197c35585dc9e670f3c7934f3186ea3cbe33086a30ba604ea796c52f084612b422d856109ce161a795c5170a36116a2f1c67f0bc53ca635585d09e4f104c2184f258bb61abc3124f2382423aec790c13b1e3f176c35785ce9e3b03c475c4cdd883e337278dc3bd0851126e1e181068933126c24c83ac9e33158c785c53b0b1112962308543094906460b7849b03211a760b7869d044e0eb424d8f0a8d3b05bc0c6822f0a621a7278bc03701113c5623a82f9096d068e0b2823b036a068a789c07503513c4626181aa9e1f1254779442b872e0e642154f0d88220e02785c053031d3c2603c81ac85930ad418f82c89df300dc77c808880e701cc0444f0782e614240f846398ce618e2503c2dd061523365048a0704c62332782c2df00413c0e15a836f058d3c0625c84d49dff0f1c1d6419180a6064234ec49b07590dee01f837a8b4b169434e46858d3e1a122d8c6a90b613bf62ae82588b331664001459b8b36000a77dc039030705b40c14ef98ae615ac03946078d4e181a77bc1070b4f169c2e6457d8c121a7c2fc45778aee0fbc2be42d385720b4a77ac053075918de15a82c90a2a18dc34dc6930d3505f60b6803902f93bce027818e9de311fc776c16d02fd1a4611c827289b313642f8c5a50d21130635385f0834712ec0d144bf897e130420145f78d5217da0c0c16d1dde060422084431dd93bbe0028007031e112c0d645c18172078a2d0c5a10b8117d635385f49ddb063c00781ac9dd71a3c2dac6730b6916ce2d986358d3e18d2774c50903e53b9e0b6817c9dcb05b4020848103013b8e34685e98d3e17a2770c46b005e05ea678c079099206b266ec411078a10ba0c3c169009207240c34cd78d5e176a655c4790ae932a60238489030d32966548ca51956073466e4ca583aa073c6524ca999ae32a40e88cf08857107c215858707fa0cda767c41f079a0d742174c1f88423b3a17cc2ff05f20eb260ecc1d183e0eb276fc4cb03593b762b3856508b50c360968020860f0c341cb830686f70ae41bd847d05a512ae33b84a98d56197a21bc4ab086e12a276dc40d06e604e476cc6610d46174a76bc409027210a476ac5d10d5619da769c26d05653b4618783229d9f0b6c19e4ecd8ac6162a765c41d078603a40a68ec9820e3b1e2ed86af0b853b16093826704793b0e26684028c670bb4162834d04a718cc354865884a3094c2008250897b121425e84e49d8303dc09581589d7f3af4495826111e13af6131826f14e13aee20e81211d5d3ae609781529d6f09dc75ac1e104293ace0f0825f04113ac63cf879d08b53abe140807781da0522039c07300ee100a756c0bd03e1) (q (ReplayFast.packedGroup 6 0x4844b18a95154e10742c98aa908463d2c5268a61050a0614757852901da3e362ef8f8d0431167e00186730b3d2a567fa840903ae258c090841d0aba15847fb8aab08463d2c5318eaf050203b42ed85df0d5e1a8c33a8619149e061410c8525070e161c2148a9509de0d1454e4ff78b2a258a7fac59712c53fce07481049f5b0d9420a8fac9fe30a1451f4381882a15e41c0825d018a04ea7f7c41d053601da7f6c4231e953fae7f28a4292c7258c53f4fe981d227a27f3c11d01ea08ba4b1ca811fce108c4b14fe7950216441178f4b15053f9620e829700ed3f8e1b180d30a220dd27b7c2db1edd075e0eb841f08263e0c0eb8f5112fa104c7f088371fc61582332c67f0cc93f8e1e18413083e3eac1b08973085a01641e2897906c6103406681010b8a1aac32f83750a2225ba7f0c41f07a210c60b084309ea33d44669c41f02be3cca665ccf71996065c6694faf8d5e19327a8c601046d04260b88f50820304241c481009e8f104c2508fab14ed27c614c88c88e3b149c20985790a1e3eac2a284a114ed1806209841f02ba3eba0ebc55d0c0225c44bd89f10e3a18040eb897b12e216544bf82a10459075e2ae860112f627c44b881d70e3b33c47a341d783ae0904300897b13e225c438e82a11e8f16544bf471d87ae1c7438d82af1e6f14bc7ae89ff8aa23d1c7b349f19e6e25c2300c60103ad27be2ca8a5c8c0327bc12e85610c0227c442d8fe113fe08b27f0c27505460a7c5548a611fbf29342958fdd81d63f5e0c28fcf04323ec431249f1884a3f5c4f84fdb87ca0f6c09d4fd9818a034c0ec8aa09faf18042b089ef025e097413a82a3053e2aa45308a4d030a3f3c31286af0bfe03c4212815b02a2022c04d81db09c62a6a300cc1f13de18041164fd58b8e18a20ecc36503b1180621289f10b2a04bc15186009fa7152c2814fd186c60ed40698511081a0dd27e7c27f05653f362c98aa89f97165c78cc595155527be21289ef05463c642ae82a319e208ba4f7cc1f14fe27bc4f9822c9f4b100c7c883149f3714c425685509f1f0eb42a884b505c927be2b08a5f150614ac0978275148606147c789ef10a93e3e0ad80f10ac2297c52181850ece10940a880a90136025c53d818b1bae3df61a28a789e9b143c28e8f4d14f9258e2c88a8283af075c4b1897b12e21c7438d84230aba165c4be852f0b0e3d7427b85769e6f165c4be49638aba0a8c678812f04aa05cc4b186b1046933c6211852f0b11258e29d8cf11e6d1ac6151842313e1075e4b181d7155625fc3588c1f853e27fa358caa90d6208b23b9c50f0a3a297455280cb1e791ac6115812f0c032a5c0ad856114ca29440c280f1084a1dcc0a8809b012e02a454f818b068a375a0ebc6b103ae16544bd41d98a3a3e3a0ebcc1f13fe15740978c1f04ae067412a81df0ac2165453082830a5627cc42d80eb042a18643518601149a0a0c212818503b2075c26f84e301162a6c0ac83a91f29307e2b08275053e16545308a4d0a56061460f885b01d6086430a86af0c4a0acc1368a589ebf0edc7d04c1f825e03c42b08a61149a06143b7842502b6054404d80970152027c54d818b1bae342c2718ddb15260c7427b8dd893f739ac18e8d2e8d6325c453f86b113f627fe7e380a513f927ee2b08a7f14be27cc4fbc85513ee290a4fcc4f30aa127de2958299030a27ba4f9c42513e3056c78e46b18ac2157413a829f14be290c295818513de1ac442a49ef81d60ef410c86150d5e170c4f4c1050196294a358ca790ac20a7c52f8a43030a09d4078812f084a056c0a8808b013629ec1a284e30a56106c32a82130432077c1c682590666067432b81dd0c0b18bc30246558836186c30c867f0d461954358833107c216124b1c9631506165c55449638b26211a464c18504311ace1a88c1e8c07076c35986970c05211e2c88a7e8ca73b1c0a44561919227c44fd841f1f4a3d7c4b1856113de3e6c13d841313fe14ec2ab858713d2137c090841d1efa09744fd8fab09de27cc4fb82d7011a052c2ed85e10d5e1a5c2e786531f460cd41e283d107b227e44238f97819a04ea7afc9f113f6107c7d28f9b13fe14ec7af456193e227ec20f85609efb23247e6884713e23e947cb89ff0a7627ec20f85571f9616241e282a513f23df44b14fcd93f60f447e5cfa51f2e27fc29d89fb083e104c2ab842d0b0e13d42bd4fc99eea0412678c563054204bc7e38cf104ad3f1e21280fb025e05627e2c12704ce032c09d4fc38a32116a7e0c0d3081a14447984fbf881a03347dec0e91e793d3e29d8f609e9b034c1ba49fd884a3d3a2b0cfa50ac227f42c98f4c9efb03a4090856113fa0f0c20680cd020a3cf42e185c50a1e1abc35585db0ba23d0c09d8f7d13dd27ee4f8856113fa165c4fd4fbb89521a827dcc06500c200827dbc129042a08f611e86178c2e3ed6355861e9f670d8c16083709f631abc30a4faf87a210c2334c6af0cd20e4229ac5350a72116a7d6c3cb07013eae20f835b079a10b2316c62f0c593ea63598fa78d2e194a7d2cfa50ac227f44f8859713f60f4411a4fa58ac227f44f8859713f63e8e20f84131f013e8606681049f3f107c7934f9d8a523ad27cdc5610b2627f27ccc36108653e5e2b089fd0b2627c2762c1e11d893ae621282a31d713e561ac833c9f2712c422d8f9189b6156c2ba417f88ee) (ReplayFast.packedGroup 6 0x194a53bc85b149a298413c85291fb9186614a8fcb1ea2214230ac29503ae1864529861514ee27b45388ebf024e258e4f68a7112f609ec2ab842314ae258a53bc557082e165c539897d13d6049c13189e984f627a2533c4db08b527a64f48a638bb61abc527c625056518560eb82950c32294c2ab85610c021d7c5278a711d7e2a9c5308a4d04ee14a40c28fcf0c4a1abc30a821303c22962527c1d7052a186452985570ebe10242cb8a7314c6293c1318fcf0c4e1aac2e88f7b018a297e078815b00d20472529c66113db104c7d546618cc23c6455346618b2e3f3230cca53084618640b08f268c33294c2ab842303ae0a543308a711d7e049c423897b04f6295c2c385250a7629844f680ed0bbe1a8c30c8eb714b1295e20e84ef149a2a6c2e5c08d0b9529561a18a9294a7075c14a8661052a27de7d1885090ab29cc2c98a7490a33f3455346619f9601de2ab80770b2e2a3203bc5970cc2049c13189f70a76105c531827710a225f403b85db0d5e19d44f5885490a32144315867f0cfa1d7442a49f78846105c2c4858704ea13bc42a86750cfa1abc33f85db0c5621443af859713d325f45278a9d011a052a42ac3b90812105c2cb8429068e2a72428c5970ed3293c7e78a628ecf165454746098d3e1822330c59714e519367e280cb0ba6171c0804295852a19347c38a7e8c9b15840eb82950ece2154204841714ce049c4288a830846155c297858709be13bc53d866107920f4c53e8a77068e0b5c78d87690cea0f84357864d065919862ab8cf1077a299c33089e9054d214642a81270aaa27dc52f866107920f4c53e8a770ed20d2453c4769819a0d8c1de8409082e3c6c76b86750cee1abc355866d0cbe0f9c1b9831714f1198629983bd0812294c7e280cb0ba2174c35586a30b8a19840808f4b00b2154425a8a768ecf0a543b3876903ae25c442886a514fd25c61eb84230aae14bc7ae85870aa213cc139857690a30a540eb8a8308120f5c533812714a6099c4b8813b0b9e1abc30e8851148715541478ec492e3031406981d914f90e060ad80f1084a026c0ab82f784560aa214ac56103ae2a041c08a4314fe0a54541855705ee25c4329c75f04690a560eb8a810702290c53f841310aa0f0c5338127083629544b88fe901d20a543294a55883e057c7cc4a4390aa0f0c53381270b222a0c2ab89e912e23fa42e186af13d6176c5218a7a93d3155c204875f14be03ac4f485c50d5617447e28a5287030e0454081d714aa10c453f4a5594ce049c204859115060eec2ab8971083a27ac53d8a430bb61abc33a8f7d0851290e2ab8423083a3fac52f853b0b1209d40a5808d148527ae21184ef12c7161c2c5853b054d0e061c08a83108f155c117875f884a0a94785475d884a13bc04d8587074e3e5231ecfaf0c7917261b1837287032a04300884683af0e042098f850ac217243af81d70702104c20f8fab1e660e641d783c513d615743ae8275050a16247bc8a3c8ebb15744b1875d109e297452a8a3d0b0e01642778ecb011a295a3aec121083a3b4c31286270d5e1aac2ed865f02921d7407488589ef3217c5558aa51e8f03a4065840d1e7b144479e49eb8702104c4f58f3292c7296c13689629e67107c7c049eb87020f143af81d713d617224f8c0cd1e7927ae4f5859314b527ae144826d0b26258e20e885d1546032c2068f208e3b08ac53246a5883e258a320cf290c4d172e4f582b28b930e04209841f03ae15742b0875f05ee3e0c54042f790aa03a4090841d07863fa42e185c50b92172c35786ab0d2e19fc2ed85d10c821a940a4827510aa0f0c7a38413083e0bdc1cc83c50b1229f4541840d019a1c744f7c25d02750bde42a841f085a0d041ae835714ee29ec02c82d705ed258e0b08f3290a308ac52f475f870210c61e88413083e10c23aec40d1fc50e060eb81210aba258c4f8875d0ebe216c07489ef0bb61abc2e185cf10a20ebc1db8aa106ca1474549840f070127be090841d1d76052453082891fda2aa2428cfa1020a2a840628761879207623afc56103ae258c4f8875d0ebe1d847f689ee8ec31d74116475f8b2a1d841d78389070e0ec41de8fff10be3fb43af47618b2a09b420481210ec23fb442f80e901963de23b0c26d08121d841e488510196034c42c4851883a3c8c4288ff11e411d760eb89f112c61d7452c83d71fb209b4801822b14c1400e7919001881e2a4a7fac50f0a3a2a84798c40d1e611d7e2ca8ff50ebd3ffe136840905023c8c7eb80c503b2292a7fac4091fe91d764b181d713e208ac3ae4ffd8a1e14745528ff981a63cc23aec3d70ec23fe42ca855d0eb61d747fe8a5c9ff31d6c3ae85951eba29723b0c409024210741368ff90b2a1d7c7578f230bb6031406986af03b218947e78a4a8ebf15743af876114ca3ff6211852f19e2161c7fdc5511e6e13cc12085769ff310242ca8ff58a3a09b47fa8f2301a62a947fbc76d0ed63d727fac75f0ec23d745324f4d81a604ea7a5c51d1e9a0d8c53e49f183ae1d9c3b48963024210742ae856113e22a0c2118cf11e9609d452f8a4301da01dc0c285db0bbe1abc35185c30c320864108838703be27a442a8a9587ae3cda4f8c9f1053a290a4f8ca7f024210744f88a5f0456215407483bd02923b1c4f449f18242107403b852b01da177c351861913e2290a4b1c56103ae))) (q (ReplayFast.packedGroup 6 0x168e35585a28c771aac32346238d5e18ea30ec6af0c3917fe35785fe85b3188c16c466d8c461a52335c6230d1516ee33985ba8b5b19cc2d645bf8d2616fa2ccc6a70b3110fe341843e87cf19c41f3463b8cda0f9a2d1c66f07cd0e46335839085b318ec16c40038b46000a2cec59d000506260b3818894af03b40a4c41d029110a61de821f882e10a205fc509017e087c0f84a5381e2054a525c41d1d5d27a61ea8a5e92ff05cc7bf497d884a3c724b8c4231e4d258e0b88f0890bf05bc779485d82e63ba242ac1711dbd214e2118ecc85970ae416542d185720b42286c3690a19030e1b580c2832705bc0c941a982e206a2219c41f086510be20f842e885b107c216418f82de063a0c6c16f0319062e0b7818a87070d941c1437f86ca0dfa18ac2bd06290b3615c82cc859f0ae4167433988420ce221ac41f08690b9615d82e4835705c40d541af82e206ba0d6c17103590cee210833a866f108419b433d88420cf219fc421067d163e211858e8b0f108c2c3458b8846162a0f9c17303e507c60b981f083db05cc0f641ef82e607ba428c1731d59055e212815682a310940a84153884a054a0aac42502a9162621185888b1b108c2c64773853e3f1a3b6c16f1e1d1dae2128ec082b310940ac476985b60d4c18540e180220382083c3bd082e041c7c58f1a8ecf0f4c3b2c4b50aa11c7630c80208cfb148428c8f5a8cc3155c3af465f81a23cf231fc4db0a69187e0cc8e2a8c33109479f46158cbe1aac2e281008b9b3eec2a240938126025c010452582ba27f21c0c41d01d205220ecc40d019a3dea0bfc16d02fd075e2ad855908b501de2b081d7052a07641d7807707ae0f241e983cf0a4a0e042ab8399072a161c2778cf104ea10242e6812704c618543af885110aa01644f48a4b153225e41a38f568c2b01dc0ec860387ae08b22edc6a30c7d0dce1b180cd1ef63b641b94525951629c455089f710b50e0630a859514a5076603b829503ae076421185570a5e33c42c3827509de149425a89ed0aa2143c28e83810c0608b409382630ebe086c4b1885108120ef47b2876d0ed63cda1c0c52f0aa21474139850f0aae33c411582a70cc20e0413181270a5e108c20485db057625c43b5875b07623fe2292c29500ee07642ab8cf104ea14bc211858703ae187c2928603024e098c30c875f1f46295c4bd46618ede1dc44b8461f852a109c0ec80770aae14bc211858709de13ac67881d70a4a180c13186190ebe058c1398c4f0446086c1d682bb05ca004c79b461983ae01dc0ec82950a4a08b2301c55719e21d8c3b28f37043608b2292c5570a5e108c678838104c609cc29285db04560a9a2edc0f1075a056c62745258aae14bc211858709de13ac15d82e5002625c21c0c7630eca25c20ecc077052a075c2b08381096a27b40ec85251552216c5388ebf024e176c53085330aa2296428e8fd915420edc7fa45db84fa27b47ef45d188b63cac29685508a4b12d42048615024e098c2ca885f077a174453282770a49174629986610aa1149625a80eb0ee615442928fd714a10bde26e8a6683b30e044f68077052a075c11581d90c322aa475f8a5914c209f4521861f0d56189c15941d984e6185413184090456165452e8a6503b209dc79182f712fd076606280d303b22a9217bc15b05ee38021c0c077052a075c2b083810bb6180c14a80770ac23e8c545885b00b227a455081d9018a04042e286ab0ba240047bd4603852a01dc1c0856103ae176c7d18a708bb718542048595151e217c529805903b203143b4438183ae0a5403b85db07023e8c554438183ae0a5403b85db0c32098c13e83810ac208ac7d1897b149a298429580ed1fad0e0614a81d700ee176c30c860104fa15540ad838115362aa40788561149a138c1158a4d1552106c21282a914c2055c29581850116180c2c246198d4a29c22edc6150812105c30c8595151e25fc1dc85db06922a5a2edc4290cea1abc2ed8ebb0e3919867fe8a5c8c833d5415946198c3209f413c8a508c331d9c1318409082e0ee42ca82b30c5619fc33e8429068e0e0454f46158b2a29d203bc29503ae158430a8395073218642ab858904ea01dc1e683d5078e25f4204859710ba29cc5518263019a3dec31ec641056501de2b081d7052a185430c855707320e542c384ef0b1209d41d780770c7a19841e285cd024e098c53c885110aa01644f48853154521565448a8712e6103406684191e41214e4f4897914962a640468eca90a3213442b88370b9710642e545cd89de214c5348a6f14da016406682d714d604041a182c10b9a0bd431786428cc3214475f8aa7024e29dc52b875f12f518f62ab8399072a161c27784df075e0f441e58a8b154e2a8454d84a108320b5c5498343061e0b04196863d05e5186630c83cd0cc1176631785d890a329cc2cb8a708c3318647e5885510a20f14529859310ba2a344fb8aa294a7217c5478aa513ef01644f4c40d019a1da60808f751ef518661e886608c2b0a540eb85610c2a18644f68a530aae1da44beca711d7e2a9c09389630ebe29da3b4ca530aae105c204859710ba29cc09382630ed227ac4f4897c8ed3098c2ab875f0ed2189c35585d11f8a296a30cc561052a18540eb861913ee01dc7d18a8b14e225ec42d83c100b203a40838ec71e8527de7e589f68c33185430c8a798aae) (q (ReplayFast.packedGroup 6 0x1254026819295b72b5c56d859115b1417624b818ca0b7013c0c55059809a063a82bc04d0315415624a818ea0a70ee45d1505188de141c289504f85120a0c13e89a4a09b23742ca88e0a097125c0c7504984420aba823c485094d289e5148a27068a2892822c6751edf0ec47b75043943e286c1a28a18a083129c2f9c66b0be5084e24b885e8423084c1c78210a07f0f4c1eb806a8b6700b416285b3010540f62618962a0770b5c1a3832ea0730f2420a851d06f940de27682e1066d0bee1d482fb02393d661c2838d043e3d640a440658796019406c811ca06b00d423a8301059d40ce01c8088a0631ec436d871113e22062817c41505a540b623c847d0aed19261a486489bf336ec6e781971bf140ae08980dea047408c72381b31a85408e0db81b11a4d38ee7408d37037a38da69dcd3b1c7634cc0da8d229c7706ec8114d3b9a8e392c0d98e849a5734ac0db81bd1c7534ae69d81b11a5540a60dd8ea0a04f006c00680889dc30ec477040e58762039234fc2670d3d184e2888612a04b34340d88d08a047070471950219e16051a655c4150a4232ac1be501f9e5204da309cfd101a6199c309820aa03b13240d5501b836a36627fcc0eb077a3fe280cc01701c53f061da8fc08b9b14442e6447b88f63bb280bc03701c505062078081027d04de09b83dd0281405620a84dd0a4215d2809c0db06fd404619883d9043d403e01e804106fd085e0b3816b042d3b3676685dca01b0f0c082431386fa0c4c4fa500b93ea0df405e8313807e036a07cc3a901f20ce41898020a0131574201430d8aae15ec18685788cfb00dc01d837e865b138c16b830f065a1612049d00301250c362ab863f0cf9024e049830ca00f10541bf430da006055c0aa80f906193fa601c8fe88c930b0416b84050c914016097815481330b8c04c8338889f113c2914ff5a00a3fd40fd81f71b7940166c78df1040236ea801c12b01ee054a061c12b018540061d884090bba335c79484a90cea04e42e4831b043d08262888fd101a6099c0f082089fff129c7fec05f0d1316b43444ff9819610247e4cfc91f893b4618783308c37186c2f18ed2951b0d845464617819a0edc0908616952f104c7eb46499da22a5c32485db0a860bca2e6c3b50b9a0dd24f8c40d01d627c27b9c1210701186e0768f728bc7178c30d4ff59b2207d46c44f73851a3e7230bc0ed1ee6295a104c61704113fc633a830f1f5e0cc2070c00501c13fbe01e8feb88fe060a7dec4051f793f660748f730701124e249849107593f3620283749f3311cc7cc4e0d9c1a3f340fc8fd89fd311ec0c14fdd81d60412706ce0d1fba37fa7f1c2c10b913f7e00381ac9fbb07d46e54fd9840636ea7e6cfcd1be13f5e1aa84329f9b07f46de4fcb8432074c2c246178cca1842147c1e1051e14ac521861704293f1e065810481cb3d647b740df81ca002406f4fbb87a612d418146238c46173a7d0c1491e6a0dd27ccc4710aed3e5626481ac9f2713fc2164f8587da10b27c1c07503593e067d885c29eff00d41694f7d857a100a3b7c76f1eb93de60468146950f13bc5434f6f880a087a7b2c4ef066d3d6e0948291029521667ad8859077a2a827adc3b70762216a7abc9f506fa15d406c8f1c8a8b14a42a24f3d8b0e162426f82751e7a0cca7a9c1211fdd3d2e09081489e7f0b941d64a9788163b4454b83709e7b195c2f2814a9e4f3b7c0a34f2188fa0b2a78ec4dd059d163e2b1858e9e370e9c1854f1985b60cda788c121027518fe26e863e9e1f0c3c3114a7385ae29ca785cf59043d3c262ab8ef38a5e161a0f5c1eb0a193bbe24082d28cf73e9c33d4ee19dc20dd2774c5c91dc312a433b821e9dbf0e341974edb868a29ca76bc4b506160c1c1d3837b0ecd3b4e146812914ad3b3e2098ece9d9b3ca409c4ecb854a054a553c351154d3b061518ebf8ac6162275bcfa70bc13abe18884e9066d3ab609781589953005c06d4aa785b60ce254fcf9b03ae15e254ec2d7065d2a6e1e7842c953303a40908146865b3ea41964a978c8e198a549c3c51f3d2a3e1608db2951b104c2194a83879e10d2540c30f065d030e07b80c294c3155c2c5459f881e0334530443f8b3e10fa53fc53b0b1129f623a82ce94f710441e2842c94ef13bc53ac5570b0d19f633e858694e70c3c1964a6f8aae1a8a535c409085129a601f82ce94cf3cec2e44a618582172433385a71ebd297e0758f5e93d71034214867911d3171c7af46af88ea0b2a355c2db06050a5614a88e88d530b6c182464586420cb47d786448d4f12b47c94633856a18ca351c75d13d51a7e2068ff88d2f10747904695881a3d9231bc46d0c6d1a4e1b18eda8d17105c76b4683877a3d5a33fc41d1ea519ce1a88f6e8ce310847ca466f82de3c42325c1711e210b2623482c88b8305ac2e0462f833232a20f4c1711ddd05960b28ee0829710740a541e782d607a20f2c16b03c9078e0b581e6834b05ac0f1416982d206920d3c169034d0b1615a82c4858f0ad4163417b82ca05ea197c419065d0dd61b1837486e30d8c1b8437786c60dda0a3c41d028d053620e814c8b0b106c2c2433588320cd2199c41906650cb620c832c86631064198417982ca05e2309c62f0c250f9e33f83e68baf19fc2eb459d8d3e16722d5c69f0b55166e354859a8c8f1a5c32545fd8d2e17f2307c6a30c1d) (ReplayFast.packedGroup 6 0x176409b45b582be3b3a26cc18503b5135e2778f08810f003c0c7408588d235d48368469063e00b426c84b909ae1a3434785e90c6a16d41648085010e0db40378d6b02f6034c8158d5689b311a418f8d7709b216da6bbce791aee00b418f806f010935d673d8d751cee12e4037802d063e3baa898cdcb1b120dbc6e0512f89323cfa10cc52b0431132e26581aaa25b032c34b4f0f8832101c787512b882a155c2ba48c98a52232285bc09b216e057c1f683f106720ea61d481509f5305340a5838d071e0f8c1f283351f521612894c5630b0d449e011845f063e0bbc162469f824e1a7a86cc4df21b1133626681aca21f03347ec50b9819a1a5a808c14d02960e248874fc78bc240447d3838506653d167e38f44a16f057c85b4fcd87623f321b8c3b106e107ae29b81ea9fc70ecc7f14fa587aa42e27c7cf9b1f1d3d5e7be8fa4865b10547ab40f986860cb207bc0f701f13b5e1e98ed68b3f0edc2cf4633805218ca892c281050a2af2891c28105122daa890c5631de5447e0468330a23b0dac1b481f0a22b023488a511b8cf60cba88cc4b5060d445e074814c895f12cc2575115850a0532889c291167912be257845a9efb0d9c7be5111888e11542914f2786d2148a1b8c40506e10f867d78cd707ca0f8479343dd880e1a0a198c5870b12137c13a901102960f741f1821f0cf60cc2887c3dd043d178e2f1814ca023178466b8fa70cea40427b2c3591ec9443617086709f7b03447de4ec781d23b1a885c2e10759050612e81410529442614b812114ad441e8178574a20b09a414a4375819a0dd2881c0cd161d4406005801d01b543fe13490e2862f0c5c2d150fd89be433a87dca1f0b22288a87cc1b51bc143de1608802a1c30a0487050f5807a3b9a24dc059093543ce0768281029943c60b9816f04513f1e1448fc6a1df04840658fd8a1db14640f550eba05a0b4a17ac2d706860bd2464c0ed052e23227c6c0ed052e3f940c28f8ca1d33dd47f950e786be0c2a872c345011a3b42764c3491745051e0748ec9028d438e207808102793bae0428eeb09ad43861428ab6a1b30b0486c8a72885710ac277835507da0fbc19b90df874e161a539c34314e543761da85110242034c1368f3095030d1454050d99dfe436286dc2c121b30ed420583708b1f14ec150858e88f311e416550d78aae43561538588a1a70d5453d50d19d2e0c7c6a14fd7873e161a786c3c51e193c1615d8f04864b1344192442b89de0d547eb842b08592a9e5d48aa71775433e29d8586a19b0d5c66e50cb861e168a864c28905022dba863c289050a2bd2290c52113e93bfe7d386629df70a1413d8ac89ddf12640c9453f889a115429f90bc8083010477744f589ea161a53ed02d05950f6601e8182864f062c0c6805109310b7e16f8efe864b0c941ec832685fb0bf453e447f88fe3bea862c03b05a5430e29d858c872b0e5420150c18aae15ea1c0c291070142fe27785570b0e18fc2bd444f8886113a827c19f047d3f1e140827b16853d168278fc713750d3e1e6834f1e893ade75b832e9d8f102c32f449b84f603a41c08ec7093542f615d8367075942ee29d822ea047110c22584b699ef01a467b90229f8f09ec7e345a386c6102c2d1470d8e161c3401046f58dea1bcc01050b981e6018c08e50b786ae10bc1cb839b067242d61ff81509fc7102c7f14fc784ee09f44d74f1181d63f1a770c4051dc10bee1cb82fa85b3102478842b7856e0b62718c4231c6142ce0198ee69d9703ec7654673884619ca789c1711e250b2601682c89dd30ec42028ee88d2b0f1434a50b188262a6a77fc3651dfd19161878644a15f04bc0a850ad861e40ea718c36705760f5c29783ac8eeb09e413b877499ef113422390ab096d10461e2841106f9332e0c18cf7199606640cd8e30877f0ecc1df881a9cbb10042bd4cf799ee39ec0ca8e5ca1570d7c851502385720aec1ea83089c77408c71d454d8ae2100a2a3c367057615342a383aca15305d469d81bf1a553e862068fa0a12f14ec84b50a786823eec852d0a5068a0d243f850a58ff60d1c3f750a385720aec03483d5060942861ac909aa13b42742cb909f8b2a20a284ec7e90b221fb284dc2bd05763d927ddc2b905763eea84cc3d706ce0aec299909781ea0eb284ac267024e04ea7e2ca6b1daa3f12849c0d101961c32072c0e502913e8606981211f41423e136908ea1230ae481c508f81a61034791508d9b1e07f46c4508b8fb60b043f05089900e1fe4160881c8d570d44355469588220dfa262c3b70d29123e24784c508b5421e1e88970a10b01e47ca50839446259c14d8a10a10300ec83fc47905a541f65e08bbd0b222efa60dc1b3183541ee5bf8b7b0b222df283cc49508ee060c002818ea0d72f1c2718bb8985341ac60d8c11037e30a2317c075021109660b9817104b1059e0b3862ea0ef112c0d64c8d8b2a2052641c8af0b2a22aa638c4771df50e8e1d18c6c874b013405b43a387420e8c1d28395191a307260bcc71182e06d46144c71836607046414c65982231940dd8c70a0eb0884839c495031941c62ca88f4a0df165451b438182520e02324c3bf0c9141b623b8033030541ae83581c1037a322a835cc69038631c2646c1c1191941a649c893b0b2224f2833c11102c5419624a8192a0c7270c16089bca0c3141c05c81e4a0bf)))) (q (q (ReplayFast.packedGroup 6 0x3c62030c06100d2043c79f443d881a3d321cdc26d08123c8a17fc4d5064d0bee2948f8c85bf049c134904e845318fc27b8a7483f319ec10f41f79f3a3e0478841e380a6063a0d2c2a51ec5068685884130aae14bc27a8f5d0ae905ee13f82b31e4a3f0a0b5c0cb1f9105a65318a5682cb034430a40d58a86144a042c2632209013618c82ed058900be042817f01aa05940b4817b02d600bc02684950a96153c0d082071bfe31840d241a1988206820d2c21d09210136017804d1b760874117404d82d612541038237045e03d410e8c4d1bfe11cc0d284b6805f1414117850502d61db424a821d044a31346dd8d5d0a023c54017846b1bee37d418c818f001e013465a82ed058a18e431a85ed0cb607e41648ddf1f2a37f20bdc16902ca373c0f1854b1bba05fc6db820702f608b410d84f9096a14045418dd31bb616346eb858303ed05ee0f1854b02fe36dc1158ddd040e13e425a85011506376c6eb817b1ba208a477991290abe07ba114c1f70b06374c12082a883ef2c7c59c8349164d078e0bf8db71886311427c8ddb0a02078c11b822f01ea086c8618dd30b06079411982071bba11cc2848d77096d07961e8843482f700bc100817a83c708dc11780f5034b0f5417d83ac82d305a426941a1892208746dd416b9896087488e4169892a13f46fd821d031905966c78d8b043a41ca06ac08502fe03546c48d8b02ca13f46cc41658eda35546178c31092a07dc235818f009a014c65683ad004e153c2808f151b2e36541768319058a18d432d82c909f2366a06ac08502fe08a424a80d50a0a059423984b702d241947d2823482d3141424a8473096e13e43b686b30a020834110858d03c6063c021804d05be00941cd8169058e05ac6ad8de303aa37b20b5c1fb017205ac0fc85e70c0e06940f281a1087a1662163cd591b7e07346dc416985fe05a46ac8dbf058e372217fcd5b1bc60b1c6f642df996232cc652816983f605a20f1c505092a11cc27c82210b1a1db425b86b30a02063c02681e3197232fc65d845d1945078e24a818f00a6003c110858d044a083423984b70d660b9c1cd81e305fe0b7c2388c2d08ba317216fc225092a11cc25b82df1e4e40aa1cdcdc31c22359470f81fb03aa160c55a41e38b1a078c7078e1908ba358a0f1c02508d20c6416286350cb6078c6ac8dc905930cac1a541e38c62181c05c81fb034a08e40d4416581aa14143b68495017205ac2be816518be372c6b48c6103ee3c54017846b1c360ad42808e210632068c660804505da0b1431886070b3201b40388def0352063411c820d0b81068e24a905882cb15f406a85050eda125405c850708ce06340c79075041a0894002800f216e182c30686070c7216942f381a303c600bc0b281c1035a110c81182e71e0614541b682d3011234520f1cc41187a3c548988dc10592022468441a38a0e15f405c81df034607e46ac8dbf039a078a0d1cc49188e3c540d18de483ef0e6c1128490834707dc18f83191a1a02bc6f3416983f212ec0da85e70bea068c0b480711ac1078e6ac8dbf1b7212ec0f145058a9e152c24a818d031e089402985048afb07ec0ff8dca8a0b134428283ad07d30fa41fa85748a0b13441f583f90ae911c66298c51075911760ea82c7865617c206ac505092a117423a847308e2385c71380d51b8d078e038823b034e15f40f140d5840e0dbc01880b9031a063c106804d216e32f430586070c7216842f382c701aa016423745058eda125427e8d670a0a12dc27c85010d66389470e832b20ea384c2c681d50be3160c57545bf97ee2eec2cb8bf48a0b316c62c84950a9e124426ac2250d3908a611484d389fa3762114c08509a637440bf8db703f6077c34784d51bba11cc1178237041a03fc07a82290a0a07e40b28dcd0382090c31b450583f600bc05c85e70bd6181c2df81e501aa14141b6852289ab05fc6db84f91bb612e423581fb1a5617bc2f884d5038206d468586991b9934ae0bf8db708d607ec0fc81651b9a070468586998a0e02e4789823903c618342d2851506da0dbc6ea847521891a3e23581fb017215042a58ddd0a0e144c34c869b0c0e17ac0f181f902ca08e46e681c10c6f3c4c68544d382fe36dc0fd802f09f2376c27e8dd902f711ac0bd44918322064c02883ac84672cec58a8597167102161cc83ab0a920214113905f023a08ca042c54907560e64042811d046d080e1768319058a18e434784d2810b152424882031baa13f46ec849f014602ac68584f9010a41b40e08db682f706fc7808ee302f50c060908f8c84070c0477f41f9836a05920fbc0311bbe18dc6f741f583ee34ac69d820303ea36b20fbc1f903ee393c0ff8e3e83ef07dc1028e4083f336846d181f91b4d34ee6958dab03fa36c2695c207040207ec7484d219a7634ac0e181b91a41417e113905e81ab02e406a50b78a0e0792237c46f040e00bc0bc502b892a152c1138f14a0430a2434b4fc3811a3d66076814c9dff11d425b406387aa3c14010806306090cbe7f18eff065d185630a8fe29dd70d5c85b4eb7811a0a140a58f591d6d03ce079815b012e054231bc36f0a0e18da73dc121077610248104e79854604bc75f8853075642140ac4e77830a28326bbc4930796148a6bac0790351355e1b5836501c51a3628481ee8bd3105480a8fc30ae916de7e880d30cce) (q (ReplayFast.packedGroup 6 0x14007808886f30ef47884329a072147420a902d153d08f611e8210861b063482e853914e90c06295830085a3006c00f81331ef9084e0698212858f080c117422788f63bc42bb4213881a1732101c2030ac20a5403b85970b2623c447a841313da3fb433088eb11ce22cc24d8fe11055080e03b88f283ff298c0a541ef881219320f3c40d2171073629580ed0502097c2aa81e11f6d071e52f8f7503b1069e0908fd8830f138c4c2416785663d547b741458c7a10f206ac415061902e606880cb11dd02461a28a6a811f14747fb40738ee21dba038c071068e2952038ca8b068a2a1202ecf8b1fb9016e203821e80a71d643ab85130b2a2944784852f1eba137c2778a470ece29241a284d480670e647994031808a0bbc02f8689086d00be12081ee8003016c01881bb037200bc2688001194a3b947014001800205f47728d14800300cc6848dc108be12ec055809f015e32c46ac8dc300e201140008dc903a20cac25e80d5012100066588d5905e201cc6db804500e230ec61f8c41187a125c82e818f041a089c10e82250442014c6dd8dbf058e0eb411d83af034e17e42fd86090d0a16ac2dd8091011e0ca40a281670876121c0f38669000202e42e1810500b9059e01d84a308c215046e5847d06f208dc1bd8fa505a101ce2448199094e17cc0c340338066059c68480731b8905e6245832b0122139406ac66d0b7901ce25d85011b86027c6ac8071008a13e46e481d1065602442dc85f70d22069a02dc031037600bc02d807301aa059e0bf817d1a2d035601484690976371428082031b8501ce01881bb005e00ce01980d51a11016e01881bb005e016c17782eb00e600ce0be8ee70066325a039c0731a1102f61e5837c80e702ac0578cba80b700c405e81bb00e605f477390b31dda001464b8441031e342c0cc805a80e706ec0be81671a1612240e48cf90146325c014807282cf059c689817919f2074468d849709f60e940c741798442416a0b3c1c7039e07346858d1b042633e205ec031037600bc68480bd1b6e027c6ac816703a20b1c6e48175844241720b3c49f057e02ac0578dc3060e0c6456e40bd805e12240b380bd196201ce0cc8072817b00bc01881bb0179059e01780310376342401480d5815632c205ec0ab1a1101ce0238ffd08d2129a02dc48905de11a48208166806302f46f2805b005e36e47788def08d20b9c773817d1dda0014004803d00663434220844508ee3634659831f1bd200c431884c10c0e01cc6f78a0b033237340c9820d043a41846ef403180623c0a05ec02f1dca36e202dc02f1b72016c0bf8de880b700bc6dc90f500b632cc0178db91dca37941778d8d02fa343418f91270c62130477380091de23bb46f78445162e01ce0ff8ddf03e2083410e8dcd008e12240cc818880b700bc8598db8805f06d40e08d0d005e02ac659402f836a13440ba802f18be009c235805b09f214046f68de70972080a02dc4d118b605d40178c5f05de066c02b81b5038234340578de7060e0c64512402f89a2314c63081b503823434017805b18ba01cc651846f0bde19ac2f5869b040e06d40e08d0d189211ac2688c6118a609cc2ae85ad08ea316c06a843b094901ce01d8c490ad215c4039405b89a2314c0da81c11a1a00bc02d80ff1ed100be01d82b9033606540178de91b9a11d40b7849504e60dec76e910680b706d40e08d0d004e11ac26881791b1a016c629803b06f6328c0fe8ddf017a09cc07184150aba15d20bcc1b503823434624846b09a231846298179040e37bc23e85690b5b00ec817807282f3009c02dc05b02f100be0cd8195005e37a202dc5ed0b5a016c022809f1ab5317e62f8dc0994b36e46e381b91b79328e6f781b51c4d318662381b518b1317e70b81b51bc9317680d8d8c98b737a40da8e2298a7314c0df90f898a737ac0d88e0898a3044c11b446188c2150c2514c45988a36e40de8de0988b06dc0d98dbc988737a40db8e0695d7253c57589d70b2e2fa459390dd17ca30b61e28fa295d73d442cb8be895833f541594ab784c2413a347c27b02521a3a51dd06f147526164c28fe295073b2c200875e8c2f0a0430b4a4d881a033413d82630d2d27fe29789fe948b16542c98b3694831644589432f861e0cba51fc26f056528f606685c8934b10543b0851d207215d401f8f1c930b19747d78a72930714bc75f498181d2167a1bac40d06e904e620680cd0271188e20d840d06c6049c0ec85550c4525b620a840291d303c40ad90ae83cb05840f248e3853a052a426c413085904f631e813c8edb0584843469d833e378234cc2b31e4a3dc2347c0d11fb1131e26383148c7311d42a8463791d2174a306c3a70609182e1e9830a84af04bc2b182a304ad17d61518f628be30d247b7450ba23a214428584028bcf033402c86148b83265c160899c83e70da40f945998b3216944d282791301169613b827f1305168621190968b3309ec870428d958226141468ab88abf08ec0e3820f156d153e07a80f1054d144e52685130862213228ac4ef1de5144e52688e3052a2a340af896d0a2a28f4065826d1e46144c51f4515881e291a289c26d019644b4810827b14a23fb452045059fda132c80e858689ab29245228a4d148e134e53983b9080e07e2248c0ad013e0542238c3b70242034c7ec44679ea63c7c21e445d89d2) (ReplayFast.packedGroup 6 0x1c543ba840704c6190410f406b811e1fa42dd87e500d61c9c21881a70d9901ae0af87470fd20ae4006844d088e005421885b515261b343eb84b700d6422c250805919e516ee047909d011e053c3f488470e4e16ec3eb82d70776155c3ed805b0cea335c7d78ed31db643f43d445bb908e1c9c67b86cd0fb6101c1a286830ef5168e330909c834f0f0c1b08a7b0dfa1f84066877b0522069a2b4c4130ad1158634a8fef0821128e15c8a7b21163532214d11f0efd0e2e2f687f2812317b43eb408f81223e1c04782b90fca1b3437e90a70bda40e41c587d687cf19d402d438b8fc203348458ee885a30d1c07e428f80a607668548d2081cb3c2c7a540919f0e053c04780e50fca0ae481c87e106c61bf4093816b1f5e1f6c787809114e505ae3f28347208a1f82082c4010ae9039685587d68123154c2aa84df1de61fb2047c2b9012204140b5812901ca023c0ec86c32072158436b80e70d823d0c12f85dd1e5210f435b41d98d4a0392047c14f012204140b580e50d4a08341e7841f0252106415c808f207214bc36b86e11da615542ee90cb0da10396082816b01ca02440a786db03b20a3c1688824851f17342aa830f025210642d185dd149608ac3d841d981ca200a082c0e50122053c214810503b220942aa842521321ec420c8711024e200c187840f0f36290c310828f07160f9a214ccd30db507660ae8f4882d7039404887350d4a1ae2072c16b03b208e407283d706ce0aec2ca873d0a5e168486b40e582d6076413d81290b2a429c07282d10bd5039607280e701da38c411587b685a30aec1b383d70b4214bc11c90d683b302440b586b9029e0ae485390390b2a1b5c37083b10a5e155c88f86bc82d71094048859502d617ac38c86e1214e42647b787b70cea19dc13b861d1e52128c3d1416b81220ae408286b72072429c33082630dae1b0c35e8f6f0d0218b47e7410581e238c2048c09119a6109408280e7071203ac168816b0f62144c21483d310321fd420690f706e505ae0488cd3020a03ac16880e70b2a05ac0ec8f290cee429c7b7416b884a17ac29790bd079219843d74105820a16f4082809119a617341de840902d642443cb42d18e2216542dd8718820b0edc1b6809119a602e438890a71ede19e42e3810521261bc2048c5f3047202442fb841f08260b442ab85eb149a1c622fbc5f70b9a293438845f79ee2335c33a85f70b7a429c53545f7825209ec07490a701c9016e1a2805a8123053c2f982b90e7a155c81c84230e6208e437282d103b2104c79487350e5619dc04845f38b2a17bc7c387348bdf3e1c2ca871108d617322f6c35f1f7517ae15c90391039173615c9039103116f615c800d003e006c00a90390e1916ee006801f003600540d286f48b730ae4006801f01b61a522d6c1211eee3fca2b0c5330ac116ae2ae85aa88530f2429990bc829f1c243ee85ad0da60ae40a7880f077a16542cb8409102a204c81c90a7101610a406686770cf23ca42e38f7b1fba1f147f687aa829f1f744f687f11f0e204c2c988150ff60d8420f82bd08260d9c2ab84030b5a1b4c426843314f60e644058f611302053c39645ad8fba0ae42d6880f083e16ec40a85bd0e5a1c242c98813213240e43d585b9101516f62dd88150b5a203c20f83d101e242f42de87ab0a66204c2c987dc8b7b16ec2d6880f02ba0f44078841f041a3d2429f45bb8b5a203c1e885bb02ba25c22ddc2bb06ce16b440783d10b421eac38487dd05721cb42dd880b0d2a03143c9826d1e46103c3fd45bb8fba0aec1b385ad101e0f442d087ab0b761c222dcd08f0f2516b63ee82b90e1216b440985b90f56165440a8e31207203c440585bb8f26423c39645b98b5a204c1eb87dd06ce0aec2d08c8c8b5b165c3ee45ab884a04bc7be45698aae0b422b0c41f079e42f22a3cc53194914e609090011ea5144e29984e5884a03ec85e44d58682428c85243f587f20fd41d644bd87e2397225dcaf504f22e6a25cc4091f891296874813682f312e40bc44a384ce3b140698fda865342441e48328893703ac75a448781e20aa40a9447d819a3f8a07cc52b053203e2237c0d11fe511ae144845e887719a432e90da87df403c7f543dd9dea44ba0a4c12105b23c7c0a442c79d86096a111c50910a105961f784ce81fb10240908f0b1fc902e631b81d8811f005400f80fd217901ce14b8fc280a70b1c05c805300ee0f5c2978f090dd21bac7ae807189f21542029c0b9058e3d8c13a8f090a5e3e1c029854b052a01dc53b84b509e615dc895825d11e223bc038816680a70b1c05c8f871e12155c7b1852f0ac210ec1168fed0ebe088c14a805314ee01cc2a883af0792023c42d8857106e01c488f408f87ba01c4047911f12e625e44b7897500b205921eeca5914e225ec3478aa0811f25dc5248a9107ba29b2038c071150e0d2454840739e1213ac27384230a1e146c28b8073011e151c22d86bb0eb63ef438d443b858e02e47c38f090aae14bc1e985510a3a21641af8295045a139c275808f1f763fb43af8f2b0ec61c6c35d868f0eb50bf601f82cc817301dc21d82c70d4a11ac163843b079e158485888eb1056016405c90390a3a1d84116803f0a660bf42a840b991da23bc05c861488d727b421d445f82420edc887443b80ee23c414a807720e102e605c88e4886f0f4c25a8768874b))) (q (q (ReplayFast.packedGroup 6 0x109415e8367082616e42ab875f0f92100c3d2840d019a047c52f89f10b8a143c79489ef1ed9064e2c987d2802b02840ae801501ba003460f80a7103240c4288879a802b005406e416b87563b020aec0dd084a00342a080f102ba05ac0c983d10a4a14fa0c9c16b014200342d187e482d70374358815d81ba028403587cd07a205744b8806b0fa600342c987ba8143028406e41078a5203ac33440a7882a16aa050c00d0a8201ac0a782b90576165c3dd909d025e15742d582a31d82162c3ed841507320eac26f83451d72056405085a1014e0c1206ec00d01ba1cd42cb872681bb01ac391800d0a820ae454680dd22221a5408885b881bb017408f86e50aba104c15c84110af21cc412e8fc10e41017620f82bd06ce104c804401f8242052a006c00d1f0e0372006c00d00ba037403587cd0e6a041c41287e502d60a843d885cd003e1c420b5c05d00d61f3406e810713062092083c05d0fca0174006873501ba1c440b581070f6105ae02e800d0e6a037411585ef0db5041e2e6801fa11e1e6a00ac4130b55003606e801f1e92007c0a7806b01ba0174083816b0afe10940068451089a111c00a87cd13fa1ec43c284f10326138c38882030db60f5c07888e9217a1d342a480a31995007e06e805d02d6057c0ad86db0e22007c3d8820381d617342cf85ed0fe9007e0af805d0e22056c36d814f01ba041c2bf82b9001a114400f844d0a260f241e9879b01b61e1427887f50196138c1018db482d705ac0af880282d73d24401410780ba0374035810702d6334c3e6416b8bea0372083c05d01ba334c412405d81ba053c15c800d003e041c212838b068a05ac1e385ed0bea01744fe85130ee642641e487a301b6029c3709089212636ca02ec407068a17d42f687f90772113400a87b703260de40ad821f0dc2017438c43798bea101c1a285ed0ff20ee43c684510036134c10f86751f5e42b40e881d3035a373202ec37900b90f1e035814f0fa60f1c2f687be878f0d1426984df1e1105ae06e81070716053c2ca816b0b2a138c3bd416b884e0ae481c85ed0fae29cc7d7816a871701ac3e185630bea201a083c0dd00d60e2c083872322420f1c39e4107829e01ac06e85ed214a0e2c20c84292242041c27287d70fb61fb43d482d7077203b414d852b00b619d466b866907be295a272c0dd0bda42942ca88070ff21edc20383b9043e19d466b8ebb0e31041e89085ed09ca16f40748595100e1fe43aa8407020d16f63f684d50ef5041e02c810689cb139411586cc89cb44842ca822b0dc110a62f687c30f7e0ee402d86751f5e42b40468776871717b4852806b029e137c272838b0e56134c394438b8bda0e2c3f783b9214a053c21485638b2a1f6a214c8070a5e158c214438b8bda42940a782b9207216f47d7867500b63dbc1dc838a8b7b137c2f68a7321ca1df22d0c7d70fc229cc33d8f6e89cb1f0c3df83e7877229cc7d783e689ab0234271829d1f8e3ea21e3c5950e4d0dfe04688e286f3032c3d140e7830a362a06ec0dd100a01ac3e8814f06f2208420f83d121561fdc1a180e70e7203c429286b10a7d039e0b0814f00d61f443c480e7003600540a1809d06c235921bcc71500d61f4406e83790e7204840a7806b0fa2201406e878906f21ce420384d5061e3adc3f443798d620dfa073c08b011a23a439c40dd829e2014187806b0fa2113400a86df01ba20841a2871514d619d466b8faf01ce1e240d3873913fa1ecc0c9837901164014151837fa13e1fa21bcd03b0fee0d7c6eb81850ea1069e07481211ef1039e36f8805029e01ac3e880dd10420d1438a8a6b0cf2171c33a8faf02c61e2407387b306f21e7a073c77301163b4426f84e30b1e20a206ec715100a03741a180e681bb30b41b080dd01cf27b43fb40dd8dbe0ae4006801f103603740668a8e817310247cb408f8a8e014a035c08f034e01ac2cb85a101ce02e44f690ab0db502e61bf80ff01720efc4f68818817302e407589ed0f610dfe1ea83cd078e165c2d087b10db6071c40c40e786fe165c2d089ed0b7a14ec21186db01ce0f1c40c8a4d0cc21cd2073c3c3024e0ae485e84e501ce1cd405c827b1fb2206406290068b7b27b42d1c593104916864f6871086ff0d9c15d83d50b42164c2cb89ed1049023e0d3806b011e16f4410871506fe206c85586df149a1ce405c80eb0b461eca2dec9ed034d0dfe1bf89ed10410dfe1e385bd05721c54204845108aa1134223841506fe0df475880c50a1e3dec2e9860f1d661ecc0d7909c8b7b0f1c1dfc2b9001a007c20a9012840743dc40c41a780d6023c0d38203077e08e42dd841f0be516ee38a85930e310efe2fb836103ca29ec1df85f90b7616f42c986e08b7b164c2de881c8bf3201c2c988048bef107c11c85f39ea215a22dec40f0b6916ee20783bf0dbe206c2dac2c106e5080e0d3806b0e020d840f28a7b0d9e1fcc5268f510e5106be1b382bb079616820d3c1a700d6023c0a781af10421ce43fb8129068e201418784071d6e1e220d7c1a7011e111c22684b700d6165c3fa874d094201ac39a827b011e08e40a78451003600540d78785013a02346bd8d87033e080c15341a7811e111c22684b700d608e40a78451003600540d385970b261fd43a688250cc212840d78785031e1ec40c28e63033e014a0d3c8210fee168c1dc8347100a) (ReplayFast.packedGroup 6 0xaec2f7800c8c0f20d4763895a8bf72e544968375110917e620c90ca81cb0d2407245f7965a2c9459b83e7163917ce1fe903703ad168e00b85a28b7b037c88085bc8ad70d944b6450d8ade15ac28645ef86b20ce22f6c081170d16fe005801d01c5143628682f68b7b075c2f445b98022001407145ab955e23dc06688608b4b06a46ba807b02a10df620a8ee506f90e0e20a838287df034c06588a886fb0fbc1be45a3801202222d0c493096d166676a805a8a43001c80c44cf80ea3c5a252c2c106923ba2244c0cb07861292050c0a11f3d10ee07483bd01c9104654980e287ef0f543b443c79eba0f1a146c28d04da097c496428d922a098c5824131835a01f40d5813108050a2e2cc828d07ee0a2c14b89b087ef444c4d343f587ea0fdc71a81bb1a490fde0e081b51a690fd66a58e5503663a221f9c4150a410f1e1e9852f0ec90d2e2088a691e190c2613680d3087a0c1676c8fe2806b0c14600803505ce0c2461282f1184602d4606403587d60fd401a90e709fa0d2c2ba417589f213ec185403598020c147728c0f004e0fcc1b283f506123094232819b0726285c6098035078e12240ba8a2c878f164c21d8a2a86130d94357430598020fd4610830909f20f1c27e8501184e161c611830506320bb403c43099802308401483f307ea3094184846305de0e4c609803509120fdc0bac1750b0d0fde6048c2105de0fec1fb904902a202d40af8339184601e418c8c2709ee30ac1958ba117a616545e7448987f60fd460e81590912162426782870512261a267cae3050a273a244cc0907ee2b3c4de81d5011a0a746158ba109de2a9a1c9c047091206647ff409d836606dc6334035814a0eb404f8c0d07ea0eb401a80a301520c1404e83eb014a10bc1c98053099e300c62c8c5500020bb4842858700f1133e05280a918ad027604f80a907d6029421780a309ee13f42c38c0d18ae315418d807905da0bac6034079973e2f2c2ca8bcc806b0eb485e83f51dca027c0548053013a00d403c83950b4212be0dd81b318dd02761fb836906ca13e427e847500f20b2c16984cf001612ba03cc36501520fdc1f580a507f6421403c8d7512c60cdc22182d3000a02740a982430af516866138c0f036a014a28bc5170a19162e06990008af3000468c8deb0366371a2b4cb691ff22fe22b2c8391da6219a11ec28b030a08f22b1c1271f810dae1b58ccc8a87066c6de453f81a6032c4474537800e32a2292c0f30e3911ce1e484730a3e1542282c11103e913c6068893688e711d4239837c86d70dac73444d39f7204720cfc177033e38ca11dc0cb1b5608ec6d444cd819607aa0e4c1c903a239b224dc0b514f50e1e78883870935121630e862486d7066c71541f386d607ca1c9c48509a6324a01ac365073a0e4c83f8479006a0c2a242c31b09990fe61fc8fd6872b0e546318ef1190e12141ca90f518c512161ca8c63090a05fc63f4485986e0e546318ee518f60dbc2428c05073a0e4c24f82ef061213c40be8c1489e30d945448bc901022502272c03520fd1186232819708c112160588c4688c3122425343c787d60e4c280842c872b1414278839518ea139428783f907ee0da41b2839d073e0fac1c9857509ee13fc27e8c8518fa0cdc63f8551090a150c289858318f200bc63983c70d361a1c23082e705d611e463d45138b7e2fac1a28bfe8a0b139428783f9073e0fac2c384f70ae913c61f584e50a1e0fe4278857489cb321c272856f18ea0e5602981bd072913c61f583931f2513960298c8103820e5660a80ad188d0d2e1b4836508e6152c2914037806e355a162c3930729094e16282530695013618c804c88a311445d944d3863e323a266c31d1921128e1d98fb288bb0fb419b445195d62faa164c2a7219e0ab20bcc5330a5e0aba024c04902f1013602682ed0c6a196c164417983a601bc0bc444d9a9239340e08ea888770b2c7908638885310ec3c484290f0a165c3bd443b8ef6003426b878d085216543c24429885200341aa90b088530034215878d0f12164c3bd428d8b320a3220fc3b714790f7e29d8504809b11a402643c783fa41421c5c2810b4900be10d802e86eb0edc1ba4379862211720aac56502a901f603e84cc86cf426c006432da1420032124c85f0896258a101c00d1f1d07ae1e18fd883270f2c196415d877a3fca0aac53721d9039620480e4829f03c40328092829721d40668916823f15940f540c18492030442e40dd9aea06a4096815480d71eb43d785950b2e2dac5b48f5d1e1214bc5ac84df09de1d9c5b0834509a62d4a02ec08d050a052a00ac3b506c6106416b843a801b017437e806b00ba0054006814f0fca1f6c1dd830f068a016c33a8faf01ba02343bd40dd9dbe39ea035c05d029e27b4029902706c21bf43ed87d701020d0c251405d829e003400a806b01ba047c20989ed06c23f8453d805d0b262bac3fc86e11302207202ec0dd06c221341cc841300d6157402e8a751ec2091427b857a823f157402e811f13da1c1438082d706860d8442683990b261c6479e808d0dd9037600680dd0b2e168a06ec06b002a00347f685970e221ec43c281210a523e343a640a1873229d2035c0150286003403587bb01421f3420f85930ad21f4a050c06b0f76165c006401580d600543dd815d00d6005405087cd001a03740c986f90d8a)) (q (ReplayFast.packedGroup 6 0x9bc0b8816d0032004c08681170566189c25481ab057e0c1c18a82e5080600d42578394835710341b8837701a61e6204bc4bd04b101c62ab8ef30a5e01c2030c1ab1de2056c04b80a307f6018204bc15b023a014c0ec809709210cc6115800d07ae14bc21184b50a963d9c4ff8369066207b22d5c2d10aae3bcc277800d07ae14bc2d58f5d0aa116ae2ab84f91de50cc600880ef1e7d0b467c3836d01be155c7b182750c6e050c0b1845f0b560b447f6833101a61b0a198cef309de003429788710d7e0ec41e3887110c221bc435808d068e0cc22d5c26f04da213a168c1430aae14bc86a816306da037c16880d30b563642168cf6304ea117c2ab8ef309de003443886bf07620f1c438886110ce21bc168886a8c6f3d8c1b680df045a3fb415281630c6e1b04361c2731b211b06131826d132518de06980cd107116ae2ab8ef31ec6090c029800109ee36622b4c08102790fee1fd8150899b39dc57d429181a61c7a0f9c0e9024203342068637027507ae31e909480670a442b48033114e2bbc4ef84ed050a335c3128a3f154500ce2b48291006620fc43181210b2622a42cb88a50856155c20989ed11423ccc44a808d07321b92019c569052200cc2cb8aed13ba048414284cd166100ce1e182910ad21b040f580331fda1b4c0298a3f0c4a18a466b85c709da07ca019c1eb085616ac2ab89ed0066433c26f80730d86189451f80528da709fc14289a88d87335c7d784ed13b229cc4e545ab84f20a144da41eb931204842098f3307323d8413a81eb099a16aa360c6c30b262784276828507fe014a2b4c5690d8205ae151816b1d820eac0528eac8d831b047a881a117f115a636088a7172a3d445fc81a10cc215a459946c1852229e47a885970da50a465df8ad50d82270c14886eb111e04841e18fed16960a5c3708fd88dd7223c4e180e915aa2f0414e8f730bbe171c58784f120190a4644789c302420f0c56a8b790702335c33a829117821bac5de807300b629bc5da46eb8aae270c21589ed00662ed45d1853b011a1b9616b8f3d068601ca148c88f13860e042ee8fb50522155416f82948d831b947a88bbd0d821ba67f682308d832de433086c116951b967a8907c8067104c01990d68dc313c4587412b8b2a2ff204bc12b202d015604b80548dbf09bc02946d794e601ca369c59317f501ae0358b668c873bdc32146d19e3e438a367cb8107ce2e32362c12721fd12162428ab688a7114c01046098c123782361c59315e11b063608ff91666165c58746c1914e165c447406b80d62d2a34dc59512b51a3e0ad89fc8cdb16544f0464d961e18c62ca8b34867f0cfc006461f9fda256a0d0c61f0b2a068230fcbbf0b222f02276c0e9050a3d2a0f9c9a91e2226720d2cf7505b106865e0859717f901ce5d6807317ca06843264073834a27440398bac834b06845f081a509da2f8a0d2cbad03422f840d28b5903e62522276c597175905ae0b58eb883433d444e881a1175907ce106863113a210943ff87fd084e13b45f1861f170a2c847fc889b01e20f5c2ca8be50a5e3cdc7ae84d703e607b400882028c3f2f8430f86310bea2742326c59517c10fde25a806907ed18c60d08be100e6187e2ca8be486230c4419d407383422f84039859717c501ce30f889b0ffe1ff43188f6309ae2a545ee821b15ca01cc5ac463183422f843ff87fd1e12135c1e384df17ba2f24572808d068e3f1a30fc1a117c21ffc3fe859717c60f1c5e481a117c2165c5f180e91e12135c26f8bdd15ca02341a38fc7222906860d08f8717c506860d08431113506860d08ae489db165c5f041a1834213b45ac8fed0b262f92276c28500a6252475d83ff9e4a28fa0d0c1430b262f942ab859717c2104c0d0803321a906863ff87fd1e9e3fb413a8b85025206845f18949099a2c82170c2e107fe39240e18d2887ff06fc0e08d4485c3354472d81bd1d4900e6326868f00720b8434d42e389da4432170c09b0bde0d6477580b1015a13dc27e833b0d6619c41fe831100fa0e5c1d382e305c21d740c783ff046e154428e8f2b0d7613c43f187d50fb212943ef43ff88f6014c71d847b045a08dc3b985511e5619b4318826107fe05dc724861f19891a6e01c864d01360d6434d80ad09f205fc19d807d051d1af60b9816d03e91aee485886916162c445848b0f0d730334252453fa20621a2278c53f09e220ba34dc0390c9a0d6405685031f2a03de029822703b100e6326809b06b20ea407b84f71f2a023c8598039016d03de1ac809b0bde03dc0b8816d0752193427b808e8d1f193404d815b01e20ea40a884f709791a1e07d822c8d0b41740c886708b47168c51d46818d02165c2ca8af68d032bd42c98af2846708cc5228a411621193604d864d02b609cc33dc773045919e62ca8597104d19b63a287530b2a1d2a326c09b0c9a03ec078822c8c9b42bc13943ff8f1e1e642ca87a08753026c1ac833b0ce20ffc1d440f78136008407b90b50131190687d8a208b47165c2c98a388237168c80b40618236018231cc3e7069222845c684b912a118d626e90391f1200fc3b38f1c8c631f2c3de83490f8100c601480308bdf0af42f7433785760af419b800c8c430aec15e800d06b20cdc272d08500fa0ce2181c4e50605185626f89cb07ce2762251c40b0945183e1e190ee8c13192c265857a8bdf) (ReplayFast.packedGroup 6 0xafa091c035000601fc23580cd006a000c03f8f8702c60db406f859512d2267c03b81771b1211ec772817d1b32365467e831f13a501fe7c38125108a22b409083b104de21e4299887504da01fc091426fa11e21d2092c26f1f7e0adc28785330ece0492137c0cd1f0e058c1b682c30a66037c4d1896b00ee05dc6c48ef10ece09ba161cf8713ca03344d789a304da18dc4eb42bf8b2a2102092c1d9024a2c9a15bc1d90c2e2bfa158c0cd056109be422896b13ae179c4e740e785060a244d54003806a039c0014217842e2d0c13c8abe842f09fc13b8acc81cf039c03b826f02ad039e10b80e684330b5c1a1832e842f16d434788e9011627cc09780f301e2056c30c860107ae10942ca807704de09d41b682b30c4a189c2ff8f29042e034c15b813704320204400421796562ac427184cd03b5039e073845f02af03c40ad822b0552294c0ab900307e2416c0f6821584e618247008dd10abe37c2073c12f0c0203c41eb815b0d1e27cc2da80f3031601dc137821504ea062c30c812f084a0db403b821701a60adc10c85bf0f6a1e2c0738752856f090c08482271b2236f4704811b048b07046884219801a086426d84dd1f120914120856f1f361432122cefd189e36441118202843300046cc8f1721ea15e210bcb27048a2cba10aca3916de2bd459c81851f9e034c6e88d8b0c4e090c87a8f29155237346db81b3026d000e669800283d70c1409b414b9d3e391c0cb8e66824b2c7c2f38a0e800700d42fd814b0b2a000c43880d306da037c4418263024a212a0e3c26303d5052e0018887115a049c13183b100fe08b429981238ece12ca03fc50f02963cc2001c0030b2a000c116845f076e03341b680df0246143c1ba84c50cce12a409385a70cee2e2c03f805b096a0f4c5c8810100ae1da2091c533019a1d9c03f8123094a2c7c516812584e601dc11381771b45048e51889f7179901fe5c584a51705000e03f800306da037c75e8533019a103413980530246174c7a083750a1e1d9c2bb84dd1dda04946d18fe3163605dc5144125970e2f2c4fb8a2e82473dec2f6813680073af41db840d00062bec5ad8b3f024e188c1b98309061e0afc5aa8b63021b12d41e986aa8007071c0018b8680ff2e6c0938263038e13145b7850f0a661d9c1b8404b810218f409b4003876e033420d840d06c627c40758a5f0a560a0c03f810d0b8617142d38391056a11b41618fb10d5a3ca410a8219042e04ec7ed85070096123409281230b0a000c21f84e1056d1a8e136826f14b918de0758a5f021a27ac2e2831b203d17ee60f822c8bef152c2bb45c1850e09f456445b5813623a22d5c26d050e2b0452f459f850a09fc4d7459985060aca2a7c26d095f09bc52c445f84c609b458342b188be0ac425744b390ea227c1848898895f0484206813b0ba6171c7964499967227948478b6e875b26ec75d8b42871717044cc41e3875a12640f1414b81a6052a1b8cb9b115a2f6c4fb8a3883b304841db826d03b106ae7978fe280ff03ac2cf403583561db401a807f0aae06ac2068371076212bc069826d09661a8c1c5854f02420b642e785d31e52335c7a086770b92087c2cc82bf068201745b28bdf219e12945e8806909f20c1a2a7c0d3076210342a7438ba11e0e2c1f589b88a9f26e44ed854f13a912ce257826d01a60dc41d8803500fe10347f684b3135a2af409082d9224a173c7948cd70cee007c02e821f16ba022c5b2834909de1acc5ab44b3806a01fc1b884af01a60cb413681ab211e263439b827f13aa12944e683d506be01a40b3834513b629dc3b48379096614d2257c371006a01fc2ab840d1342048455984af0d462cb41b48b24895f00d4257826f14b512be03f8035134204847f68afd1496335c3128fcf15650dc601a807f0356103459b89e301a609b4090843d0b9e174c66b8f4106e22e647a1838915e601745f9835386a62f9a1b8c035166e01fc4f1908f1fda2db203fc4af0aae1d7c1b881ab006a1ac403f86a304da0fac5c78245171116665658ae715d2153e2cc9094895f0dc42ab875f006a06ac358807f17320fae093837784da05121b8c035166e155c0d586b10eba2c145968371018a27a485d8a7509be17da1b8c3b1006a10347bd8f290cee016c59243539fc617241a98bd886d30c3c1a28eb686a70afc1ea806906a61aa2172cebb0502298a122c34502cd01fe03f8b4104fe2b2a0d5c035035621cc1b48885024e09142098fab112e0c2444e41d988de3dd421e41ab876e06ac1228035081a3fb40ec89ed1e9e0b9413a81e7137227342da89d485cb091401a836d04ba098c7b689b90a1e0b9479a85fa86d33fb40d542e5949a13b456542d1931a09e44dc429189523f8a12cc27f1581091601a81ab0a760914455887310ca034c136866114ee210c451812105b23c7c02e424583560db406f8035019a07640b18fed051a1b0a0ecc5570ebe06ae01a8230827b19dc02d410d881a3d7c79d841e80ff09e413b8abc80c30a8c429403585a210c416883d70a5e108c1b685571ec63bcc27784e709d608ac2d5803521aa153c03884f704e60182038c0130aa2080c27983eb0ae900d62ab8ef309d6139c2778f6304ea0f5c29784231d8201c4287854b09ee13ec04b82450ae2103403b826f0566189c794803500fe04f409b8121052100d60b8816d0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x16540ab86970aca0eb2073c077026e075c07381690b2a1cea0b4d0390a3a3b9415c83c91f3610547c887610c6a04442f483e907fa10042ae850b05563d140ab40e783ae039a09bc07720720ae41e4851d1f3610547c8876102c6075c880900b0c6a17a42de855d09020aac7a2815701cf16544d140778ec240e428e822d03ae3b9403b90c901ce04dc155897f0222055e70a8dbf03fa37ca09bc51d0aba04940c940e78ec203143cc8afb06520974791840f164501de0eb8761018a267c4f2826d01ce01da02bc003006a015c115816902ae015c09b86310b2a09b445483ef02bb06940ae413780e610247f68f6309ae04dc13a800d057e44b41614169842a055e02b8b3113ba04840b48bfb0512055c13681ec82d3135c0ed8bed15da195c2f2805c80af080c2ca8203045a085402b864d04da448c090816916d5015e1eb852f1ec63c2426b90d709ce13ac00680571e563fea10ac0730cda1cbc3988f0909ae0f1c30a4203966227745b3826d05c907be140816883db44b40f0c40f00e5076e40b85cd1e12135c1e384df17da1b5c5ea41d78a3a0f242978f0913f244aa0e2c00d06b20cda05dc3c90a3e12c42a8406b86862a7202bc07308121cbc3c0880902420da201accd3006a000c02b806b0b2a07143b090390a3a01c405d815b01ae3b9411581ed15f609cc70640bb838a1d8481c82b90a3a10541e48365084a0c4c8808877002202ec2998767040611cc4d283590be507162ca876100e208344bf841507920d942bf84251d7a03cc0ad82a9064e0852079c20d045901c605380f280d7000c01a80ff00ae0f241b28425082a14743b09039077e0c4c05d806b0a6611cc2a881d705f22692035c0ff0459015e038806b00ae16540abc22b1149015e2ca8057172609f459880cb00e6103c0e340718b2a01c209bc263043d01c602b8b93024e098c2aa8a331662078411e8aec80af165402b8c1f16cd015e03880570b2a0a0c45285b511d228cc5f6808b15da3f3c0c284e30c4a17fc0ed405780ae01c613685951661015e14180730b2a2cc4065804b154100d66698425000601c42f581c500ae0d941e48761207200fc079813702b608ac01a41378ec240e401f851d082a0f241b280db017608b4299855108e60be453440f38ec240e401f841506ca09bc00e82172201015e03980f3172e098c02b81571151015e59a84b903de0d241a2805717ae10dc5f840f3825e04dc0ad822b11d216d40798a3503162dac5788bf1030a0d140548dd6826f22a41de8b3504da0fbc09b8fdd183e2daa09bc5c51e5204dc0408aa4838b17ac2128bfb10462fa43b0840f018a09bc5cd82631ef63ca431381c502b6053c13a82b2838b2fa42078761018a3dec2e985c70b9e3ec481c803f0a3a10541e48365115a2ce418981c501762dbc299855108e60be4167426f8ec2147420a8365084a04bc2ae8575097e18d210bc0f102b61864212812f0aba16d4079840308a60c520e2c277070d01c621280031ec63c242ab85f5054a085c039806b065a135c0e2826f057e3fe40f082c301e2056c18680711eba1a342a5816d1bf21d22038c3d709d614bc2a8807106610b0e26b8f0909be18e436a83c711290afe26b8f0909be1e5459483c707ce2c62137c4d71e12137c3e383c70d9d071626b8f0909be3d8c13a8ebd102e2fb41e38bd514e6071432b421f84da2c0a10bc5570a5e10941b283c90a3a1d8481c8cab0aa229a417c80f10245076619c800c83af156c3b0851d07920d9418991010176075c7c484930aa105162ae89a48247155c3af822c806b10941548217064e024c6e987b50f1606143a94003806a10c401a8413000605147d581231086225c09081d8835710340d541d983b22272091c03508263eac0a280030562033436f812300a507661848872828b3d4401a4123939a048c4ea4035806a16540018145006a2cdc5cc8555081a034c7bd85cf0c3a09f457982df00a500d601a8003028a2e7459d8af704f20faa0a2c1450b2a07640a2821f000600d459d89e701a609b414282d91e52189c51f8aaa83b3000c01a826f028a1654001803503b20afc3478b70857f07642da80350006051410f827f0a26059a0ecc035000622bc0ec82b7983e2dc20ecc0350006051459d80d30c6e2faa0a2c21f000600d42068b3717fe034c1368287028a278c09081d9087a22ac2e785d319ae3d0402e8f4b17e60e241a94145983e000c5b680530006087c01a8bff166e16ac455852b050e09b451f81450c4a0f94356858509c616d45f9426f84da08ca10fc21f0b2a000c579421f800600d457b407f8242049c4dc401f8242207c410801f00ba022c5f9835905c6116c2748310800701fc3528002824702040f540038246000c03f8595043e0a2409083770456087c1448afb1d76335c31284af0565087e115821e824b12d43b383a70249087e2ca899f01ce034c1368076838b18b4159407780ee012c4e9412580d20d7c305412380fe000c01a822b02461a9424c41238456048c35181210762103409280d3211e10f450985d30baa3ca47a085fd0cee172410f8b5f14ca0c6418d81770389049657f8ebb19ae18947e78ab482470ec4115840d134626bc069826d131e167c7e7862702ce3ca425481370b920c6c4eb407f800600d47c3807f0246049409082890b2a0ddc43841259f0e) (q (ReplayFast.packedGroup 6 0x4ae70482451b7901fe6d18daf0382340a02ecb0b05822c2201ace4d1a9206cc743401f8ec22c3a001c6df00ba04ac074807f0006155c29d80530b1209d41ff8f4a8007017401a812b003e000c2c98053046612240408aea8257055c00f80030b2607dc0958ab113162b2457a85570ebe057455d412b83ee09cc02981e100ba03fc00f812b0aae01fc1ef875f02c61a744db412b80a6000c2c9805d003e00d4119812b1736032c0e383db02d107de001859300ba03fc00f80350aba07dc4c5865315e907de02e80ff006a1ba4001859303c201741e1801f006a08cc4f280cb03ee307c5b741f784b23f720b4c27902d1078600f854e833f382c0e58de082bb09dc02e80eb00060f0c0fb405d82ae000c2c9805c8277416c342405d82ba017409d801f1fda3af209dc13b02420174136801f00062bec50682fb1561057602e826d003e2ce209dc05d04da078400f899e80bb01fc11e805d0a76048400f8fed065a29dc09d801f1df604840ae819f0242007c0ff8ab1011a2caa0aecbed0b962bb209dcfed1df614ec53b81ed0f06172c406405d80fe017411e801f104a208c0908af5218e07fc159808d0c4e2fd4794813b17f6067c59c413b800600d40ae80c50276103c575423d80fe078400f89e5003e07844cf8003003e078439a87331fda07b44db856313b908a605680ab0239087e03490e683c3000c2c981e0842b003404d85ee83c3055c02e81e102b62a0c03f41e180a6017400f81e102562e6c0018a3f0c4e3ca43628aea83c300d40a8c68f045d0406051815080ff00d4117405d8006164c001805d00fe04042cb801f006a1b6436d888303c207b4019819f10e1078600f800310ee186c4384101803e000c2cb88ac80ff055c00f8003115a3fb403f405d803e000c2cb88ad042a210200fc0030b2630b401a801f08263f84019812102020ac42098fab10ea21ac215886f10c201744364093881a078200fc01f1ea22a344f68161043e30b401a8033020220e41c58092843f2a340b08f51043e10ac616803500660d8c4f681010006264c41c899713363fb420c82d71322041c2e18a5e843f3d444d18101985a00d4080819f086200ca080c01f0862087c2098003185a00d40198fd10cce169c28880d3076a1a7c7a8883b1f5604044d9805912c9087e0018c2d006a00cc13685b70dd2000c57582178102014a02ec05d011a012e02585e0842b00d453c414f82b6053a04bc55d012d0136014804c8127103404942038a5a145a0d0c40d083d067e86e800283270d441bc41578b2e000a01ac5410069055627584e709de003422d41379e12139c27584d7001a3caa01bc0371df1041e1e181068257170425d4093876e0dca03fc5410461012e7d3806a803f164c001c01f006a000c209804b1fc200ca025cc2d003f04ac01a822f006a000c025801f13be198400180350341007e01a801f0006012c5ca812715de01cc204859506d22ff45378bee8097012c07a807f02b6019409b832d0a760a948788092826f00d400f815500960f2c03f815b006a427411986790d02053c13c821b033e031405dc0c3026d01fe00f803500fe1f3c3e881ed02a901fe01a801f051a01fc05d8157065a29bc0f687370f0e172c4084157806a007c05d804b00fe10240ab8595167620a4413819317ee0574062819f8812071a0aec365079603d41018359084210544fa83f30a320bdc22d84e906f216842814157806a16544f341558b2a2e72095c01f009600d40018bf91042207c5cc812704c62bcc13c81570256278c0f68bff149e155413c8cd70c3a1ab47a18f5b047e0e3c0e88584825703d45cc8af30796056c59b8a3704e6014c1be85a5033d007e01a81571fda014c119826d02ba1a0400f84090b2a279c09082850ad22faa00fc12b006a055c7f680530d02157480a815502ba278c86383ff003d080e210853d2215064e57b836917d50576025868f02af00d4117406b861e01aa095c03500062fe42048073009604ac5b4868f13be04840d0858f09de2bbc1b48bee8257000c01a8bf9025600d40018b3304da012c35882e513bd04de078815b0c32134a025c035026e320c025859502ad012e0258137006a2ffc4f38b3b04da032c0ae404b826e00d46418137006a08cc13680cb02ae10242ca804b173a3dec79486270d0209e4159404b806a04dc0ab85950466032c13680530d0200d40c9804b17d5064e13f82b682d3049c2428a3e82af00d409b86810466032c1368053006a04dc5ff828700962f9a09bc003006a00cc09b832d02ae1b740f64157800600d40198157026e0cb47f681930a7605a420485570b1209d40f68737225a1e720f6cfed03b709cc06a41a5845213fc1b34193806a097413187cf01a905a601a815713c622ac001803302d22bcc2768cd70c4a0a141594169806a207c410825d01a9055e3308137806a08c2073c2bb057a0cfa05dc27b05a101de28e8761082a3e442ae86350ae900d67c3803480af05848664035806a015c1e484150a3a1d8481c8f911f360ae401f80770a6608ac05d87671e3a16f203bc761018a01dc20480e7026e075c2ca815707361ed40b4415783ae1d840628aff0f423c8c12e8328826f039c03b840920720ae43b080c5079214747cd84151f22058c0eb910120160ca431a825d0bd216f416c855d0902173c1558f4519ae) (ReplayFast.packedGroup 6 0x3e007816f009a00d47f480af0156006c31784fd09ee00c403f82cf07120d440cd807a8063013427b800f006a00c419791211de61004110818b054e014424840318a82013427b800f006a02ac27e862f015a3fa40b7832921020c341c5838906a200c415d407b833e0e1a01ac00f02de013413b80e7033e09dc029804d001e01ec01a82e480f719bc1b881090aba088410e807b04a900d613b80e7009a136c007816f09ba3e2419481e900a613fc27e8e3b013a00d416181910442089407b81e30b060e5c1e9867105960be41d682fb03aa2b8a0c8c19120ae1a1430582cb075a01e4188831506360aea188cae1068a2b7a17dc38b076a0aea17cc0b101310b9603f826306290b3e7268d6f03a238ca161cc69183631da15dce9d1afa074473f41a983520d241a28ba084f32ea42c88ba684ef13dc026406d80da1c3a137cbc3000625720fbc1f7138908fe74f8ce305de3a5a0eccf2b0ecd01b600187e280370aec15e81d8801f013427b804d00da003c0b8819f00360422031c3db08a2164c2ca8be6801f013423d804d09fe0cdc03684c302e21374137823f1f120ca481e807d0212192c031833b001e001c2ae82e505a60dac13b903f0aa215b4795849d073a0e840984277867e0c1c1da423f80a60e1c19f80ab04c608fa137c4fd009907160e2819e84c70afc001808107b501b603681e988f601320e4c003057d06a65d28343176d068e131849c813b0e5404e8c1880ff09fc03f81a4833f18fc53a40f79c8639f40d98d3e81333114688407f8f061de42cb878680db013403f806d00060b4478481a50e96165c3a7406d809a13f403680a3067d01fe036804d09fa028c19f819f140101b60e48063809a018c1c587430349018e02684fd00fe0cfa018c0311abd013603680f7010e01b407b8181009a392c12481e906e209dc6c183df00c63a9428180b306be339c167819b04f23a6a031c06d01ee0dc403e8249038a01346448c8b0346140482a8099001e01441d281a9016e1dcc0b18063096a14cc1eb83dc80c701b407b9055001e2154008849504ee07a40b784b70586018a0eac22103a9013603680f70302092402981e906e20f7c13b8087009a140c057835f04de0de417082cf05f20dda043c497010e3e5213bc441088609dc0c742f985de01e418f8d23033609e61c38541006109be0c080af016609ba026c0f700da09240f480530302140482a800f035a21542218279074a0de422682fb009a0b0c1bb427980da03dc0d1805303020be413740f784f203da186ccb70a86381a17cc0ad196d0b0e817857a81cb0ee407242b79d0240a46a1426f998a070464e423f873634ba0a5ceed1dce110c7ef408f89e221a203fc0b1072101b6113857706fa05c4047806d00fe04dc15b8003143e28645008053062202040a58a190aae15ec20a83ed05f2350c53e83450ce6286a03fc06d0aee0df4047838705a214740018a09143a034c1c58053062201fc50c837b0a42020417c8f9501520c32036c57706fa05c4047862100a60c44189806d026e0f7c06a823f04de000c5688185168d08fe17c831d205a3dfa036c31300a615dc036823f05863f4a189c50101660cfa161c4f9067e02c4095423f80060c441ed80810736140427c83c880db014c18882c300da052e27d80a9062501b62bb82bf0a36014c18883e909f240747ca814b05c20e6c2ae800700da08fc0cb857b205e39121e4c2bf0006140c1ed82f9206a0c761e489fb07de0654725831d1a450fbe673831d19390f6e5d98baf0b222ec21bec0f7011f023c12c80af015a02ac2818f8318e201d42818577011200ec2a5902307b60df41b343db87b60e1a047c08f08fe15da1f5cad7000624021f4c5f70a05023e056808e87930f2467143db9ba232dc0ca8dbc8793391c0ca8e6686d73a7473281d31af90b2e16682cb000a11040c742e585ca399a0eac36b1d4e36040ea8e92875b0eb474c82f119c10ed651383ad85d60bb4672439b9a46065c6a2435386a63a921c8cdbd1ba2065c7034279815a09e21c7ccc519ce06d466a438b940228142ca8a0287133a9c74181d11b010e1e2d18640862b352469981d119f5067e052819e85f30be475083151a8d0df61cc860c86d70dac0cd8ce9194e075466f436b9c9a35bc0ea8e42867f0cfc1b543799b0633ec0e08d6e86ef35040e08e4486e7070469f437183160634007907686270c3418981c11d52074c6c143678b0e44a42654311862239aa1a9ce49036a3a0a19fc33f032e0664662435199aa33a40e88ca6867f392467281951cd1067e0cf8dd0865f0fe421190c30b1a0e64193431586363a6a189ce4d03a635ba188cd2f038238aa186cd4903a633ea184cea105f7391c0e08d4285f3434418e83191a8107260e48e6d1cc207446b941c985f207240e58d8485f33a1c0e98d7885cb3a8c0e98d7e85bf15647cc848e85a3413446942c3920224142ca88f8857f41a415f85970b2a258215fc95d0b26257a15bc8df11a6165c46e42b187ce254a13fc68115b509e60ab805284ef003c0d6426f929a24cc2cb894a84db427441287e50b262082131c3970aa109662648f82848b1a24823423f85d60c6c23185b2847b2d3456b8185143d07fe1db846e83ef43245e2829b1699078620990c0838f253c160894682d3418c4df415d800236620abc0011c11))) (q (ReplayFast.packedGroup 6 0x1a5408883be81230cb410c401b84ea29fc145400d801a0af422a8459088e006c067867302aa155c53090cf04ea0bd40488003003e1ea43ed87d70e4e039607680e48123024438a85970df9033e10c801b801a10ac1aa89ed109a0f4410f8215001a0d5400d808b04221bf43ed87e10fae1c9c54c80cd019d087e04880030b7508661368091801a0d648588429042a0864048822104721f9439386fd053a03a410f423984320cb43f6422184320cb43f682190fca086436680910432003421482150842426439386fd0f520a74076821f81ca1f6a048c091043308642ca82f48433000c196871884231b3400186b6835f000c45b828511ed053e1af91188267141470640f58a7603d40d790f105420a942118557003a0064099856b059229dc2634145919a053c001814483db2ebc001894a835f06bc0f641f196fa077e001892c83bb1e3c00186ee83b71d1400186e683a709c4132826b1251072e0e58e2903a235aa0e5c1d3039635b20d4c1ab070d06764b380031161061e5008003119502f67d68a690179053e469825f11a105161338a148273066468f4123810205dc6084021857e008411940f9982e319206cc8f9127a0a7445d40d781ae06fc0de8d1881af34240e18dc6813331148128098819f0a442ee40c789523ca409c83170341029e0908ecd1ee5021648b801f167101e606780c70b3901c686c88d880c322e40c288b480ab11140f84051946e007c46f40218042003a01fc5f10956128a010c27100a5007e01f801f02a2008401f8055084e000c3dc87bb03b641ea010c02100aa007c001807100a2048c277806080a301c400f86b10006007c010803f00e201441dd8bc1162a0ba47e8851111d21a3c32e84a901162d447d786a10a8a127c5d98a8100d60b5410f8ba880e30154213831080a31ac45e3403f8042015400f800300a201c409790390ec2029c2fa803f01ae1fac0a740718006075c5bf4051803e008402a800300a217d40918bc111d22c54069807100f22ea2038c08b177608645d94051803e008402a80030f7201945bf402180aa007c001857f0b22014407c808500e21ee401040858ec2036481c81451e3a021207cc15116f9014600f8055084e0c440a8801f00a201e6034823913d10146213801f00aa15fc1888591000603e403c82790b6a01441f382e881f3000c2c88bb100f315fc03c40a981a6129203cc003003e015421383110b6a088406289f304ea23a4045822b025e0aec17e807900e62d2c5da8ba305062b5450e80f900d614ac2718655030a0f94327865704223ca430281df028207740ce8efc80f3007c4f98275045623a482d808b0b6a109c0018187062a02a42718079130a0d1c16b8a190666195c30284d881532e845d58a1b03520b040c280a91ce90c565698acf04322b420c3cb49168a2ae40c38b468623000c0ec8b0084730d7c76b422187ae03c40ad88e9014604720a7c0f102b61492091c5b516fd01562138054810b10543b0851d045615d42008111090d01961eb81370a5e135c188855080ab08e41398085001d00864f480d700d242ac078815b00ca0f2c30c814f00420884091402180423c1402a4123884a416c1fd8326803f048c00f429583ae08c200fc22d183e007a03cc427175201e456784e300b606a47f8401f884e007c0ec8232803f109c00f81d980060a54139819384e2003a00fc533062a000c3c7801f03b22c3c0c98b0d063a1d9c2878ee106470d14585431d8006109c35d419380061e3c3c88533084e026c17181930d75076613983288327064c0ec4315983e000c213886910f6099c139800e803f000c06280cd003d09ee73c827a81d70d0c075421f87aa087a101c55904050c4e0d58f6c862312b4198430d880e0da2163c567058d0506001814085f709ac15942f9923a246c1f3891e85d32eec2c88bb882070d8c06681a10cd20ba408142c98aae0b2453042f58e22000c3f242e5969a000c49142cf918e000c4e442cb938a000c46142c38c3208547dc42bb8762414a141cec900e502e609080b884f740742d283ab06cd06ae13981ab08263f841b090b10dd109de13d869881d70b042058282802b03ac294801483573e1c0d542559e3e3d4a09fc6630cce191c2ec832307c604fa0f9c05903e508fe062876109e107ce1e0864305e907ae1e08254835707ac11f800304ba104c0d58c2d177d06ae0018fab174e3f844498bb1019a000c0d58eeb177201444c241ab835604844e341eb882608fc7f081eb185a00ca0f5c4131fc208fc12e81f308263eac7f0800304ba3d4413b808f03d6020414a408f86da000c066808e84ef000c444804d1e8e2c220f9c00311163d440f989be847f08fc13b428385ae191213bc94d122a104c7f088331f5625141e08f51118a30b44ac8255881603441608a6708dd08fe7a884131fc230b411f859308a2245c30388c6847f24cc485893711763b1c417422591fe05ec4a84207806625620f4c90302f6254a0f1c49f0a0507563ec80030e05067e4e18003118101364de8003117900d601a804c832315f46ff82071b7503de0018289050622e2073c28911690276019893680ff326465081b5193501ee0008cbc80a341ac56c4035806a06d40d98d52809b3a3c69e81c11c7900d672f81bb1a59003e0f4800f009a40f4029809f014a0262018c3ad047d) (q (ReplayFast.packedGroup 6 0x3466208c3103f63132048c0911c72070469c4091836a06ec694401b8d2202440688fed02e2006c115809181a2006c04880ed03560b94001800b0b2a040c49340ed8122000c0d582e50b2e2492068c0ed003609d406880030b2e24b2076c0d10006165449740d1800606ac495401b8356034411c80d100061654497855701a2050c00582c90036137c27780ed039e04a4079888110fa0f9c43f4129958a2b1c1f38ac281e703a4042855701a2097415986250c52335c2e389a5222a07fc5c640ed8b2e077c068c09101a203cc2cb800301da3fb40eb892481db002c0d580ec81e70344048800b03560b947f680ed80ee0722068c0d101e63fb40768289000602140d580531062255c0ff85c70c520bea068c0910006002c2ca859701a2157449389251e1214540e784df05f1034600180910b2a04a420283b1010a3fb441a8fbd03fe034428785c5095217247f68003035607240e385330ecd04a630f892081e702440d582e48123014c094827301223d8c120800b02e603ca048c0f304ba0214048859504e604a41408003001601dc0f4890502f60bec4aa862b0e7e253c2f883f7128d07be139800b00ed07a613981290122000c12e855d043e14541124129825205c60d581c8825309740488597000607a42ab825d050213bc2c383a70ce2022c53190f282073d8c1208172817331ac63683271c590246048820d0286002c05c82a7055e09040818173041a08ba081c0850502083400181ab10620bec31485c703fe0a544ab40ed800606ac4af40b9841a08bc00181ab1ec6257a048c1ab07d614ac076828104ba16640f7862507ca335c7d886ad1f9643ca042c1ab012209cc05c8265003e05c4090808504ba3fb457c8053155a040c88440b984e6002c0948077010a014c58a8265003e05c4090825d01722be47a981038bba3ca48718b0a8173021458a8265161e0ec400f81710242105c12e8533045621a407480b903ce13142e785d30b02143c2e38f410206095213bc01f121504f61d885f9027909d6005806484db14bc0058f0914ee073c26f8b0d16160f9c5844265810a242a12ac767161104a60d58232810b04a40d581dd0b2a02120eec597000624540058f0909be135c0e78911121a0f9c487412982aa05c400181dd121204a42cb891504aa000c26b8911061a243a0eec00303ba09562ca891683bb05c42cb8003122a09747f6890702aa05ec26b891082e306ac4cf800b132a16542cb89a313423c240e784d709be265c4cc83e7133505260b88a6103ba3e6426481490b1109464848003160108ee5bd8239800624aa098c2c70261088623182ef0725087e34d8936843306ac28e9039205a0d2a10ac0ed0bc508460bb820f8002371a05dcda51b42083c6cf400d801a02ea0eec00d05bd076600685d080ef003403b41d5801a14320e7c00d078d073600682f681ab003406a4173801a2a520b7c00d13fd05b600690be82cf00343534149801a14d2099c00d08b504ae0958e5b03623a32095c1bf037238e200ec309003a06fc0e18d2681c726fc00188be81af346c68681cf1a25030e80182410185025e00c864b0131007672c81bd1a9d006606b812a802706ac7b5400b802607543d381670fce1e3c04b816d003a002c0b986fb003e1c9407681cd02661f7c07183b101a605bc0ec87eb1ec609d40a480191f41076637d80d3003e1c9429c87d88267073400986fb012e007c39281d50f4e059c3f3878f02da05cc28e81d7026609543f5416f803e1c94076816d02de05cc3b08d8f1b1636243ef81fd041e0ec47d041cd80261bec04b801f0e4a07543d381670fce1e3c213801d001605bc0b980db047e058c0e68d8f041e362a0eac01302ce1f9c3c78097084e05b400e800b02e608ac36483bd0df6036c11f801f08121c940b18ff504ba16b20b3c013012e059c00f86fa82cf004c3c78097084e1c942c887eb0df607540ec81211fda1e9c3bc8053221209c436841339f5a031416c825d0265006612e850f0a09004e04b85970b2a000c38b871303ba07d47b182750006135c3838097003a002c00c801303ae1c340b3834503a907d6135805282c30664661409780da006400e8013001607d400182110dea07740b086b5012e19847f686e304721bda108c1610356025c2ab820d046214bc1e784130af613d4426416182c207720fac7e304221f8c0d5878f02e205cc0b081cd03ea09d412887b882c3058410f41f58f1e1bec1338171003a002c0b986c901b608ec0e6c6c90f1e1bec0e6860f0fcd025e04b806d03ea0846392878f02be087a0fac06d012e1bec10a878f03ea1f9c209860f1fc21b220fac0970f1e085403681ab02da00740058173039a07d435e8505082107d604b8215039a01b428e81610421073637d878f003a002c06d86c908e21d843ef40978432085403681ab02da00740058173000608840ee86e3012e036c35a81f50a1e3fd433f849b0e15025e00186e303ba06ac2c98713216208ac37981cd0dee13fc04b423984be09da110c0030b26334c389421f952606ac0b6801d001605cc071821103e9085610a82198fd6000c38b421582e205cc03681ab04ea094410a87b905261de210ac17102e606ac13a8251000609f437b421188ae11247a4852282ab23dc0018aac819f157426540919622000c489400d81220ae400683c51526) (ReplayFast.packedGroup 6 0x1241eb80850d1a088c783911d048e0904008800901de260c7f5856f00a6152c11483f501f20194777908302ee0a4c058820e805f0034024815b005d0036139800b009204dc28e822b0a1e0f5c0298ef10126003403f808502ee0154030800301a62f044e182a106022d2a030c2af01b2018405c4055855e02140d5825d186630d41058da505fe1844032805503ee02ec2eb82d9134d024e02480531de2002c09b856f0a961474115850f010a09740628113021616e40c5807f02ee082c30885d70cca024c09789f30922090c14940938356097415781e300ca01540fb82d91f9a067a03fc00b009204dc28e822b010a06ac12e827905a2000c00f8a23143a2844128896680cb006c07b82ce80ab24f448c829b11750126029800b07ae019411581ef009201fc02a81250006021412e804d17462d141288ba880ff08ac00583d700ca07bc049808100063e6c0d580f1039e05840928491031a01fa049c1ab03da007c05f407f810a05dc00181ab00fe0154078815b047a09d468f407f80062b3c5d28b451752061414c801f055e34c202ac0bf012601fc02a40bf8006021412e807301c62d1c1288bb280ff000c040834900fe067c5a58bc10536039203fc08504ba034c160813f1fc501560018085035627145de80f30242034c18281408093014c139855d00160f5c0328f9b045606ac1688049017e0eac29681cd020a015404281770922056c4f988e90146063413a824300fd01560d582d1010a05dc139818d02f203640308e2d00aa052c12d406180c20a02024c08500a606ac00583d700ca0b440bb81ef1f3608ac0bf84b50d5e030c081821f02ca44c408b80ad016a029427c84fd031a0abc06c8d71017234941128e510092395a0b2c17f010a06ac00583d700ca0b440bb8111055e03646df40c384e612c42a4800b07ae3e6c0e780c30222294c1208243040607540b381650265030e07882730016056c08e80c3040d04161f8810482cb13e40b241038356040c16542a19312006c56a429599b206ec64f429382ee01fa148c16f19290a2e177836f128108f60b0823d003e0a02144c39f02610a1e0d58003003623142cb82ca850725640018bbe850324640c288f880c3000c00d806084fb2ec4001894c84f3287c00188dc8263090c123824b026109460908466847f000c11f853e83c709440f1427793fa08c20dbc8550af506c61c781b7037e06c466d426b84d6016a13ac3d721ea42cc08e425184a239c40ca8cec84a3066c12841978336065c6684271800607ee04181fa83c7078c729426d800607ee0f588e083c738b40cc8cc682cb0fb40b241bd837a078c0e181bf1a49078e1b98e4282c307ec50f409189a2078a03fc26900fe02440dd81611c5109a67178e5b0332332203fcd291a3e066403f4265815a10d20f0c1ab03c103260568ece81070f3c0058064805700ac2d880830006032436586c70b350956138805a83fb347468481fd1a1d05660ac8e06837b39546a581bd1d2908ce6f38e050362370a110cdc51a2e06f470341dd83ba06e40df8e3683bb3a2c0d88e58836f330c0dc8cc8835f000471141a39a9e06dc7454159988637a468b81b11fd237120aac1551a72070c7464155837206dc6a840cf8356104c067412b82560d4a0a6c09b121501567738eed00120152067c0cf0af5043665981b1196101761aa884c80b7026c02d89951ea209dc588405b8136242c042805d01362c44005805b029a2c540ac8b0902aa019c586832309a9019e25a83d306521da4086806721d5056604d800b00b6021402e8b11029a0ca45878b15161612942f8808f0cea08ac66b8f5315f1053602d805d013609b4588405b80ba0484042800f01362c440058b1304660eec06a8b0b161e056409a805b161200fc324850f161a15dc09ec4ef0389016e04d8085001601741198b1116260354587812107762c2c0a68b0d00b604f41a2867507c202340aa41598136021400580d5161e2c2c2528b09029a2c341a282170d1505360b683ed0ce5017604d8361086229ec585890b10d22c3c090808f076e014c4f6808100ba1a4a096c30f068a0a1404680c1029a40441c6911a8137000c04d81591225026e001812d116e026c218882d121e10ac48889ed121a06bc02588f682b3077404dc003122e165404d412d800604b47a88912825b021400184270b2a165c0078917122a17d40bd8052813707ac4894039813605643b5812d0071039e29881a281b3039c06c416f80520882032c55719e204dc0b78ef30a5e154427985770482086c032822c840f03c416141eb9f0e07aa025c08d009507ae0f580031ea2164c46241eb8b26000c0f589ed128907ae001843110660d8453d8207129a07ac48a404b8096445a129c3cf0356004c2bb8f9b0ab20732128c197199d08e65d380031289039e001823901ce241211cc285050e0b3a112ce731caa065467741ff867a0cec1cb8f8483f7007c46941e99276007c5e141df800623ea0ebc0d320f9073e09782728323000c46e859711bd05ee0e9825104d209844854153934e3fb44d840c199ae19d42f08fa700b60e1454040bf8c061542016c2eb005a118c18d8252805f02fc28480c1005e054a0b9c191211a36720b8c8b10036234a0a1c1ab20cd04a612082aa8207006c49c40f38356274c00d8bae81db30f461781fb1895)))) (q (q (ReplayFast.packedGroup 6 0x3341608119842e1a4a038c8d300e207ec46f407191a609b446b89ed11aa076c18981e1018a071409e850f00e2236a08bc099063e01ba08ac00b026e0042089c1d3007104462138062821f233c0018a10821724cc00f81ec820b0c6c09a85c8806b0c9401a41038006250a080c03f040a1292018c0f10b49000600080308023000400840ff80020cfa017c001005d03e6000822080cf000403340f7800206c2079c001037903be000815881db000409540e780020522010c00100410076000801c812f000404b40e58002064a070c00102ad037e00082e081af000425e40d580020ca2068c001044d031600080d48187000412b40bf800229f205ec00102d902ee0008c28817300047fa40a98002351204dc0011a8102660008ce08127000473f4089800215ea043c0011c890216000828e80f700046624079800232ba03ac00119d501be0008c9c80bf0004723404f80023a02023c0011d0501160b1802c80870004119402d80020262015ca1500062342014c14d0136007c58840278fce000c3894025800234bc0dd8e60804700042fb400f800200940148ce700463a6c007807f1d420bb482a8307004e027c6a3831b173e000c49f402780020094007904b1d52063c2258023005201fc82a83071d4a339c74d8ea105da360c171832b005a2b7c6a381d11f063a12007c00100f600040148ce700463a6c75082ed004a013c6c18043056a003c0498431084e03841d28daf1a8e0c6c0378073069a18cc32d8659087201e40154023800200a467380250046011c7528ee5013e02bc7258d831d42009c0cd8465008a0bc402f85af0cd6129c24183a5031d011e03f8023007611d402340238002009403f80231d4a11d482a8005008f024c1694023800200940118d831dca09241474023800200a46738ea105e2351c0118025008a3b94725828f03361194043805f048a3aa2014c00100e900960008e6b004a01d46734025800200940ca81991c963a9463885011de23b940078d471d423aac74d8427063611b431940258002009402382e700523a6c0448ea505e20212044c07f01261aba014c00105da0212012c0010052009c0128e9b1c9636bc24083d8808f0004023805f0b5e19ac0448ea502de118474d8ee51c95024e00080a88113024c04440a994f6003a049c001096a003c1388a168113011c02f85a90982000427c800f1d5210c42458235041a0622042c07b1d4101fe000807b86c2003a03ac0b11c11018e000800f04be026a00cc001003100e6000800e806f00042a34035800215da00dc0e90cbd003604681468013165c11d40018002014c03d8eed08823b9c002818f1dca05f487a8ef102fe42cc1c1800d006a024c6828d010522341a000c009000201d403d80850356097400682bf039200e401b80ff070e3f9c1e583d520fa014c0bb8613003500e6006823700f600340d581c903d20afc00f8009000201d4078811d01120e1a01bc00d046d0026029807b00120034049400980020024056808519fe05dc006807b03510026004815b000200dc3b08236806f01ec01ac0850356003405f40098356058c01a80ad000201ec04281ab0012014c1c382bf039205dc83e80d3012633fa01ac0ad00020d943b0823702323eb42b7807b035609fc03a8063010a014c05280f9070e0bfc0bb8293039613e401a40018072050c03f85730ade01d400080af09ba13f47b4811b006e045405e83a10615000603f84f70002014c03d80630356003413f809301ad000603f856f0072014c03d808501520abc000809303f900e6212807f017202ec088800d04e6073c06f8537046215742b7857306ca03ec01c8f56817702e4006827312fa09da05cc00d04e60a7c0a8823080ff014c0068237035601ec088800d00c601fc042407580ea00346284075801a08dc08b80750ade02ac031857900a501d6058807500f602140d5800d046e03fc08780691f5a02e40e4907d0a22006a03ac0b100e902e60e7810080eb02ac03a40a980f6086c094407580a6018c6e58def0366347200dc287010a006c03a8283176202a411c407b84e63fb403d408983562f14293808507960f545d2907d0942084a03fc211070d01d60d58bc30012224200dc8c5003624ea031c053017209cc03f8ef100fa09cc126824b0ae2003416280bb00c601d47c1844f0cfa022205dc24d0486108c144858880c709cc006857100fa093412580850356018c2b58131089e06b429080bb017f0afc0e481d680c709cc121800d010a06ac21283a301b20e1c09180628177302c61c81c1186502e62b7827300ff003403f40938356098a03fc14b010a06ac03d8fed00a6018c15f81c9010208dc1c3817700fe04447d6907d01a602b467f407f835601ec7f68053057e018c0408247010a07f4267817280f700341174077843e255a032c3991e3501860d58413036d015627f8a7a80930a0c4ab8597126d00be15b81a3038606e469b4011834a15da006c009045a0006004800b010a003413989fd00a601dc06f801100920004017856f09b6137427e84f702e6047c099821d01cd01262ae8085048e092c03e80d101da15340b9402f8012037c0428dc71b3205dc11f81708023002406f8ee51de205fc0a590b308f6053c0d7800102ba01ec7138e17047e0a2a006c009035602940b1877304e50026115802f001a) (q (ReplayFast.packedGroup 6 0x18ca012c00f007600940198047033200aa027c09b0376024a01dc1810076013c05a80e0808f011c0dd80a8809f001483c80008077001483c803a807b13f40004033806613f40198005007713fc000403380de003c0e0807b000a045c04c80390ac200cc23b8183007a01cc03c836f1de201d2019c039000a0d840004005807200140198ee5019e0212019c361007602b47678cdd0599001627f84fd0066013c23c907f000a00e41e68a07031d013e02a80388093024c176804e80830d7401c403f80c200e201ac04705de024a019c02b000203fc01c8a7b008100a601c81f500b5009e05c821b1b7e08046c9402183be2b42000c3070002013200fc95500062eea00ec0b11519004e00e801306aa01741cb84e4803b0d5400e40138026007c04280ad152d004e20980530026025481980130042007c1aa80a3014a3b941a7842f009a0e5c0138eaf12c5009e000802f02aa0bac178829519e9004e1aa801f085a0e5c0098338804300847d5847706aa2a6c17184b680430d540528432803f0d5427b801d83fe029421a8433072e117200dc0df01fe006c0df8196803703fc06f8269038604e464c400b80b60d7c25a83d30016035400d84db09ba076416e83030615006e005806700a60d7c4f684b50a06034401c80e5127224d44998345003a09640ee40158772101c79c401387da0ff404440098026000c004801f002a10ac01440158012007c0098027039229dc05e83a707da3d92004c0130006240c00a826f001204b413e401586c2006c00a84df0026000c4818009050a023413e8ed10cae179488b81e51065006e53d8283002a137c009800312060024142808d04fa0c3c1a1804d08620f3441980e9076e445c2ef85e10b8e3e9c3a0833505aa05d200ac0130006240c004808d04fa29ec1878283081627b402682d7068601ac16083b30c9e194431d85db0642024417940098026000c462801500120d7c0098003118a0054004801b0cc2008415180c31d8200cc073806480430144009401b802600540e44009802600240e440158026000c46289ed001200a2009c0150026271c1b081e88027004c00f8ad9011a00541a0893b06c20d7c137804d04fa10241dc81f900d50056009801f15b200545e3801b04de07a44e384d5068a09f200dc01b1ea2271a00dc413002600545e3801f15b224ec090837f0bba12a40f28a7b1f56224c141804d08fa09f200ac01b08263eac00a401b8026007c56c893b04de07a44e3808d00362d3c88480c104f9006e01c8fed0035004e01a8357004224ec03189c7024210740f2889304fa00fc2ee84a9018e0dd42a9850f002500fe49d8ad922123dcc1c08b4f053a07c47f68bc6806b0084036893b04de00e4024804d04fa3dbc33b863b094a00fc16081350a1e00d2010c02100920132019c06904690086141806d00c6271c56c893b0066224c02b826f077203f45a780f50066224c02b8020806701b403189c715b224ec0198bc7053a10ec869826e80670f040368063138e2b6449d90d304de1024341803280db01b41a08063138e2b6449d81e514f6224c14180cd076e10342158bc7053a3dcc0f380a704fa1774254810480db0124026826f069209f2031ceeb03d1012602489ed04dd012616d802700923d941f680bc8093109c010401b9276006c0f8403381fa07c47f68b4e805307ac4b0401f92a6000c5dc401b84ce2c4a00ac0150856006c0418009009a10c401983630052271c4df89c102d220f420c82d7003e0684093865d020e054a014c4310106048400f8bb111163d1c02d401f8862023c16083b30231006e0048933185a24dc20588bb010624ec218882f0036016a004c66100121804041823080130024038811503d1002600a80090071005600580c48013002400f8541009a00a400a8048805300242cb810a802b040401440098cc2002403682e5018a018c49c8bbd04122c42004c16b002a01c47a88008802b01340b58929003e08ec041815f1dd6198418981f1210e2a4c5bb8b3d0a1e21ec04e801516e901c6001804d00e2032c4ae81e109a2057c77580a1152625344a984df01d62562065c0830bea018c11d407180060134088811503e20a8c530894d09be13bc1584051851a00e2026c04d00061bfc0388051034a0782038c071009a000c4a34071809a07ac028804d809a22242188070809b01c40268c2d17450136498807101961574009850f01a63efc02640cb96e624c409380710faa2c2413380cb174613147e0850f04a62e9a065c931019601c410c8a93173e08e40af840f078616b402640d39ea201c64988b0901ca014a028c0510b2e16540018947022a08e2028c103174900ae03880d300060b440c3802b033a034c00188d700e209e4096819109ae2362015c0d300e209e401c859700a2014c2fa82610055034e03880d31432076c0628a1d04f205844b388d30242280401c8a09028a162c7f691091421034e038811b109205844b388d304f2076c511838701aa282450e80d3143214e4115810e823701c40b0896711a6076c08d8a21070e031450e8f471411046e03888d304f2076c08d8a1901aa019c50e86b9142d046e0389043143601c40b0896711a609e4535867519ae069c0c3407180e2000c209811b1fc2212208dc071000628642098f5112ce04844f683611e66285c53d83af143a) (ReplayFast.packedGroup 4 0x14c00780b121660062007c00501b2014c00080d1010a03cc05d807d057e0ab412780d70ad601dc02d8029127224cc005810100990016007815b0009003e02980d1003613dc27e84ff0752003c00e80ab013e0096000802b021a010c012819b01dd00966ac8dc91b720cac0e88032803b003c068802d00a5003e00d84ff01a240f431780b7003a003a00dc0d100a6006c04f80188037014c012827b00620344015802f0ee60dc400d801904b2140c01182348037014c05785010166006a018c5a501ba03ec154402f91d200c2012c0d1006e014a007c0a30156014c01280f1001d00968578096801f13fc029805b000a003c0518687215e044a007c0b7207a00b2002c053014a02c4000867b02f500060128005001e31c4000400f804a00140078001815e0002007c00f004a02b40178f830886112c01184b71d9e00e2007c02f001d00ce47e800315a5003e0198025000a003c07b81b5007200d4024804d079a099201ac039006a0d6c02640358a0200d2019c025000a01ec04380330a02017c176803901920132019c005010e00bc03d800101da0bbc020804c804b00940178085019e00e2017c005005d00960028025005f13fc01e4025800a009403f8000804b11dc0c18007007e00cc002800f009e009400784690a0200bc18c8039084e))) (q (q (ReplayFast.packedGroup 3 0x13405f800d000607ac57588c712b6071c00f883501d207ca006c09d001a036441788bb126624d402588f8801b003c071888b1756048401080590019003e04082c1193e353402c83431119001e00080051fda0b2427b81e08003014c0008fed02f600e2000c00100a6095401c4001801e11ec00280010032058a000c053000a003c27e80010036042400b800709fe40f406c802b016e007401c805b01b6009a00ec22b00d2002402684a101f1006e022801984560afa000c00f09fe13f427b8053015a02ac04f8fe90c5e0004021802501de043435982f10099003e029800f015a02bc06882bf0046140c12c8036801f) (ReplayFast.packedGroup 2 0x23406a800b126a24dc02680bf02760b04737400d8b223d640048cd7001619d400a804c800f23e40008919052e1bec01585570022001c09b8009042a2322003c08b011a24d427790df0ce1000e1b08431000242c411a4001805600140298001086230b41b08013000e2a347c3884d13da02c40568009075e)) (q (ReplayFast.packedGroup 1 0x9ac01c400180a6000c00280390002095445d400180a6000c01c825500060004015800512721bec47c8281123224cc14b8007055e24f42c8800d0012) (ReplayFast.packedGroup 0 0x80530006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23129 : (runProg 6 (evenMask 217) (s23129,get4 s23129 0) p23129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h72 h78 h88 h90 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23129 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4630 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1324,(R (R (R Z5330 u84 84) u87 87) u96 96),Z1324,Z1324⟩,⟨(R u109 Z2327 109),Z5954,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3539,(R Z7362 u16 16),Z3539,Z3539⟩⟩,⟨⟨Z267,Z5005,Z267,Z267⟩,⟨Z1578,(R (R Z5470 u86 86) u96 96),Z1578,Z1578⟩,⟨(R u113 Z2558 113),Z6434,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3764,Z7599,Z3764,Z3764⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5110 u78 78) u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1879,(R (R Z5598 u90 90) u96 96),Z1879,Z1879⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6903,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,(R Z4156 u78 78)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5223 u87 87),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2204,Z5719,Z2204,Z2204⟩,⟨(R u64 Z3218 64),Z7140,(R u64 Z3218 64),(R u64 Z3218 64)⟩,(R Z4398 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4700,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1391 92),(R (R Z5379 u84 84) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6074,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3595,(R Z7386 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R u72 Z384 72),Z5036,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1611,(R Z5494 u86 86),Z1611,Z1611⟩,⟨Z2648,Z6727,Z2648,Z2648⟩,⟨Z3859,Z7783,Z3859,Z3859⟩⟩,⟨⟨(R u45 Z622 45),(R Z5132 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1964,(R (R Z5626 u90 90) u102 102),Z1964,Z1964⟩,⟨(R u126 Z2989 126),Z6933,(R u126 Z2989 126),(R u126 Z2989 126)⟩,(R Z4204 u90 90)⟩,⟨⟨Z1056,(R Z5244 u90 90),Z1056,Z1056⟩,⟨(R u107 Z2235 107),(R Z5754 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3326,Z7191,Z3326,Z3326⟩,(R Z4466 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4932,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1493,(R (R Z5420 u86 86) u87 87),Z1493,Z1493⟩,⟨(R u113 Z2506 113),(R Z6236 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3656,Z7442,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z449 65),(R Z5067 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1742,(R (R Z5532 u87 87) u96 96),Z1742,Z1742⟩,⟨(R u113 Z2713 113),(R Z6777 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4072 u90 90)⟩,⟨⟨(R Z697 u16 16),(R Z5159 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z2049,Z5660,Z2049,Z2049⟩,⟨Z3052,Z7002,Z3052,Z3052⟩,(R (R Z4256 u84 84) u86 86)⟩,⟨⟨Z1114,(R Z5270 u96 96),Z1114,Z1114⟩,⟨(R u43 Z2251 43),(R Z5778 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3418,(R Z7300 u16 16),Z3418,Z3418⟩,(R Z4522 u102 102)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4966 u87 87) u90 90),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1521,(R Z5449 u86 86),Z1521,Z1521⟩,⟨(R u49 Z2524 49),(R Z6288 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3710,Z7492,Z3710,Z3710⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z5087 u78 78) u84 84),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u107 Z1827 107),(R Z5554 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2801,Z6849,Z2801,Z2801⟩,Z4120⟩,⟨⟨(R u72 Z821 72),(R Z5191 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u120 (R u72 Z2095 72) 120),Z5687,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R u109 Z3145 109),(R Z7060 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R Z4324 u86 86)⟩,⟨⟨Z1255,Z5302,Z1255,Z1255⟩,⟨(R u45 Z2309 45),(R Z5823 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3464,(R Z7323 u16 16),Z3464,Z3464⟩,(R Z4568 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4650,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z5342 u84 84) u90 90) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2333 45),Z6030,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3557,(R Z7366 u16 16),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z5012 u96 96),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1582,(R Z5475 u86 86),Z1582,Z1582⟩,⟨(R u49 Z2579 49),Z6586,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3799,Z7608,Z3799,Z3799⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5116 u78 78) u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1887,(R (R Z5608 u90 90) u96 96),Z1887,Z1887⟩,⟨(R u113 Z2928 113),(R Z6917 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4164 u78 78)⟩,⟨⟨Z960,(R Z5229 u87 87),Z960,Z960⟩,⟨(R u43 Z2214 43),(R Z5729 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3260 u128 128),(R Z7173 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4412 u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4728,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1412,(R Z5385 u84 84),Z1412,Z1412⟩,⟨(R Z2457 u16 16),Z6088,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3616,Z7398,Z3616,Z3616⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z5046,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5502 u86 86),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R Z2653 u56 56),Z6740,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3868,Z7791,Z3868,Z3868⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z5138 u78 78) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2003,(R Z5632 u90 90),Z2003,Z2003⟩,⟨(R u43 Z3009 43),Z6941,(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4220⟩,⟨⟨(R (R Z1089 u86 86) u87 87),Z5252,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u107 Z2239 107),(R Z5760 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,Z7218,Z3351,Z3351⟩,(R Z4476 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4942 u84 84) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1498,(R (R Z5424 u86 86) u87 87),Z1498,Z1498⟩,⟨(R u113 Z2510 113),(R Z6244 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3674,Z7456,Z3674,Z3674⟩⟩,⟨⟨Z466,(R (R (R Z5073 u78 78) u84 84) u86 86),Z466,Z466⟩,⟨Z1756,(R Z5537 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2720 113),Z6789,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4082 u96 96)⟩,⟨⟨(R Z747 u16 16),(R (R Z5166 u78 78) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2060,(R Z5665 u96 96),Z2060,Z2060⟩,⟨(R u92 Z3087 92),Z7006,(R u92 Z3087 92),(R u92 Z3087 92)⟩,(R Z4290 u84 84)⟩,⟨⟨Z1160,(R Z5276 u96 96),Z1160,Z1160⟩,⟨(R u107 Z2271 107),(R Z5790 u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3436,(R Z7304 u16 16),Z3436,Z3436⟩,Z4532⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4981 u90 90) u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1527,(R Z5455 u86 86),Z1527,Z1527⟩,⟨(R u49 Z2528 49),Z6316,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3716,Z7534,Z3716,Z3716⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5092 u78 78) u86 86) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1841,(R Z5569 u87 87),Z1841,Z1841⟩,⟨(R u120 Z2816 120),Z6853,(R u120 Z2816 120),(R u120 Z2816 120)⟩,(R (R Z4130 u78 78) u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5203 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5695,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z3191 126),(R Z7066 u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩,(R (R Z4332 u86 86) u96 96)⟩,⟨⟨Z1280,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1280,Z1280⟩,⟨(R u109 Z2313 109),(R Z5831 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3491,(R Z7327 u16 16),Z3491,Z3491⟩,(R Z4580 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4662,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1381 u28 28),(R (R Z5353 u84 84) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2356 109),Z6044,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3569,(R Z7371 u16 16),Z3569,Z3569⟩⟩,⟨⟨(R Z323 u8 8),(R Z5016 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1586,(R (R Z5481 u86 86) u102 102),Z1586,Z1586⟩,⟨(R u113 Z2603 113),Z6638,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3817,Z7703,Z3817,Z3817⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z5120 u78 78) u90 90),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u109 Z1930 109),(R (R Z5612 u90 90) u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2962,(R Z6923 u16 16),Z2962,Z2962⟩,(R Z4172 u78 78)⟩,⟨⟨(R Z986 u84 84),(R Z5235 u90 90),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u43 Z2225 43),Z5737,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3270 64),(R Z7179 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩,(R (R Z4432 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4916 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R Z5396 u84 84) u102 102),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨(R Z2484 u128 128),(R Z6172 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3632,Z7408,Z3632,Z3632⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z5057 u78 78) u84 84),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u64 Z1629 64),(R (R Z5516 u87 87) u90 90),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2665 120),(R Z6764 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3883⟩,⟨⟨(R u109 Z664 109),(R (R Z5148 u78 78) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2020,(R Z5638 u90 90),Z2020,Z2020⟩,⟨(R u107 Z3033 107),Z6951,(R u107 Z3033 107),(R u107 Z3033 107)⟩,Z4232⟩,⟨⟨Z1100,(R Z5258 u96 96),Z1100,Z1100⟩,⟨(R u43 Z2243 43),(R (R Z5765 u96 96) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3373,Z7263,Z3373,Z3373⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4954 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1513,(R (R Z5430 u86 86) u87 87),Z1513,Z1513⟩,⟨(R u113 Z2516 113),(R Z6262 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3683,Z7462,Z3683,Z3683⟩⟩,⟨⟨Z475,(R (R Z5077 u78 78) u84 84),Z475,Z475⟩,⟨Z1781,(R (R (R Z5543 u87 87) u96 96) u102 102),Z1781,Z1781⟩,⟨Z2734,Z6802,Z2734,Z2734⟩,(R Z4092 u102 102)⟩,⟨⟨Z772,(R Z5172 u78 78),Z772,Z772⟩,⟨(R u120 Z2081 120),(R Z5671 u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z3099 u128 128),Z7027,(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R Z4304 u84 84)⟩,⟨⟨Z1164,(R Z5286 u102 102),Z1164,Z1164⟩,⟨(R u107 Z2275 107),Z5799,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3452,(R Z7311 u16 16),Z3452,Z3452⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4986 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1536,(R Z5459 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2549 113),Z6336,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3739,Z7541,Z3739,Z3739⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z5097 u78 78) u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1856,(R Z5576 u87 87),Z1856,Z1856⟩,⟨(R Z2839 u87 87),Z6860,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R Z4140 u78 78) u90 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5212 u86 86) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2176,Z5706,Z2176,Z2176⟩,⟨(R u126 Z3203 126),Z7074,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4352 u86 86)⟩,⟨⟨(R Z1304 u90 90),(R (R (R Z5317 u84 84) u86 86) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2317 109),Z5842,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3498,(R Z7344 u16 16),Z3498,Z3498⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4676,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1385 u28 28),(R (R (R Z5374 u84 84) u96 96) u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6066,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3575,(R Z7380 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R u72 Z333 72),Z5028,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1590,(R Z5488 u86 86),Z1590,Z1590⟩,⟨(R u113 Z2616 113),Z6716,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3842,Z7777,Z3842,Z3842⟩⟩,⟨⟨(R u92 Z610 92),(R (R Z5128 u78 78) u96 96),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1955,(R Z5619 u90 90),Z1955,Z1955⟩,⟨(R u126 Z2978 126),(R Z6928 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩,(R Z4188 u78 78)⟩,⟨⟨Z999,(R (R Z5239 u90 90) u102 102),Z999,Z999⟩,⟨(R u107 Z2229 107),Z5744,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3317,(R Z7184 u16 16),Z3317,Z3317⟩,(R Z4450 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4924 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1466,(R Z5411 u84 84),Z1466,Z1466⟩,⟨(R u49 Z2494 49),Z6218,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3639,Z7418,Z3639,Z3639⟩⟩,⟨⟨(R u1 Z414 1),(R Z5061 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5522 u87 87) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2682 49),(R Z6771 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4056⟩,⟨⟨(R Z693 u16 16),(R (R Z5152 u78 78) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2044,(R Z5646 u90 90),Z2044,Z2044⟩,⟨(R u107 Z3042 107),Z6966,(R u107 Z3042 107),(R u107 Z3042 107)⟩,Z4244⟩,⟨⟨Z1104,Z5265,Z1104,Z1104⟩,⟨(R u43 Z2247 43),(R Z5771 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3384,(R Z7294 u16 16),Z3384,Z3384⟩,(R Z4514 u96 96)⟩⟩,⟨⟨⟨Z161,(R Z4960 u86 86),Z161,Z161⟩,⟨Z1517,(R (R Z5438 u86 86) u90 90),Z1517,Z1517⟩,⟨(R u113 Z2520 113),(R Z6278 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3690,Z7475,Z3690,Z3690⟩⟩,⟨⟨Z500,(R (R Z5081 u78 78) u84 84),Z500,Z500⟩,⟨Z1807,(R (R Z5548 u87 87) u96 96),Z1807,Z1807⟩,⟨(R (R Z2760 u56 56) u62 62),Z6811,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,Z4102⟩,⟨⟨Z776,(R Z5180 u78 78),Z776,Z776⟩,⟨(R u120 (R u72 Z2085 72) 120),(R Z5681 u102 102),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7053 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩,(R (R Z4316 u86 86) u87 87)⟩,⟨⟨(R Z1170 u24 24),Z5292,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2299 45),Z5808,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3458,(R Z7316 u16 16),Z3458,Z3458⟩,(R (R Z4558 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5001,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1574,(R (R (R Z5465 u86 86) u96 96) u102 102),Z1574,Z1574⟩,⟨(R u113 Z2554 113),Z6418,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3760,Z7549,Z3760,Z3760⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5105 u78 78) u87 87) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1866,(R (R Z5588 u90 90) u96 96),Z1866,Z1866⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6885 u16 16),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,(R Z4148 u78 78)⟩,⟨⟨Z907,(R Z5216 u86 86),Z907,Z907⟩,⟨Z2195,(R Z5711 u96 96),Z2195,Z2195⟩,⟨(R (R u126 Z3207 126) u128 128),Z7098,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩,(R (R Z4382 u87 87) u96 96)⟩,⟨⟨Z1314,(R (R Z5321 u84 84) u86 86),Z1314,Z1314⟩,⟨(R u109 Z2323 109),Z5854,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3521,(R Z7348 u16 16),Z3521,Z3521⟩,Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4632 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1325,(R (R Z5335 u84 84) u87 87),Z1325,Z1325⟩,⟨(R u109 Z2328 109),(R Z5966 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3540,(R Z7363 u16 16),Z3540,Z3540⟩⟩,⟨⟨(R Z269 u8 8),Z5007,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1579,(R (R Z5472 u86 86) u96 96),Z1579,Z1579⟩,⟨Z2575,Z6436,Z2575,Z2575⟩,⟨Z3773,Z7600,Z3773,Z3773⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5112 u78 78) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1884,(R Z5602 u90 90),Z1884,Z1884⟩,⟨(R (R u120 Z2887 120) u128 128),Z6908,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,(R (R Z4158 u78 78) u102 102)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5224 u87 87),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2206,Z5724,Z2206,Z2206⟩,⟨(R u64 Z3220 64),Z7141,(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4706,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1392 92),(R (R Z5381 u84 84) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6078,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3613,(R Z7388 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5039,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1614,(R Z5496 u86 86),Z1614,Z1614⟩,⟨(R Z2649 u56 56),(R Z6732 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3861,Z7784,Z3861,Z3861⟩⟩,⟨⟨(R u45 Z625 45),(R Z5133 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1965,(R (R Z5627 u90 90) u102 102),Z1965,Z1965⟩,⟨(R Z2996 u90 90),Z6937,(R Z2996 u90 90),(R Z2996 u90 90)⟩,Z4212⟩,⟨⟨Z1064,(R Z5246 u90 90),Z1064,Z1064⟩,⟨(R u107 Z2236 107),(R Z5755 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3327,Z7193,Z3327,Z3327⟩,(R Z4468 u90 90)⟩⟩,⟨⟨⟨Z88,Z4934,Z88,Z88⟩,⟨Z1494,(R (R (R Z5421 u86 86) u87 87) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2507 113),(R Z6238 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3660,Z7453,Z3660,Z3660⟩⟩,⟨⟨Z455,(R Z5068 u78 78),Z455,Z455⟩,⟨Z1749,(R Z5533 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2714 113),Z6780,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4076⟩,⟨⟨Z724,(R Z5160 u78 78),Z724,Z724⟩,⟨Z2050,Z5662,Z2050,Z2050⟩,⟨(R u64 Z3063 64),Z7003,(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R (R Z4258 u84 84) u87 87)⟩,⟨⟨Z1115,(R Z5271 u96 96),Z1115,Z1115⟩,⟨(R u43 Z2252 43),(R Z5780 u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3432,(R Z7301 u16 16),Z3432,Z3432⟩,(R Z4524 u102 102)⟩⟩,⟨⟨⟨Z176,(R Z4973 u87 87),Z176,Z176⟩,⟨Z1522,(R Z5451 u86 86),Z1522,Z1522⟩,⟨(R u49 Z2525 49),Z6298,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3712,Z7496,Z3712,Z3712⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z5088 u78 78) u86 86) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u107 Z1828 107),(R Z5558 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2807,Z6850,Z2807,Z2807⟩,(R Z4122 u78 78)⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5193 u84 84) u86 86),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5688,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3147 109),(R Z7061 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩,(R Z4326 u86 86)⟩,⟨⟨Z1275,Z5304,Z1275,Z1275⟩,⟨(R u45 Z2310 45),(R Z5825 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3465,(R Z7324 u16 16),Z3465,Z3465⟩,(R Z4570 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1333 u28 28),(R (R (R Z5344 u84 84) u90 90) u102 102),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2334 45),Z6034,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3560,(R Z7367 u16 16),Z3560,Z3560⟩⟩,⟨⟨Z300,(R (R Z5013 u96 96) u102 102),Z300,Z300⟩,⟨Z1583,(R Z5476 u86 86),Z1583,Z1583⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3800,Z7619,Z3800,Z3800⟩⟩,⟨⟨(R u92 Z594 92),(R (R (R Z5117 u78 78) u90 90) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1888,(R (R (R Z5609 u90 90) u96 96) u102 102),Z1888,Z1888⟩,⟨(R u113 Z2937 113),(R Z6918 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4166 u78 78)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5230 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u43 Z2218 43),(R Z5731 u102 102),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3261 u128 128),(R Z7174 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R Z4418 u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4906 u78 78) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1449 92),(R Z5387 u84 84),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨Z2479,Z6090,Z2479,Z2479⟩,⟨Z3618,Z7402,Z3618,Z3618⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5048,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R Z1621 u96 96),(R Z5507 u86 86),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2654 u56 56),Z6745,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3875,Z7792,Z3875,Z3875⟩⟩,⟨⟨(R u109 Z657 109),(R Z5143 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2006,(R Z5633 u90 90),Z2006,Z2006⟩,⟨(R u43 Z3018 43),Z6942,(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4224 u102 102)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z5253,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u107 Z2240 107),(R (R Z5761 u96 96) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3353,Z7239,Z3353,Z3353⟩,Z4488⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4947 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1500,(R (R Z5425 u86 86) u87 87),Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R Z6250 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3675,Z7457,Z3675,Z3675⟩⟩,⟨⟨Z471,(R (R (R Z5074 u78 78) u84 84) u87 87),Z471,Z471⟩,⟨(R Z1778 u102 102),(R Z5539 u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2725 113),Z6790,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4083 u96 96)⟩,⟨⟨(R Z748 u16 16),(R (R Z5167 u78 78) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z5666 u96 96),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u92 Z3093 92),Z7012,(R u92 Z3093 92),(R u92 Z3093 92)⟩,(R Z4294 u84 84)⟩,⟨⟨Z1161,Z5279,Z1161,Z1161⟩,⟨(R u107 Z2272 107),(R Z5791 u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3437,(R Z7305 u16 16),Z3437,Z3437⟩,Z4534⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4982 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1530,(R (R Z5456 u86 86) u102 102),Z1530,Z1530⟩,⟨(R u49 Z2529 49),Z6318,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3724,Z7535,Z3724,Z3724⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z5093 u78 78) u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1849,(R Z5571 u87 87),Z1849,Z1849⟩,⟨(R u120 Z2818 120),Z6854,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (R Z4132 u78 78) u86 86)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5207 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5697,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z3193 126),Z7068,(R u126 Z3193 126),(R u126 Z3193 126)⟩,(R Z4346 u86 86)⟩,⟨⟨Z1293,(R (R (R Z5314 u84 84) u86 86) u90 90),Z1293,Z1293⟩,⟨(R u109 Z2314 109),(R Z5836 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3493,(R Z7328 u16 16),Z3493,Z3493⟩,(R Z4586 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4664,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1382 u28 28),(R Z5362 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6046,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3570,(R Z7373 u16 16),Z3570,Z3570⟩⟩,⟨⟨(R u72 Z328 72),(R Z5018 u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1587,(R (R Z5483 u86 86) u102 102),Z1587,Z1587⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3823,Z7771,Z3823,Z3823⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z5122 u78 78) u90 90),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u109 Z1931 109),(R (R Z5614 u90 90) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2968 u62 62),(R Z6924 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩,(R Z4178 u78 78)⟩,⟨⟨(R Z988 u87 87),(R Z5236 u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z2226 107),Z5738,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3271 64),(R Z7180 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩,(R Z4444 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4918 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R (R Z1463 u84 84) u90 90) 92),(R Z5403 u84 84),(R u92 (R (R Z1463 u84 84) u90 90) 92),(R u92 (R (R Z1463 u84 84) u90 90) 92)⟩,⟨(R Z2485 u128 128),Z6174,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3633,Z7414,Z3633,Z3633⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5058 u78 78) u86 86),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R Z5518 u87 87) u90 90),(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28)⟩,⟨(R u120 Z2666 120),(R Z6766 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3884⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5149 u78 78) u96 96) u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2021,(R Z5640 u90 90),Z2021,Z2021⟩,⟨(R u107 Z3035 107),Z6962,(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z4234⟩,⟨⟨Z1101,Z5259,Z1101,Z1101⟩,⟨(R u43 Z2244 43),(R (R Z5767 u96 96) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3375,Z7272,Z3375,Z3375⟩,Z4504⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4955 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1514,(R (R (R Z5433 u86 86) u90 90) u96 96),Z1514,Z1514⟩,⟨(R u113 Z2517 113),(R Z6264 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3684,Z7463,Z3684,Z3684⟩⟩,⟨⟨Z478,(R (R (R Z5078 u78 78) u84 84) u96 96),Z478,Z478⟩,⟨(R Z1782 u102 102),(R (R Z5544 u87 87) u96 96),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R (R Z2755 u56 56) u62 62),Z6803,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,Z4096⟩,⟨⟨Z773,(R Z5175 u78 78),Z773,Z773⟩,⟨(R u72 Z2082 72),Z5674,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z3105,Z7031,Z3105,Z3105⟩,(R Z4310 u84 84)⟩,⟨⟨Z1167,(R Z5287 u102 102),Z1167,Z1167⟩,⟨(R u107 Z2276 107),Z5801,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3454,(R Z7312 u16 16),Z3454,Z3454⟩,Z4552⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4988 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R Z5461 u86 86),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2550 113),Z6406,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3756,Z7542,Z3756,Z3756⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z5099 u78 78) u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1858,(R Z5578 u87 87),Z1858,Z1858⟩,⟨(R u120 Z2867 120),Z6864,(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4142 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5213 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2177,(R Z5708 u96 96),Z2177,Z2177⟩,⟨(R u126 Z3204 126),Z7086,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4366 u86 86)⟩,⟨⟨(R Z1305 u90 90),(R (R Z5318 u84 84) u86 86),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2318 109),Z5844,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3506,(R Z7345 u16 16),Z3506,Z3506⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1387 92),(R (R Z5375 u84 84) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6068,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3578,(R Z7381 u16 16),Z3578,Z3578⟩⟩,⟨⟨(R u72 Z335 72),(R Z5030 u102 102),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1591,(R Z5489 u86 86),Z1591,Z1591⟩,⟨(R u113 Z2617 113),Z6718,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3847,Z7778,Z3847,Z3847⟩⟩,⟨⟨(R u92 Z611 92),(R Z5129 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1956,(R Z5620 u90 90),Z1956,Z1956⟩,⟨(R u126 Z2983 126),(R Z6929 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩,(R Z4194 u86 86)⟩,⟨⟨Z1005,(R Z5240 u90 90),Z1005,Z1005⟩,⟨(R u107 Z2230 107),Z5746,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R Z7185 u16 16),Z3319,Z3319⟩,(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4926,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1477,(R Z5416 u84 84),Z1477,Z1477⟩,⟨(R u49 Z2496 49),(R Z6233 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3651,Z7419,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5063 u78 78) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5527 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2688 49),(R Z6773 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4062 u86 86)⟩,⟨⟨(R Z694 u16 16),(R (R Z5154 u78 78) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z2046,(R Z5651 u90 90),Z2046,Z2046⟩,⟨(R u107 Z3044 107),Z6967,(R u107 Z3044 107),(R u107 Z3044 107)⟩,Z4250⟩,⟨⟨Z1105,Z5267,Z1105,Z1105⟩,⟨(R u43 Z2248 43),(R Z5773 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3388,(R Z7296 u16 16),Z3388,Z3388⟩,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4961 u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1518,(R (R Z5440 u86 86) u90 90),Z1518,Z1518⟩,⟨(R u113 Z2521 113),(R Z6280 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3691,Z7479,Z3691,Z3691⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5082 u78 78) u84 84),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u107 Z1815 107),(R (R Z5550 u87 87) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6814,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,Z4104⟩,⟨⟨(R u72 Z808 72),(R Z5182 u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u120 Z2092 120),(R Z5682 u102 102),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7055 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩,(R (R Z4318 u86 86) u90 90)⟩,⟨⟨(R Z1173 u24 24),Z5295,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2300 45),Z5810,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3460,(R Z7317 u16 16),Z3460,Z3460⟩,(R (R Z4560 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5002 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1575,(R (R Z5466 u86 86) u96 96),Z1575,Z1575⟩,⟨(R u113 Z2555 113),Z6422,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3761,Z7558,Z3761,Z3761⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5107 u78 78) u87 87) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1873,(R Z5593 u90 90),Z1873,Z1873⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6892,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z908,(R Z5217 u86 86),Z908,Z908⟩,⟨Z2201,(R Z5712 u96 96),Z2201,Z2201⟩,⟨(R (R u126 Z3208 126) u128 128),Z7102,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z1315,(R (R Z5322 u84 84) u86 86),Z1315,Z1315⟩,⟨(R u109 Z2324 109),Z5856,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3524,(R Z7349 u16 16),Z3524,Z3524⟩,(R Z4624 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4640 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1326,(R (R Z5339 u84 84) u87 87),Z1326,Z1326⟩,⟨(R u45 Z2330 45),Z5978,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3543,(R Z7364 u16 16),Z3543,Z3543⟩⟩,⟨⟨(R Z270 u8 8),Z5009,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1580,(R (R Z5473 u86 86) u102 102),Z1580,Z1580⟩,⟨(R u49 Z2576 49),Z6438,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3795,Z7601,Z3795,Z3795⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5114 u78 78) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1885,(R Z5605 u90 90),Z1885,Z1885⟩,⟨Z2893,Z6910,Z2893,Z2893⟩,(R (R Z4160 u78 78) u102 102)⟩,⟨⟨Z941,(R (R Z5225 u87 87) u96 96),Z941,Z941⟩,⟨(R u43 Z2212 43),(R Z5726 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3237,Z7142,Z3237,Z3237⟩,(R Z4404 u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1394 92),(R (R Z5382 u84 84) u102 102),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6082,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3614,(R Z7392 u16 16),Z3614,Z3614⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z5042,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1617,(R Z5498 u86 86),Z1617,Z1617⟩,⟨(R Z2650 u56 56),Z6735,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3863,Z7787,Z3863,Z3863⟩⟩,⟨⟨(R u45 Z627 45),(R Z5135 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1966,(R (R Z5629 u90 90) u102 102),Z1966,Z1966⟩,⟨Z2999,Z6938,Z2999,Z2999⟩,(R Z4214 u96 96)⟩,⟨⟨Z1065,Z5247,Z1065,Z1065⟩,⟨(R u107 Z2237 107),(R Z5756 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3328,Z7194,Z3328,Z3328⟩,Z4472⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4936,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1495,(R (R Z5422 u86 86) u87 87),Z1495,Z1495⟩,⟨(R u113 Z2508 113),(R Z6240 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3671,Z7454,Z3671,Z3671⟩⟩,⟨⟨Z459,(R Z5070 u78 78),Z459,Z459⟩,⟨Z1754,(R (R Z5534 u87 87) u102 102),Z1754,Z1754⟩,⟨(R u113 Z2718 113),Z6784,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4080⟩,⟨⟨Z741,(R Z5162 u78 78),Z741,Z741⟩,⟨Z2051,(R Z5663 u96 96),Z2051,Z2051⟩,⟨(R Z3076 u28 28),Z7004,(R Z3076 u28 28),(R Z3076 u28 28)⟩,(R (R Z4274 u84 84) u96 96)⟩,⟨⟨(R Z1121 u24 24),(R Z5272 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u107 Z2269 107),(R Z5782 u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3433,(R Z7302 u16 16),Z3433,Z3433⟩,Z4528⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4976 u87 87),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1524,(R Z5453 u86 86),Z1524,Z1524⟩,⟨(R u49 Z2526 49),Z6300,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3713,Z7532,Z3713,Z3713⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z5089 u78 78) u86 86) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1833,(R (R Z5560 u87 87) u102 102),Z1833,Z1833⟩,⟨(R Z2810 u56 56),Z6851,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4124 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5197 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5690,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7062 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩,(R Z4328 u86 86)⟩,⟨⟨Z1278,Z5306,Z1278,Z1278⟩,⟨(R u45 Z2311 45),(R Z5827 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3467,(R Z7325 u16 16),Z3467,Z3467⟩,(R Z4572 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,(R (R Z5347 u84 84) u90 90),Z1360,Z1360⟩,⟨(R u45 Z2336 45),(R Z6038 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3561,(R Z7368 u16 16),Z3561,Z3561⟩⟩,⟨⟨Z320,(R Z5014 u96 96),Z320,Z320⟩,⟨Z1584,(R Z5478 u86 86),Z1584,Z1584⟩,⟨(R u49 Z2591 49),Z6616,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3813,Z7623,Z3813,Z3813⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z5118 u78 78) u90 90),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1889,(R (R Z5610 u90 90) u96 96),Z1889,Z1889⟩,⟨Z2942,(R Z6919 u16 16),Z2942,Z2942⟩,(R Z4168 u78 78)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5232 u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u43 Z2223 43),Z5732,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3262 u128 128),(R Z7175 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩,(R Z4420 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4908 u78 78) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96),(R Z5389 u84 84),(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96),(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96)⟩,⟨(R Z2482 u128 128),(R Z6108 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3619,Z7403,Z3619,Z3619⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z5050,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R (R Z5511 u87 87) u90 90) u96 96),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u120 Z2659 120),(R Z6748 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3880⟩,⟨⟨(R u109 Z659 109),(R Z5145 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2017,(R Z5635 u90 90),Z2017,Z2017⟩,⟨(R u107 Z3028 107),Z6943,(R u107 Z3028 107),(R u107 Z3028 107)⟩,Z4228⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z5255,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u107 Z2241 107),(R (R Z5762 u96 96) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3357,Z7246,Z3357,Z3357⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4952 u86 86) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1501,(R (R Z5426 u86 86) u87 87),Z1501,Z1501⟩,⟨(R u113 Z2513 113),(R Z6252 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3680,Z7458,Z3680,Z3680⟩⟩,⟨⟨Z472,(R (R (R Z5075 u78 78) u84 84) u90 90),Z472,Z472⟩,⟨(R Z1779 u102 102),(R Z5541 u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2726 113),Z6797,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4084 u96 96)⟩,⟨⟨(R Z749 u16 16),(R (R Z5169 u78 78) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z2075 u8 8) u56 56),(R Z5667 u96 96),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u92 Z3094 92),Z7016,(R u92 Z3094 92),(R u92 Z3094 92)⟩,(R Z4296 u84 84)⟩,⟨⟨Z1162,Z5282,Z1162,Z1162⟩,⟨(R u107 Z2273 107),(R Z5795 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3439,(R Z7307 u16 16),Z3439,Z3439⟩,Z4536⟩⟩,⟨⟨⟨Z194,(R (R Z4983 u90 90) u102 102),Z194,Z194⟩,⟨Z1531,(R Z5457 u86 86),Z1531,Z1531⟩,⟨(R u49 Z2530 49),Z6320,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3733,Z7536,Z3733,Z3733⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5094 u78 78) u86 86) u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1850,(R Z5572 u87 87),Z1850,Z1850⟩,⟨(R u120 Z2819 120),Z6858,(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R (R Z4136 u78 78) u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5208 u86 86) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2155,Z5699,Z2155,Z2155⟩,⟨(R u126 Z3201 126),Z7069,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4348 u86 86)⟩,⟨⟨(R Z1301 u90 90),(R (R Z5315 u84 84) u86 86),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 Z2315 109),Z5838,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3495,(R Z7329 u16 16),Z3495,Z3495⟩,(R Z4588 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1383 u28 28),(R (R Z5363 u84 84) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6050,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3572,(R Z7375 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R u72 Z330 72),Z5023,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1588,(R (R Z5485 u86 86) u102 102),Z1588,Z1588⟩,⟨(R u113 Z2605 113),Z6714,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3825,Z7772,Z3825,Z3825⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z5124 u78 78) u90 90),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1939 u102 102),(R (R Z5616 u90 90) u96 96),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2971 u62 62),(R Z6925 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩,(R Z4180 u78 78)⟩,⟨⟨Z992,(R (R Z5237 u90 90) u96 96),Z992,Z992⟩,⟨(R u107 Z2227 107),Z5740,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3274 64),(R Z7181 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩,(R Z4446 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4920 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u96 96),(R Z5407 u84 84),(R (R u92 (R Z1464 u84 84) 92) u96 96),(R (R u92 (R Z1464 u84 84) 92) u96 96)⟩,⟨(R Z2486 u128 128),Z6176,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3635,Z7415,Z3635,Z3635⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R (R Z5059 u78 78) u87 87),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5520 u87 87) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2671 120),(R Z6768 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(R Z4050 u78 78)⟩,⟨⟨Z688,(R (R Z5150 u78 78) u96 96),Z688,Z688⟩,⟨Z2022,(R Z5642 u90 90),Z2022,Z2022⟩,⟨(R u107 Z3037 107),Z6963,(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4236⟩,⟨⟨Z1102,Z5262,Z1102,Z1102⟩,⟨(R u43 Z2245 43),(R Z5768 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3378,Z7275,Z3378,Z3378⟩,Z4510⟩⟩,⟨⟨⟨Z139,(R (R Z4956 u86 86) u96 96),Z139,Z139⟩,⟨Z1515,(R (R Z5434 u86 86) u90 90),Z1515,Z1515⟩,⟨(R u113 Z2518 113),(R Z6266 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3686,Z7464,Z3686,Z3686⟩⟩,⟨⟨Z483,(R (R Z5079 u78 78) u84 84),Z483,Z483⟩,⟨Z1784,(R (R Z5545 u87 87) u96 96),Z1784,Z1784⟩,⟨(R (R Z2756 u56 56) u62 62),Z6809,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z4098⟩,⟨⟨Z774,(R Z5177 u78 78),Z774,Z774⟩,⟨(R u120 Z2083 120),Z5675,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u45 Z3121 45),(R Z7037 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩,(R Z4312 u84 84)⟩,⟨⟨Z1168,(R Z5289 u102 102),Z1168,Z1168⟩,⟨(R u107 Z2277 107),Z5802,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3455,(R Z7313 u16 16),Z3455,Z3455⟩,(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4990 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1572,(R Z5463 u86 86),Z1572,Z1572⟩,⟨(R u113 Z2551 113),Z6414,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3758,Z7546,Z3758,Z3758⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z5101 u78 78) u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1859,(R Z5580 u87 87),Z1859,Z1859⟩,⟨(R u120 Z2869 120),Z6865,(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4144 u78 78)⟩,⟨⟨Z883,(R (R Z5214 u86 86) u102 102),Z883,Z883⟩,⟨Z2178,(R (R Z5709 u96 96) u102 102),Z2178,Z2178⟩,⟨(R (R u126 Z3205 126) u128 128),Z7090,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩,(R Z4376 u87 87)⟩,⟨⟨Z1312,(R (R (R Z5319 u84 84) u86 86) u102 102),Z1312,Z1312⟩,⟨(R u109 Z2320 109),Z5846,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3517,(R Z7346 u16 16),Z3517,Z3517⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1388 92),(R (R Z5376 u84 84) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6070,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3589,(R Z7384 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R Z352 u87 87),(R Z5033 u102 102),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1592,(R Z5491 u86 86),Z1592,Z1592⟩,⟨Z2626,Z6722,Z2626,Z2626⟩,⟨Z3849,Z7779,Z3849,Z3849⟩⟩,⟨⟨Z613,(R (R Z5130 u78 78) u102 102),Z613,Z613⟩,⟨Z1959,(R Z5622 u90 90),Z1959,Z1959⟩,⟨(R u126 Z2984 126),(R Z6930 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩,(R Z4196 u86 86)⟩,⟨⟨Z1042,(R Z5241 u90 90),Z1042,Z1042⟩,⟨(R u107 Z2232 107),Z5751,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3321,(R Z7186 u16 16),Z3321,Z3321⟩,(R Z4458 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4927 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1489,(R (R (R Z5418 u86 86) u87 87) u90 90),Z1489,Z1489⟩,⟨(R u49 Z2502 49),(R Z6234 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3652,Z7420,Z3652,Z3652⟩⟩,⟨⟨(R u65 Z440 65),(R Z5064 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5529 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2694 49),(R Z6775 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4068 u87 87)⟩,⟨⟨(R Z695 u16 16),(R (R Z5156 u78 78) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2047,(R Z5653 u96 96),Z2047,Z2047⟩,⟨(R u107 Z3045 107),Z6968,(R u107 Z3045 107),(R u107 Z3045 107)⟩,Z4252⟩,⟨⟨Z1112,(R Z5268 u96 96),Z1112,Z1112⟩,⟨(R u43 Z2249 43),(R Z5774 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3390,(R Z7298 u16 16),Z3390,Z3390⟩,Z4518⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4963 u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1519,(R (R Z5442 u86 86) u90 90),Z1519,Z1519⟩,⟨Z2522,(R Z6284 u16 16),Z2522,Z2522⟩,⟨Z3707,Z7480,Z3707,Z3707⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z5083 u78 78) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u107 Z1818 107),(R (R Z5551 u87 87) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6815,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,Z4110⟩,⟨⟨Z810,(R Z5184 u78 78),Z810,Z810⟩,⟨(R u72 Z2093 72),(R Z5684 u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7057 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩,(R (R Z4320 u86 86) u90 90)⟩,⟨⟨Z1174,Z5298,Z1174,Z1174⟩,⟨(R u45 Z2301 45),(R Z5817 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3462,(R Z7318 u16 16),Z3462,Z3462⟩,(R Z4564 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5003,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1576,(R (R Z5467 u86 86) u96 96),Z1576,Z1576⟩,⟨(R u113 Z2556 113),Z6426,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3762,Z7597,Z3762,Z3762⟩⟩,⟨⟨Z559,(R (R Z5108 u78 78) u87 87),Z559,Z559⟩,⟨Z1875,(R Z5595 u90 90),Z1875,Z1875⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6901 u16 16),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z5219 u86 86),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z2202,(R Z5714 u96 96),Z2202,Z2202⟩,⟨(R (R u126 Z3210 126) u128 128),Z7138,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R Z4388 u87 87)⟩,⟨⟨Z1316,(R (R Z5324 u84 84) u86 86),Z1316,Z1316⟩,⟨(R u109 Z2325 109),Z5861,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,(R Z7350 u16 16),Z3531,Z3531⟩,(R Z4626 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4648 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1327,(R (R Z5341 u84 84) u90 90),Z1327,Z1327⟩,⟨(R u45 Z2331 45),Z6010,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3553,(R Z7365 u16 16),Z3553,Z3553⟩⟩,⟨⟨(R Z273 u8 8),Z5011,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1581,(R Z5474 u86 86),Z1581,Z1581⟩,⟨(R u49 Z2577 49),Z6442,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3797,Z7602,Z3797,Z3797⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5115 u78 78) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1886,(R Z5607 u90 90),Z1886,Z1886⟩,⟨(R u49 Z2902 49),Z6912,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4162 u78 78)⟩,⟨⟨Z959,(R Z5226 u87 87),Z959,Z959⟩,⟨(R u43 Z2213 43),(R Z5727 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3258 u128 128),Z7147,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4410 u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4726,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1395 92),(R Z5383 u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2435,Z6086,Z2435,Z2435⟩,⟨Z3615,(R Z7393 u16 16),Z3615,Z3615⟩⟩,⟨⟨(R u72 Z388 72),Z5044,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5500 u86 86),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R Z2651 u56 56),Z6739,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3866,Z7788,Z3866,Z3866⟩⟩,⟨⟨(R u45 Z628 45),(R Z5137 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1969,(R (R Z5631 u90 90) u102 102),Z1969,Z1969⟩,⟨(R u43 Z3005 43),Z6940,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4216 u96 96)⟩,⟨⟨Z1068,(R Z5248 u96 96),Z1068,Z1068⟩,⟨(R u107 Z2238 107),(R Z5758 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3339,Z7200,Z3339,Z3339⟩,(R Z4474 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4937 u84 84) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1497,(R (R (R Z5423 u86 86) u87 87) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2509 113),(R Z6242 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3672,Z7455,Z3672,Z3672⟩⟩,⟨⟨Z463,(R Z5072 u78 78),Z463,Z463⟩,⟨Z1755,(R Z5535 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2719 113),Z6785,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4081 u96 96)⟩,⟨⟨(R Z746 u16 16),(R Z5164 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2054,(R (R Z5664 u96 96) u102 102),Z2054,Z2054⟩,⟨(R u92 Z3082 92),Z7005,(R u92 Z3082 92),(R u92 Z3082 92)⟩,(R (R Z4276 u84 84) u96 96)⟩,⟨⟨Z1159,(R Z5274 u96 96),Z1159,Z1159⟩,⟨(R u107 Z2270 107),(R Z5787 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3434,(R Z7303 u16 16),Z3434,Z3434⟩,Z4530⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4979 u90 90),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1525,(R (R Z5454 u86 86) u96 96),Z1525,Z1525⟩,⟨(R u49 Z2527 49),Z6314,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3715,Z7533,Z3715,Z3715⟩⟩,⟨⟨Z512,(R (R Z5091 u78 78) u86 86),Z512,Z512⟩,⟨Z1837,(R (R Z5563 u87 87) u102 102),Z1837,Z1837⟩,⟨(R u120 Z2815 120),Z6852,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5198 u84 84) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5693,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3151 109),(R Z7064 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩,(R (R Z4330 u86 86) u96 96)⟩,⟨⟨Z1279,Z5311,Z1279,Z1279⟩,⟨(R u45 Z2312 45),(R Z5829 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3488,(R Z7326 u16 16),Z3488,Z3488⟩,(R Z4578 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1371,(R (R Z5351 u84 84) u90 90),Z1371,Z1371⟩,⟨(R u45 Z2338 45),Z6042,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3566,(R Z7370 u16 16),Z3566,Z3566⟩⟩,⟨⟨(R Z321 u8 8),(R Z5015 u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1585,(R Z5480 u86 86),Z1585,Z1585⟩,⟨(R u113 Z2602 113),Z6630,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3816,Z7627,Z3816,Z3816⟩⟩,⟨⟨(R u92 Z599 92),(R (R (R Z5119 u78 78) u90 90) u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u45 Z1892 45),(R (R Z5611 u90 90) u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2946,(R Z6921 u16 16),Z2946,Z2946⟩,(R Z4170 u78 78)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5234 u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u43 Z2224 43),Z5735,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3263,(R Z7177 u16 16),Z3263,Z3263⟩,(R (R Z4430 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4911 u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u92 (R (R Z1461 u84 84) u90 90) 92) u96 96),(R (R Z5392 u84 84) u102 102),(R (R u92 (R (R Z1461 u84 84) u90 90) 92) u96 96),(R (R u92 (R (R Z1461 u84 84) u90 90) 92) u96 96)⟩,⟨Z2483,(R Z6170 u16 16),Z2483,Z2483⟩,⟨Z3620,Z7407,Z3620,Z3620⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5055,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z5515 u87 87) u90 90),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u120 Z2660 120),Z6755,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3881⟩,⟨⟨(R u109 Z660 109),(R Z5147 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2018,(R Z5637 u90 90),Z2018,Z2018⟩,⟨(R u107 Z3031 107),Z6950,(R u107 Z3031 107),(R u107 Z3031 107)⟩,Z4230⟩,⟨⟨(R Z1093 u86 86),Z5257,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2242,(R (R Z5763 u96 96) u102 102),Z2242,Z2242⟩,⟨Z3359,Z7261,Z3359,Z3359⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4953 u86 86) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1507,(R (R Z5428 u86 86) u87 87),Z1507,Z1507⟩,⟨(R u113 Z2515 113),(R Z6258 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3682,Z7459,Z3682,Z3682⟩⟩,⟨⟨Z474,(R (R Z5076 u78 78) u84 84),Z474,Z474⟩,⟨(R Z1780 u102 102),(R (R Z5542 u87 87) u96 96),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2731,Z6798,Z2731,Z2731⟩,Z4088⟩,⟨⟨Z753,(R (R Z5171 u78 78) u102 102),Z753,Z753⟩,⟨Z2080,(R Z5669 u96 96),Z2080,Z2080⟩,⟨(R u92 Z3098 92),Z7023,(R u92 Z3098 92),(R u92 Z3098 92)⟩,(R Z4302 u84 84)⟩,⟨⟨Z1163,Z5284,Z1163,Z1163⟩,⟨(R u107 Z2274 107),Z5797,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3451,(R Z7309 u16 16),Z3451,Z3451⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4984 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1533,(R Z5458 u86 86),Z1533,Z1533⟩,⟨(R u49 Z2531 49),Z6334,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3735,Z7539,Z3735,Z3735⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z5096 u78 78) u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1853,(R Z5574 u87 87),Z1853,Z1853⟩,⟨(R u120 Z2821 120),Z6859,(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R (R Z4138 u78 78) u90 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5209 u86 86) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2175,Z5701,Z2175,Z2175⟩,⟨(R u126 Z3202 126),Z7073,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4350 u86 86)⟩,⟨⟨(R Z1302 u90 90),(R (R Z5316 u84 84) u86 86),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 Z2316 109),Z5840,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3496,(R Z7330 u16 16),Z3496,Z3496⟩,(R Z4592 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4674,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1384 u28 28),(R (R Z5373 u84 84) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6052,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3574,(R Z7379 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R u72 Z331 72),Z5026,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1589,(R (R Z5487 u86 86) u102 102),Z1589,Z1589⟩,⟨(R u113 Z2614 113),(R Z6715 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3830,Z7776,Z3830,Z3830⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z5126 u78 78) u90 90),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1950,(R (R Z5617 u90 90) u102 102),Z1950,Z1950⟩,⟨(R u126 Z2973 126),(R Z6927 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩,(R Z4186 u78 78)⟩,⟨⟨Z993,(R Z5238 u90 90),Z993,Z993⟩,⟨(R u107 Z2228 107),Z5742,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3283 64),(R Z7182 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩,(R Z4448 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4922 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u92 (R (R Z1465 u84 84) u90 90) 92) u96 96),(R Z5409 u84 84),(R (R u92 (R (R Z1465 u84 84) u90 90) 92) u96 96),(R (R u92 (R (R Z1465 u84 84) u90 90) 92) u96 96)⟩,⟨(R u49 Z2490 49),Z6182,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3637,Z7417,Z3637,Z3637⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z5060 u78 78) u90 90),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5521 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2678 u84 84),(R Z6770 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(R Z4052 u78 78)⟩,⟨⟨(R Z692 u16 16),(R (R Z5151 u78 78) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z2043,(R Z5644 u90 90),Z2043,Z2043⟩,⟨(R u107 Z3041 107),Z6965,(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z4242⟩,⟨⟨Z1103,Z5263,Z1103,Z1103⟩,⟨(R u43 Z2246 43),(R Z5769 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3380,(R Z7293 u16 16),Z3380,Z3380⟩,Z4512⟩⟩,⟨⟨⟨Z141,(R Z4959 u86 86),Z141,Z141⟩,⟨Z1516,(R (R Z5436 u86 86) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2519 113),(R Z6270 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3688,Z7465,Z3688,Z3688⟩⟩,⟨⟨Z489,(R (R (R Z5080 u78 78) u84 84) u102 102),Z489,Z489⟩,⟨(R u43 Z1789 43),(R (R Z5546 u87 87) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2757 u56 56),Z6810,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4100⟩,⟨⟨Z775,(R Z5178 u78 78),Z775,Z775⟩,⟨(R u72 Z2084 72),Z5677,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7039,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩,(R (R Z4314 u86 86) u87 87)⟩,⟨⟨(R Z1169 u24 24),(R Z5291 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u107 Z2278 107),Z5806,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3456,(R Z7314 u16 16),Z3456,Z3456⟩,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4997,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1573,(R (R Z5464 u86 86) u96 96),Z1573,Z1573⟩,⟨(R u113 Z2552 113),Z6416,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3759,Z7547,Z3759,Z3759⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5102 u78 78) u87 87) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1862,(R Z5585 u87 87),Z1862,Z1862⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6875,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,(R Z4146 u78 78)⟩,⟨⟨Z894,(R Z5215 u86 86),Z894,Z894⟩,⟨Z2180,(R Z5710 u96 96),Z2180,Z2180⟩,⟨(R (R u126 Z3206 126) u128 128),Z7092,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩,(R Z4380 u87 87)⟩,⟨⟨Z1313,(R (R Z5320 u84 84) u86 86),Z1313,Z1313⟩,⟨(R u109 Z2322 109),Z5851,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3519,(R Z7347 u16 16),Z3519,Z3519⟩,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4698,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1389 92),(R (R Z5377 u84 84) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6072,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3591,(R Z7385 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5035 u102 102),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1610,(R Z5493 u86 86),Z1610,Z1610⟩,⟨Z2628,Z6724,Z2628,Z2628⟩,⟨Z3854,Z7782,Z3854,Z3854⟩⟩,⟨⟨Z618,(R Z5131 u78 78),Z618,Z618⟩,⟨Z1962,(R Z5624 u90 90),Z1962,Z1962⟩,⟨Z2986,Z6932,Z2986,Z2986⟩,(R Z4202 u90 90)⟩,⟨⟨Z1044,(R Z5242 u90 90),Z1044,Z1044⟩,⟨(R u107 Z2233 107),(R (R Z5753 u96 96) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3325,Z7188,Z3325,Z3325⟩,(R Z4460 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4931,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1490,(R (R Z5419 u86 86) u87 87),Z1490,Z1490⟩,⟨(R u49 Z2505 49),(R Z6235 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3654,Z7435,Z3654,Z3654⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5065 u78 78) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1731,(R Z5531 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2712 113),(R Z6776 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4070 u90 90)⟩,⟨⟨Z696,(R (R Z5157 u78 78) u102 102),Z696,Z696⟩,⟨Z2048,Z5658,Z2048,Z2048⟩,⟨Z3047,Z7001,Z3047,Z3047⟩,(R (R Z4254 u84 84) u86 86)⟩,⟨⟨Z1113,(R (R Z5269 u96 96) u102 102),Z1113,Z1113⟩,⟨(R u43 Z2250 43),(R Z5776 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3417,(R Z7299 u16 16),Z3417,Z3417⟩,Z4520⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4965 u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1520,(R (R Z5444 u86 86) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2523 49),(R Z6286 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3708,Z7483,Z3708,Z3708⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5085 u78 78) u84 84),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u107 Z1819 107),(R Z5552 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2787,Z6848,Z2787,Z2787⟩,Z4112⟩,⟨⟨(R u72 Z812 72),(R Z5186 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u120 (R u72 Z2094 72) 120),(R Z5686 u102 102),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R u109 Z3143 109),(R Z7059 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R Z4322 u86 86)⟩,⟨⟨Z1254,Z5300,Z1254,Z1254⟩,⟨(R u45 Z2308 45),(R Z5820 u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3463,(R Z7321 u16 16),Z3463,Z3463⟩,(R Z4566 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5004 u102 102),Z247,Z247⟩,⟨Z1577,(R (R Z5468 u86 86) u96 96),Z1577,Z1577⟩,⟨(R u113 Z2557 113),Z6430,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3763,Z7598,Z3763,Z3763⟩⟩,⟨⟨Z565,(R (R Z5109 u78 78) u87 87),Z565,Z565⟩,⟨Z1877,(R Z5597 u90 90),Z1877,Z1877⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6902,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,(R Z4154 u78 78)⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R Z5221 u86 86),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z2203,(R Z5716 u96 96),Z2203,Z2203⟩,⟨Z3211,Z7139,Z3211,Z3211⟩,(R (R Z4392 u87 87) u102 102)⟩,⟨⟨Z1317,(R (R Z5326 u84 84) u86 86),Z1317,Z1317⟩,⟨(R u109 Z2326 109),Z5867,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3536,(R Z7351 u16 16),Z3536,Z3536⟩,(R Z4628 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23129 ok23129)
