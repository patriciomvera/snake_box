import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s28147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163272884288) (lf 57349) (lf 57349)) (node (lf 1351139264657915916) (lf 950357387305697292) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 7583965257) (lf 8707610878401625505806) (lf 7583965257) (lf 7583965257)) (node (lf 1117027414004498644) (lf 8707800059272789360708) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2885804043) (lf 123155503644696) (lf 2885804043) (lf 2885804043)) (node (lf 9076653868811560468630) (lf 1098994318964588586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 936842191719497770) (lf 15101272265) (lf 15101272265)) (lf 3162371)) (node (node (lf 1237015) (lf 9372062982216054931510) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 666607515668217864) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1153025969217847332) (lf 876647) (lf 876647)) (lf 3178809)) (node (node (lf 105014166282391) (lf 113263120072776) (lf 105014166282391) (lf 105014166282391)) (node (lf 8634004080183119200394) (lf 87970325954572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016101) (lf 9003074050948594499626) (lf 16712016101) (lf 16712016101)) (lf 3506545))) (node (node (node (lf 1089541) (lf 13691543628) (lf 1089541) (lf 1089541)) (node (lf 16040583311) (lf 1071979316391034894) (lf 16040583311) (lf 16040583311)) (node (lf 1744981) (lf 8560226076996030562318) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1153055660864077932) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 9150422816960100646942) (lf 1171471) (lf 1171471)) (node (lf 1515673) (lf 116011630624828) (lf 1515673) (lf 1515673)) (node (lf 1810643) (lf 127554087092284) (lf 1810643) (lf 1810643)) (lf 3375377)) (node (node (lf 1253401) (lf 918836586081779770) (lf 1253401) (lf 1253401)) (node (lf 8412670172896167502018) (lf 8707601867903835865096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 8707628905994274553894) (lf 1990819) (lf 1990819)) (lf 3260741)) (node (node (lf 1400995) (lf 136353133035596) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 1153012773467504652) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 1153025970560024632) (lf 15772246187) (lf 15772246187)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1144050657881211000) (lf 13221601413) (lf 13221601413)) (node (lf 16443187379) (lf 129756533358700) (lf 16443187379) (lf 16443187379)) (node (lf 974919) (lf 747678906030800916) (lf 974919) (lf 974919)) (lf 2056315)) (node (node (lf 5435924489) (lf 1144001175227334686) (lf 5435924489) (lf 5435924489)) (node (lf 4362575931) (lf 1071972722542493758) (lf 4362575931) (lf 4362575931)) (node (lf 6241820749) (lf 140751448309840) (lf 6241820749) (lf 6241820749)) (lf 3522841)) (node (node (lf 3959676955) (lf 1144016568390123578) (lf 3959676955) (lf 3959676955)) (node (lf 40136939708425) (lf 855758700152324104) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 8707800042780114944038) (lf 15638241477) (lf 15638241477)) (lf 3375445)) (node (node (lf 12282290311) (lf 139652204838996) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929465414) (lf 1044912086343712780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584176538450182222) (lf 1062957271447273532) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 13087473688))) (node (node (node (lf 7305658333200028598407) (lf 10201071640) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638441930791) (lf 122606687060006) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 828752502127525924) (lf 2023575) (lf 2023575)) (lf 141304358985919)) (node (node (lf 1243006692703223812) (lf 12214337590) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015911309471) (lf 140753327874156) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 1153014974101405732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863)) (node (node (lf 14832279693) (lf 1144030862041055296) (lf 14832279693) (lf 14832279693)) (node (lf 114912455598217) (lf 8781587002582412951560) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1071950177185005610) (lf 16577847527) (lf 16577847527)) (lf 3162467)) (node (node (lf 1400875) (lf 950352988990685192) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 8781713105571002810380) (lf 53331750412365) (lf 53331750412365)) (node (lf 8255348851) (lf 1099009158747635772) (lf 8255348851) (lf 8255348851)) (lf 12214255651)))) (node (node (node (node (lf 1106053) (lf 10939662400) (lf 1106053) (lf 1106053)) (node (lf 1564843) (lf 1004407179904008204) (lf 1564843) (lf 1564843)) (node (lf 123709085573321) (lf 828740400788733966) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 1153049061109858372) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624254603) (lf 9372062965723380514840) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136281) (lf 1062965522482430002) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564270233) (lf 140748898172970) (lf 14564270233) (lf 14564270233)) (lf 3252619)) (node (node (lf 2080563207) (lf 954865381221597242) (lf 2080563207) (lf 2080563207)) (node (lf 1613893) (lf 87970057519112) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1153029267752779812) (lf 1892581) (lf 1892581)) (lf 3244351)) (node (node (lf 8191210140627843072142) (lf 116561655005256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928820162573) (lf 6272631652368769122316) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 1044932977064640562) (lf 1925227) (lf 1925227)) (lf 3228021))) (node (node (node (lf 4630585349) (lf 1008922871206674467) (lf 4630585349) (lf 4630585349)) (node (lf 11289668611578869858322) (lf 950363984912433172) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974726248130400632852) (lf 8707908115977032499214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466033208)) (node (node (lf 9961593097067773902854) (lf 86868935311390) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1531963) (lf 127558314950716) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 1044939577892864062) (lf 2056415) (lf 2056415)) (lf 3490065)) (node (node (lf 10330573028832560988180) (lf 113262180548666) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412670172895966150788) (lf 8707610875103090622472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 855775192826740774) (lf 7315726437) (lf 7315726437)) (lf 3408201)) (node (node (lf 1351813) (lf 116562057658446) (lf 1351813) (lf 1351813)) (node (lf 130306960629957) (lf 7674611223571009454092) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194661) (lf 8707800052675719594040) (lf 7584194661) (lf 7584194661)) (lf 3441023))) (node (node (node (lf 1105927) (lf 7379409281792660979736) (lf 1105927) (lf 1105927)) (node (lf 12416491669) (lf 950352990869733412) (lf 12416491669) (lf 12416491669)) (node (lf 1777875) (lf 1153014973027663892) (lf 1777875) (lf 1777875)) (lf 17114816699)) (node (node (lf 149538950201352) (lf 7379535399074901999670) (lf 149538950201352) (lf 149538950201352)) (node (lf 35738356244511) (lf 1062965523690389572) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 140753461575790) (lf 14832804045) (lf 14832804045)) (lf 3473695)) (node (node (lf 1532059) (lf 954873077803057216) (lf 1532059) (lf 1532059)) (node (lf 44535120437257) (lf 1062924286098374664) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1153051258119880742) (lf 15906676901) (lf 15906676901)) (lf 3359063)) (node (node (lf 1515687) (lf 136354475212896) (lf 1515687) (lf 1515687)) (node (lf 100949364644899552838074382) (lf 7674701295563557027852) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 1044949469739221052) (lf 16040911055) (lf 16040911055)) (lf 900827138461597726))) (node (node (node (lf 4899151881) (lf 900803495874592792) (lf 4899151881) (lf 4899151881)) (node (lf 65424767508519) (lf 140751649685542) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901717) (lf 1062939682751217700) (lf 8120901717) (lf 8120901717)) (lf 140204578889919)) (node (node (lf 10268876947) (lf 9150485880549023481910) (lf 10268876947) (lf 10268876947)) (node (lf 140200551866527) (lf 6051162634893771505672) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457315920) (lf 8707691955289546227748) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244331)) (node (node (lf 120957017735308) (lf 136347495825472) (lf 120957017735308) (lf 120957017735308)) (node (lf 8560226109437932765320) (lf 1153049057083326472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 8707718980185845383210) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178857)) (node (node (lf 1053944578863022218) (lf 950367282642059272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434569) (lf 87970460172302) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662515) (lf 8560172060188781084734) (lf 16443662515) (lf 16443662515)) (lf 1144021519950659638)))) (node (node (node (node (lf 1138823) (lf 139648916504640) (lf 1138823) (lf 1138823)) (node (lf 1368207) (lf 1062965519932293132) (lf 1368207) (lf 1368207)) (node (lf 123159329751240) (lf 1044913185855340558) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130791) (lf 1153049061915164752) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 7379517371482252951582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11511308769138242404376) (lf 950367285863284792) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 761883) (lf 101165807665208) (lf 761883) (lf 761883)) (lf 3318163)) (node (node (lf 10268893319) (lf 12482773050) (lf 10268893319) (lf 10268893319)) (node (lf 97926681079912863791333380) (lf 1044923083607834632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1153035864822644772) (lf 1876131) (lf 1876131)) (lf 3408193)) (node (node (lf 15100813465) (lf 139651399532616) (lf 15100813465) (lf 15100813465)) (node (lf 100344827939109294114947084) (lf 7231862344203410636812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255266859) (lf 1153025970157371442) (lf 8255266859) (lf 8255266859)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 12550856883) (lf 1062965520469164052) (lf 12550856883) (lf 12550856883)) (node (lf 8117540287063797563540) (lf 765699907515662356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303956283625)) (node (node (lf 10671480967) (lf 7822320294045380313118) (lf 10671480967) (lf 10671480967)) (node (lf 34638576115755) (lf 130856044576828) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 936856485370658884) (lf 1728667) (lf 1728667)) (lf 3195157)) (node (node (lf 88520954912905) (lf 116560715481146) (lf 88520954912905) (lf 88520954912905)) (node (lf 13893181639) (lf 7674611221371986198536) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 1062940778772791334) (lf 7852630117) (lf 7852630117)) (lf 3391821)) (node (node (lf 1324087979878400006) (lf 13825343566) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8707854109071898132676) (lf 1153014972490792972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833233612) (lf 1153052358839484472) (lf 130307833233612) (lf 130307833233612)) (lf 878288798956634136))) (node (node (node (lf 2617368583) (lf 8264961083723387158552) (lf 2617368583) (lf 2617368583)) (node (lf 101167016476820) (lf 950373881590972452) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777815) (lf 1062930883168141332) (lf 1777815) (lf 1777815)) (lf 2089087)) (node (node (lf 3422724115) (lf 9150422830154240180278) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956063) (lf 1098994321514725456) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 1153012775078117412) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 12550627475) (lf 13690830912) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874249) (lf 7231979435594699227144) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 828755793951522858) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3318163)) (node (node (lf 1351817) (lf 1144050653250650224) (lf 1351817) (lf 1351817)) (node (lf 131405666967751) (lf 1153029266142167052) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946257) (lf 140751447654460) (lf 62129856946257) (lf 62129856946257)) (lf 1116999920575774750))) (node (node (node (lf 13490004103) (lf 9371864807339775852568) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730989123407757334) (lf 950363986388828202) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 936839992696242214) (lf 6510288921) (lf 6510288921)) (lf 9445881518900173848766)) (node (node (lf 1253525) (lf 8265096208204882935862) (lf 1253525) (lf 1253525)) (node (lf 17114325151) (lf 7674476113383164837896) (lf 17114325151) (lf 17114325151)) (node (lf 123709622460577) (lf 936838887815741476) (lf 123709622460577) (lf 123709622460577)) (lf 3506477)) (node (node (lf 34636696870927) (lf 1144050653250650176) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663051) (lf 6272532573176966791180) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 8707746001783609655338) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162479)) (node (node (lf 4093992973) (lf 1004417075240370184) (lf 4093992973) (lf 4093992973)) (node (lf 7583965263) (lf 1071944681774759950) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 8707800055974254477374) (lf 2007157) (lf 2007157)) (lf 1008913531397734458)))) (node (node (node (node (lf 1335435) (lf 1117002671837872200) (lf 1335435) (lf 1335435)) (node (lf 1958031) (lf 950352989393338382) (lf 1958031) (lf 1958031)) (node (lf 1745107) (lf 7674701296663068655630) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 8781713156148537688168) (lf 17114783975) (lf 17114783975))) (node (node (lf 630797) (lf 837756396404949022) (lf 630797) (lf 630797)) (node (lf 16711622839) (lf 1071972722139840568) (lf 16711622839) (lf 16711622839)) (node (lf 1007691) (lf 140749837697080) (lf 1007691) (lf 1007691)) (lf 3178761)) (node (node (lf 10671546503) (lf 8265042167208377647162) (lf 10671546503) (lf 10671546503)) (node (lf 125907840344261) (lf 738665109706276872) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 9003074047650059616292) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 352291) (lf 116561923440716) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 8781388846397831544844) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1044936275599523896) (lf 15906726059) (lf 15906726059)) (lf 3506553))) (node (node (node (lf 10000343173) (lf 1597552) (lf 10000343173) (lf 10000343173)) (node (lf 16308986035) (lf 116011631378500) (lf 16308986035) (lf 16308986035)) (node (lf 729159) (lf 6125057704176870785044) (lf 729159) (lf 729159)) (lf 9445854497302812229816)) (node (node (lf 927828394254614662) (lf 113260301500446) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1126004372998078634) (lf 17181696060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956932425629850) (lf 1044949473497514064) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408153)) (node (node (lf 7969822186296669536392) (lf 123157785346106) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13893165191) (lf 801715504489578504) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 8707718977986822127654) (lf 7852564517) (lf 7852564517)) (lf 3359055)) (node (node (lf 10847144912192639614982) (lf 9150593983432754987092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 8707691942095406694412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1071961172301299772) (lf 1957999) (lf 1957999)) (lf 900827138058944536))) (node (node (node (lf 13355786375) (lf 102264782405656) (lf 13355786375) (lf 13355786375)) (node (lf 134152767963284) (lf 140752454975524) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023647) (lf 1153029266679037972) (lf 2023647) (lf 2023647)) (lf 14093884494345342271550)) (node (node (lf 12013723795) (lf 927841584031465526) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672799) (lf 140753059438696) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 7674611236765148987428) (lf 1827023) (lf 1827023)) (lf 3162407)) (node (node (lf 10403094669) (lf 13825065024) (lf 10403094669) (lf 10403094669)) (node (lf 99135754527527676485861384) (lf 8707745983091911983112) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 882798990016872490) (lf 7047274535) (lf 7047274535)) (lf 3473761)) (node (node (lf 1515657) (lf 1004379691844468744) (lf 1515657) (lf 1515657)) (node (lf 8781650092566125265038) (lf 9002947933666353479692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657386792662171728) (lf 140753058463804) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 878304194132918326))) (node (node (node (lf 13490135177) (lf 9150539907251877609496) (lf 13490135177) (lf 13490135177)) (node (lf 9076653869361651925158) (lf 1044951123436044330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 828755800662409258) (lf 15101272277) (lf 15101272277)) (lf 141304291852512)) (node (node (lf 14295441557) (lf 123157516910646) (lf 14295441557) (lf 14295441557)) (node (lf 1441187619047702584) (lf 639585917903945736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8302034753247350751392) (lf 1098968476816998436) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277107)) (node (node (lf 10551960982613777399822) (lf 918844282663174216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15772262603) (lf 1152999579327774732) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 1153035865225297962) (lf 136904835915977) (lf 136904835915977)) (lf 3408241)) (node (node (lf 7315365925) (lf 140751649439752) (lf 7315365925) (lf 7315365925)) (node (lf 6510223437) (lf 7674584203072756809742) (lf 6510223437) (lf 6510223437)) (node (lf 16712114419) (lf 8781713133058793504830) (lf 16712114419) (lf 16712114419)) (lf 12483584058))))) (node (node (node (node (node (lf 90119) (lf 116559171977280) (lf 90119) (lf 90119)) (node (lf 1351139265865924620) (lf 950360685840629772) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 7584096337) (lf 765690006005432334) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 9002947964452679057476) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 9371954879332323426328) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 140751649718314) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 1044928582776586282) (lf 16711950553) (lf 16711950553)) (lf 3187075)) (node (node (lf 2080579607) (lf 139650191573046) (lf 2080579607) (lf 2080579607)) (node (lf 1614019) (lf 7674512142180183867400) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 7674728330355460833316) (lf 942183) (lf 942183)) (lf 3277113)) (node (node (lf 8191075032088930599054) (lf 8265096218100487585864) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1679437) (lf 936836692819181580) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1153051258388316202) (lf 15638241481) (lf 15638241481)) (lf 3539313))) (node (node (node (lf 872488965) (lf 13691805772) (lf 872488965) (lf 872488965)) (node (lf 1071961176328683662) (lf 950350790772703252) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 64327135043605) (lf 8707800029585975410702) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295481) (lf 1153055660998295662) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080497675) (lf 102265185058846) (lf 2080497675) (lf 2080497675)) (node (lf 2039993) (lf 116012436029500) (lf 2039993) (lf 2039993)) (node (lf 1810635) (lf 129753110380604) (lf 1810635) (lf 1810635)) (lf 3408145)) (node (node (lf 31337759285257) (lf 112162668904506) (lf 31337759285257) (lf 31337759285257)) (node (lf 7822338331541218279556) (lf 1153011673687425032) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 801731997163995174) (lf 1597603) (lf 1597603)) (lf 3293509)) (node (node (lf 1466531) (lf 139651667968076) (lf 1466531) (lf 1466531)) (node (lf 130306960662733) (lf 6789167508031340363788) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 7674728341350577111096) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 17046986878) (lf 11074183301) (lf 11074183301)) (node (lf 12013838485) (lf 130856044986478) (lf 12013838485) (lf 12013838485)) (node (lf 581655) (lf 8560036929110215540756) (lf 581655) (lf 581655)) (lf 8523833403)) (node (node (lf 149534520999944) (lf 136350046027806) (lf 149534520999944) (lf 149534520999944)) (node (lf 173727132655674) (lf 140752455188542) (lf 173727132655674) (lf 173727132655674)) (node (lf 15101305045) (lf 1062977066146562152) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 1302683) (lf 136351925076026) (lf 1302683) (lf 1302683)) (node (lf 57729796874311) (lf 882780298319200264) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 8707908129171172032550) (lf 15638241445) (lf 15638241445)) (lf 3391829)) (node (node (lf 12282290311) (lf 1117015860944175200) (lf 12282290311) (lf 12282290311)) (node (lf 100948774286038799349235726) (lf 1062926485121630220) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 1071964470836232252) (lf 17114718443) (lf 17114718443)) (lf 1144021517937393688))) (node (node (node (lf 1122313) (lf 7527172385566955733016) (lf 1122313) (lf 1122313)) (node (lf 34638441930775) (lf 1062940778772979750) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002143725928598) (lf 90170691387428) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358953199)) (node (node (lf 1243039678253408274) (lf 1144014369366474806) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 140200551866551) (lf 140753462091886) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 801730897652367396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247)) (node (node (lf 87971266199692) (lf 123152819290176) (lf 87971266199692) (lf 87971266199692)) (node (lf 128106595131529) (lf 9002947931467330224136) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1098971775351881770) (lf 16040911047) (lf 16040911047)) (lf 3195235)) (node (node (lf 10994736881380117200906) (lf 950360685572194312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434573) (lf 1153051256375050252) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679219) (lf 140753461166140) (lf 7852679219) (lf 7852679219)) (lf 12215148598)))) (node (node (node (node (lf 1138821) (lf 13087146048) (lf 1138821) (lf 1138821)) (node (lf 1400975) (lf 950367282910494732) (lf 1400975) (lf 1400975)) (node (lf 123709085556937) (lf 855761998687207438) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800631) (lf 8781713136357328388164) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476787339) (lf 139648178307096) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023577) (lf 140751649783858) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711884953) (lf 97867272781874) (lf 16711884953) (lf 16711884953)) (lf 3260675)) (node (node (lf 3691241495) (lf 1008908577555349562) (lf 3691241495) (lf 3691241495)) (node (lf 46734412161093) (lf 855771899257929736) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 8560226089090658467876) (lf 1925349) (lf 1925349)) (lf 3277119)) (node (node (lf 8191210140077751713934) (lf 123158724870216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 59928551661581) (lf 6789140486433576091660) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1062947375842558002) (lf 7449976939) (lf 7449976939)) (lf 3277173))) (node (node (node (lf 1409392645) (lf 1008922871206674499) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357227327522) (lf 950367283447365652) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134704738771141) (lf 8781695092272004923406) (lf 134704738771141) (lf 134704738771141)) (lf 13872496543862660726840)) (node (node (lf 10671480971) (lf 1116979577060065310) (lf 10671480971) (lf 10671480971)) (node (lf 34638710399027) (lf 129749620514876) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826971) (lf 1062953976402378814) (lf 1826971) (lf 1826971)) (lf 3522833)) (node (node (lf 10330573028832560988168) (lf 9371873833230728282170) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630279) (lf 1153012773199069192) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 882796790993616934) (lf 7852597349) (lf 7852597349)) (lf 3424585)) (node (node (lf 1876133) (lf 1008919573745631310) (lf 1876133) (lf 1876133)) (node (lf 121509793800333) (lf 8560054939110678544396) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 1153049060304551992) (lf 7584194637) (lf 7584194637)) (lf 3473791))) (node (node (node (lf 1006706695) (lf 86871619387416) (lf 1006706695) (lf 1006706695)) (node (lf 16443187365) (lf 90165524004900) (lf 16443187365) (lf 16443187365)) (node (lf 1827033) (lf 882786895388966932) (lf 1827033) (lf 1827033)) (lf 16846315707)) (node (node (lf 149538950184968) (lf 7527109351664846848054) (lf 149538950184968) (lf 149538950184968)) (node (lf 69823350956091) (lf 140751649931332) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 747687702123823140) (lf 1810645) (lf 1810645)) (lf 3490079)) (node (node (lf 10671579283) (lf 13422362688) (lf 10671579283) (lf 10671579283)) (node (lf 57730333745221) (lf 1071931485487333384) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 801734196187250730) (lf 16443547845) (lf 16443547845)) (lf 3408215)) (node (node (lf 1368201) (lf 9372063005305799114848) (lf 1368201) (lf 1368201)) (node (lf 114912858300615) (lf 8707718963693170966540) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 1062963868517138492) (lf 17114718415) (lf 17114718415)) (lf 954870333990141982))) (node (node (node (lf 9740205143286557491204) (lf 9150485864056349065240) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34638307680295) (lf 950357389318963242) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 140748495519780) (lf 5973385241) (lf 5973385241)) (lf 9445881521099734106334)) (node (node (lf 10268876947) (lf 109963377180726) (lf 10268876947) (lf 10268876947)) (node (lf 12819292319) (lf 630578718649188360) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 1153022670682914852) (lf 141302345474257) (lf 141302345474257)) (lf 3260715)) (node (node (lf 120956615032972) (lf 917568) (lf 120956615032972) (lf 120956615032972)) (node (lf 8560262138234951729288) (lf 8781713103371979554824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 1153025969620500522) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 4093992997) (lf 936823494854443016) (lf 4093992997) (lf 4093992997)) (node (lf 5436465225) (lf 936836692953399310) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 8707746012778725933118) (lf 16577880243) (lf 16577880243)) (lf 107214866481210)))) (node (node (node (node (lf 1204359) (lf 139651063988288) (lf 1204359) (lf 1204359)) (node (lf 1958055) (lf 1098994316951322636) (lf 1958055) (lf 1958055)) (node (lf 123159329734856) (lf 1062927584633257998) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712130743) (lf 8781713142954398154832) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 9150404802561591132190) (lf 1155085) (lf 1155085)) (node (lf 1405189058262908952) (lf 950373882933149752) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 680011) (lf 855785095008075832) (lf 680011) (lf 680011)) (lf 3350935)) (node (node (lf 12282175639) (lf 1144016568389730362) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115941660810297348) (lf 1062937482117349384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 8707908128071660404772) (lf 1925351) (lf 1925351)) (lf 3440961)) (node (node (lf 123156108132504) (lf 8265069198701746569292) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939109294114897932) (lf 7674584201973245181964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 7674728338052042227762) (lf 16040960235) (lf 16040960235)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 136350381572208) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 140751649538068) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 87970862825492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303956283609)) (node (node (lf 113810124955783) (lf 9150485867354883948574) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816351084699) (lf 130856849883196) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 1044942876427747396) (lf 2056395) (lf 2056395)) (lf 3277077)) (node (node (lf 6789122479188201341064) (lf 9371900854828492554298) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15503794375) (lf 8560054936911655288840) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1071947978161750054) (lf 7315693637) (lf 7315693637)) (lf 3457357)) (node (node (lf 1324114369164140578) (lf 136353267253326) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8117504253868195217548) (lf 801717703512834060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906717900) (lf 882809985133166652) (lf 15906717900) (lf 15906717900)) (lf 878301993096364056))) (node (node (node (lf 9597689991) (lf 100065759117336) (lf 9597689991) (lf 9597689991)) (node (lf 134152768077988) (lf 1004417077119418404) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728711) (lf 1071938082557100052) (lf 1728711) (lf 1728711)) (lf 14093884496544902529118)) (node (node (lf 82814444134824463330082835) (lf 102266795671606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638576148511) (lf 140752455336016) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 6789167521225479897124) (lf 1040479) (lf 1040479)) (lf 3260709)) (node (node (lf 12550627467) (lf 954876376337989696) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485877828) (lf 7674701293364533772296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 8707691958588081111082) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 1908901) (lf 17046683760) (lf 1908901) (lf 1908901)) (node (lf 8781650092566125297862) (lf 8560226075896518934540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913489) (lf 1062977062656868412) (lf 62129856913489) (lf 62129856913489)) (lf 10940039198))) (node (node (node (lf 10268778629) (lf 927825093638864920) (lf 10268778629) (lf 10268778629)) (node (lf 101717107957911) (lf 950367284923760682) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 1062940782262845478) (lf 8120901705) (lf 8120901705)) (lf 9408965512754617893054)) (node (node (lf 14295441557) (lf 9150539923744552026166) (lf 14295441557) (lf 14295441557)) (node (lf 1144019321196298398) (lf 8707493781512778776584) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 141302345441441) (lf 1044925280483246116) (lf 141302345441441) (lf 141302345441441)) (lf 3162419)) (node (node (lf 34636696838159) (lf 17046683712) (lf 34636696838159) (lf 34636696838159)) (node (lf 5302231115) (lf 639588116927201292) (lf 5302231115) (lf 5302231115)) (node (lf 13282196226605860044900) (lf 1153029268155433002) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3285391)) (node (node (lf 7315365931) (lf 1044951121154342920) (lf 7315365931) (lf 7315365931)) (node (lf 62127843418185) (lf 140748226936846) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528306159701) (lf 8781587032269226901566) (lf 66528306159701) (lf 66528306159701)) (lf 102265521045562)))) (node (node (node (node (lf 1597579) (lf 13423108168) (lf 1597579) (lf 1597579)) (node (lf 11476983951) (lf 1004396184921784334) (lf 11476983951) (lf 11476983951)) (node (lf 1728707) (lf 1153025967741452302) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 1153051262549065832) (lf 17114783927) (lf 17114783927))) (node (node (lf 13758472331) (lf 7379535385880762466334) (lf 13758472331) (lf 13758472331)) (node (lf 12416639129) (lf 140751649833016) (lf 12416639129) (lf 12416639129)) (node (lf 614427) (lf 104464342564924) (lf 614427) (lf 614427)) (lf 3293449)) (node (node (lf 12282224791) (lf 9150485882748046737466) (lf 12282224791) (lf 12282224791)) (node (lf 112713432342661) (lf 7231862342004387381256) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1153051257985663012) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 417827) (lf 1008918474234003532) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 1153011673955860492) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 1062950674377441336) (lf 16846282987) (lf 16846282987)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 139648916504688) (lf 13221568645) (lf 13221568645)) (node (lf 133603213631667) (lf 116012436684880) (lf 133603213631667) (lf 133603213631667)) (node (lf 974937) (lf 6272631656766815633428) (lf 974937) (lf 974937)) (lf 9187586568371679461560)) (node (node (lf 1006739465) (lf 116558836432926) (lf 1006739465) (lf 1006739465)) (node (lf 1126004372998078618) (lf 950367286265937982) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 1062963872007028816) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 7969822190145161576584) (lf 9371954898024021098554) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8486430125394151096454) (lf 7674647250169005228040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 7674728331454972461094) (lf 6778560549) (lf 6778560549)) (lf 3440975)) (node (node (lf 1499303) (lf 123159530176596) (lf 1499303) (lf 1499303)) (node (lf 8707854109071898083468) (lf 855760899175579660) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574799) (lf 140750239547452) (lf 69826572574799) (lf 69826572574799)) (lf 1008913529116033048))) (node (node (node (lf 10134610055) (lf 918817891968090136) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 950352991003951142) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 1153049057888632852) (lf 1826967) (lf 1826967)) (lf 115457101795695841518534718)) (node (node (lf 12013756563) (lf 954863182198341686) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893935570974) (lf 1071986467847127148) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 2089183) (lf 8560054952304818077732) (lf 2089183) (lf 2089183)) (lf 3211559)) (node (node (lf 10805747853) (lf 1144027563506122816) (lf 10805747853) (lf 10805747853)) (node (lf 110514274869385) (lf 1153029265873731592) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 936842186350624810) (lf 7449927719) (lf 7449927719)) (lf 3490145)) (node (node (lf 1908921) (lf 950340894362599432) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 1153035863212032012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662138960) (lf 1071986461069115452) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 100066497790006))) (node (node (node (lf 900803497552822404) (lf 116558433779736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653869361651925142) (lf 1062965521945559082) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 93469226270762) (lf 14564368585) (lf 14564368585)) (lf 17249059040)) (node (node (lf 1220741) (lf 9371954895824997842998) (lf 1220741) (lf 1220741)) (node (lf 175926223028284) (lf 7010402333927667777544) (lf 175926223028284) (lf 175926223028284)) (node (lf 9445746397716005191840) (lf 140748494700580) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359031)) (node (node (lf 10551960982613777367054) (lf 7822347338732888768584) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13758980235) (lf 666609714691473420) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 8707908131370195288106) (lf 16712016103) (lf 16712016103)) (lf 3441009)) (node (node (lf 7315169293) (lf 950349690724188172) (lf 7315169293) (lf 7315169293)) (node (lf 7583965261) (lf 8707601871202370748430) (lf 7583965261) (lf 7583965261)) (node (lf 136905641205973) (lf 1153051259730493502) (lf 136905641205973) (lf 136905641205973)) (lf 13087752250))))) (node (node (node (node (node (lf 155655) (lf 116561319460928) (lf 155655) (lf 155655)) (node (lf 1351139265865875468) (lf 116007872462860) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 114912858317001) (lf 7674611224670521081870) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147507) (lf 1153035866970128452) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403029131) (lf 10201464856) (lf 10403029131) (lf 10403029131)) (node (lf 35737953558553) (lf 140752455024682) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 1062942981286101034) (lf 15101272217) (lf 15101272217)) (lf 3195139)) (node (node (lf 3691192343) (lf 900822184887844922) (lf 3691192343) (lf 3691192343)) (node (lf 1630403) (lf 765699906710355976) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 8560172045895129923620) (lf 942187) (lf 942187)) (lf 3195197)) (node (node (lf 8191210140627843104918) (lf 954873079682203720) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 59928820162629) (lf 1062937482385784844) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016073) (lf 1153055656434892842) (lf 16712016073) (lf 16712016073)) (lf 3178869))) (node (node (node (lf 1409359877) (lf 13825761358) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 950352989795991572) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 8781587005880947834894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528306077753)) (node (node (lf 2080497671) (lf 9371783745845017919518) (lf 2080497671) (lf 2080497671)) (node (lf 16711622809) (lf 122609505796156) (lf 16711622809) (lf 16711622809)) (node (lf 2056413) (lf 17181179964) (lf 2056413) (lf 2056413)) (lf 3440913)) (node (node (lf 10330428896601853558792) (lf 7822347331036307374138) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412634141899923931268) (lf 747672308961034248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 828753594928267302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)) (node (node (lf 1351717) (lf 954876378217087054) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 765688906493804556) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 8707746009480191049784) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (node (lf 16443138213) (lf 17181597856) (lf 16443138213) (lf 16443138213)) (node (lf 974871) (lf 8707610881700160389140) (lf 974871) (lf 974871)) (lf 17114816755)) (node (node (lf 1225023080049508360) (lf 139648580960286) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1564735) (lf 950373883738456132) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 140753058922600) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 1269907) (lf 9372062984415078187066) (lf 1269907) (lf 1269907)) (node (lf 57729259986953) (lf 936823494652952584) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1153049059096592422) (lf 16443613413) (lf 16443613413)) (lf 3473749)) (node (node (lf 15503646887) (lf 15033303136) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644900102929465358) (lf 1071933684510588940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 1098986069003108412) (lf 16040943823) (lf 16040943823)) (lf 819744752982736926))) (node (node (node (lf 1677795333) (lf 7600959361861928157208) (lf 1677795333) (lf 1677795333)) (node (lf 65425170178103) (lf 1062965521677123622) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510288981) (lf 855774099891798052) (lf 6510288981) (lf 6510288981)) (lf 141304358887615)) (node (node (lf 10182981044251920580612) (lf 7822320307239519846454) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819325087) (lf 140753864646772) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348696) (lf 828752495416639524) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162411)) (node (node (lf 990879889287708812) (lf 15033172032) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8560262142083443769540) (lf 1153035862943596552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 140748897353770) (lf 16577781927) (lf 16577781927)) (lf 3309923)) (node (node (lf 12550758539) (lf 116007604027400) (lf 12550758539) (lf 12550758539)) (node (lf 5436465229) (lf 1153052355886694412) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 140753863868476) (lf 16577896691) (lf 16577896691)) (lf 12214362166)))) (node (node (node (node (lf 1335429) (lf 1335360) (lf 1335429) (lf 1335429)) (node (lf 1958059) (lf 950373879980359692) (lf 1958059) (lf 1958059)) (node (lf 114912791199944) (lf 882783596854083598) (lf 114912791199944) (lf 114912791199944)) (node (lf 16712130803) (lf 1153051260133146692) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476885643) (lf 6863008537417445982238) (lf 11476885643) (lf 11476885643)) (node (lf 1405158271937331224) (lf 116010825252920) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761931) (lf 855781796473192498) (lf 761931) (lf 761931)) (lf 3285391)) (node (node (lf 10268893331) (lf 102262098100282) (lf 10268893331) (lf 10268893331)) (node (lf 42336097181701) (lf 882793497022201864) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990885) (lf 8707800041680603316260) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 10805829785) (lf 13422690376) (lf 10805829785) (lf 10805829785)) (node (lf 100344237589254090412032012) (lf 738667308729532428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 140749434224690) (lf 7315742763) (lf 7315742763)) (lf 3309941))) (node (node (node (lf 2483134469) (lf 1008922877850550356) (lf 2483134469) (lf 2483134469)) (node (lf 11289920813158002606098) (lf 950373880517230612) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 1153049057485979662) (lf 134704470204565) (lf 134704470204565)) (lf 13872496542763149099064)) (node (node (lf 113810124955787) (lf 10603724830) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638710399019) (lf 129756532932668) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728715) (lf 1071961175657136190) (lf 1728715) (lf 1728715)) (lf 3358995)) (node (node (lf 10330573028832560971784) (lf 8265096210403906191418) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 5302198343) (lf 765686707470549000) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 936839987327369254) (lf 7047258181) (lf 7047258181)) (lf 3457353)) (node (node (lf 15369281669) (lf 123159127523406) (lf 15369281669) (lf 15369281669)) (node (lf 130305886822541) (lf 8707628891700623392780) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833233612) (lf 8781713129760258621496) (lf 130307833233612) (lf 130307833233612)) (lf 3506559))) (node (node (node (lf 2617319431) (lf 9371657641756916432920) (lf 2617319431) (lf 2617319431)) (node (lf 16443187349) (lf 116009483075620) (lf 16443187349) (lf 16443187349)) (node (lf 1777863) (lf 936830091722719252) (lf 1777863) (lf 1777863)) (lf 16846250171)) (node (node (lf 1204243) (lf 7822257256844736544822) (lf 1204243) (lf 1204243)) (node (lf 35738356211743) (lf 1044951125986181200) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810637) (lf 7674593222366639472676) (lf 1810637) (lf 1810637)) (lf 3522847)) (node (node (lf 10671579275) (lf 1144024264971190336) (lf 10671579275) (lf 10671579275)) (node (lf 48933166948361) (lf 1098953083654209544) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 8707664936990316838954) (lf 16443547813) (lf 16443547813)) (lf 3424599)) (node (node (lf 1908903) (lf 139653010145376) (lf 1908903) (lf 1908903)) (node (lf 131405666967755) (lf 1153025967607234572) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712696983758) (lf 1071971067906097212) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1008913529518686238))) (node (node (node (lf 10268778631) (lf 109961363914776) (lf 10268778631) (lf 10268778631)) (node (lf 93696104730989123407855638) (lf 950360687853895722) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 765703206855852070) (lf 6510288969) (lf 6510288969)) (lf 9445881521099733975230)) (node (node (lf 1220755) (lf 112162400469046) (lf 1220755) (lf 1220755)) (node (lf 17114325175) (lf 7010393326728413020168) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474209) (lf 855774093315112996) (lf 141302345474209) (lf 141302345474209)) (lf 3391789)) (node (node (lf 120957017686156) (lf 139646433361984) (lf 120957017686156) (lf 120957017686156)) (node (lf 8560262142083443769480) (lf 1153051256106614792) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129454227529) (lf 7674728333653995716650) (lf 62129454227529) (lf 62129454227529)) (lf 3309929)) (node (node (lf 2885984269) (lf 950373879711924232) (lf 2885984269) (lf 2885984269)) (node (lf 62128917192783) (lf 1044923084010487822) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 1153029269497610302) (lf 16846315699) (lf 16846315699)) (lf 900827140340645946)))) (node (node (node (node (lf 1597575) (lf 1008916274136809507) (lf 1597575) (lf 1597575)) (node (lf 1564815) (lf 140751649472524) (lf 1564815) (lf 1564815)) (node (lf 696403) (lf 1071934784022216718) (lf 696403) (lf 696403)) (node (lf 17114783987) (lf 1153051260938453072) (lf 17114783987) (lf 17114783987))) (node (node (lf 106507) (lf 100066161770526) (lf 106507) (lf 106507)) (node (lf 1515703) (lf 1044951124375568440) (lf 1515703) (lf 1515703)) (node (lf 1007699) (lf 1044936279357980728) (lf 1007699) (lf 1007699)) (lf 3449251)) (node (node (lf 10671546515) (lf 7600959380553625829434) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115943859833552900) (lf 140748226887688) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1153049058962374692) (lf 1990887) (lf 1990887)) (lf 3473729)) (node (node (lf 303139) (lf 927853680941187148) (lf 303139) (lf 303139)) (node (lf 130306155323595) (lf 8560027917512914272268) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 882806686598266936) (lf 16846266603) (lf 16846266603)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 136352529055856) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 116009886548010) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 1062937482922655764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445854497302812360920)) (node (node (lf 13892706439) (lf 109961766567966) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 134154579509308) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 1062957274937262148) (lf 1663131) (lf 1663131)) (lf 3293461)) (node (node (lf 7969714099905612644488) (lf 1008908578629353530) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13490512007) (lf 8707628889501600137224) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1098969576328626214) (lf 7315693605) (lf 7315693605)) (lf 3490125)) (node (node (lf 1324114368157466630) (lf 9372062995410194464846) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707800064226900869260) (lf 828739301277106188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307833233612) (lf 1044939574134423612) (lf 130307833233612) (lf 130307833233612)) (lf 878304192119652376))) (node (node (node (lf 10134560903) (lf 7379535382582227583000) (lf 10134560903) (lf 10134560903)) (node (lf 134152768077972) (lf 1062965521542905892) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023635) (lf 140747420958740) (lf 2023635) (lf 2023635)) (lf 14093884496544902398014)) (node (node (lf 10134659219) (lf 9371783759039157452854) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 1062977069569114216) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 765702100633337892) (lf 778271) (lf 778271)) (lf 3309861)) (node (node (lf 10805797013) (lf 113257214492736) (lf 10805797013) (lf 10805797013)) (node (lf 99135164195684672269221896) (lf 8560145008904202862600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1153022671085568042) (lf 7449944167) (lf 7449944167)) (lf 3408225)) (node (node (lf 15637880997) (lf 139654620758136) (lf 15637880997) (lf 15637880997)) (node (lf 8191291231262545068174) (lf 8707800028486463782924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 1071984262045827132) (lf 62129722695761) (lf 62129722695761)) (lf 13087522846))) (node (node (node (lf 110511187370117) (lf 113259898847256) (lf 110511187370117) (lf 110511187370117)) (node (lf 135802102669491) (lf 950373881993625642) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973286937) (lf 140748629737510) (lf 5973286937) (lf 5973286937)) (lf 141304358969569)) (node (node (lf 10268876933) (lf 116560447045686) (lf 10268876933) (lf 10268876933)) (node (lf 35738356260921) (lf 1152998479547695112) (lf 35738356260921) (lf 35738356260921)) (node (lf 141302345375905) (lf 1062939679261163556) (lf 141302345375905) (lf 141302345375905)) (lf 3195187)) (node (node (lf 10551960965571011592206) (lf 7600977402648716738632) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7181279307) (lf 7010402336126691033100) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960349040712) (lf 8560226092389193351210) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342703)) (node (node (lf 7315218445) (lf 1062965519663857672) (lf 7315218445) (lf 7315218445)) (node (lf 5436448841) (lf 6272631653468280750094) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039932162148) (lf 1153035866567475262) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 107214866874426)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (node (lf 16040419495) (lf 116008006680590) (lf 16040419495) (lf 16040419495)) (node (lf 1990867) (lf 7674728318260832927758) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 1153055660595642472) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758472325) (lf 7822257243650597011486) (lf 13758472325) (lf 13758472325)) (node (lf 16711622839) (lf 140752455139384) (lf 16711622839) (lf 16711622839)) (node (lf 1007643) (lf 107762877497404) (lf 1007643) (lf 1007643)) (lf 3326217)) (node (node (lf 12282159239) (lf 109963645616186) (lf 12282159239) (lf 12282159239)) (node (lf 117111478853765) (lf 7674584199774221926408) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1153052357497307172) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 1351843) (lf 123158993305676) (lf 1351843) (lf 1351843)) (node (lf 130305886871693) (lf 747674507984289804) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1071957873766400056) (lf 16040943819) (lf 16040943819)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 139651063988336) (lf 10000375941) (lf 10000375941)) (node (lf 8929061901273685835922) (lf 122609506451536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 738671706776043540) (lf 729111) (lf 729111)) (lf 9445854497302006923448)) (node (node (lf 5435940877) (lf 1116979577060458526) (lf 5435940877) (lf 5435940877)) (node (lf 1126004372998013082) (lf 1044951124778221630) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321749) (lf 1071971071261786192) (lf 6510321749) (lf 6510321749)) (lf 3473689)) (node (node (lf 7969822190145161560200) (lf 1116994970223247418) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1646665) (lf 828737102253850632) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 8707745999584586399782) (lf 15906709733) (lf 15906709733)) (lf 3457359)) (node (node (lf 1368199) (lf 14227996756) (lf 1368199) (lf 1368199)) (node (lf 1695823) (lf 882782497342455820) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573222) (lf 936856480001851452) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 1116999920173121560))) (node (node (node (lf 13355835527) (lf 927825091357048856) (lf 13355835527) (lf 13355835527)) (node (lf 34638441930803) (lf 950360687585460262) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 1153051256911921172) (lf 2023623) (lf 2023623)) (lf 141304358985975)) (node (node (lf 7748434236364146507923) (lf 100063074844726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732696719620923932726) (lf 1099008065611399276) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1826975) (lf 8707628904894762926116) (lf 1826975) (lf 1826975)) (lf 3227943)) (node (node (lf 14832378005) (lf 116555749425216) (lf 14832378005) (lf 14832378005)) (node (lf 114912455614601) (lf 8560226073697495678984) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1044928579018129450) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 1908873) (lf 116009215262728) (lf 1908873) (lf 1908873)) (node (lf 1712209) (lf 8707908114877520871436) (lf 1712209) (lf 1712209)) (node (lf 1657386792527921232) (lf 1099008059235991612) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 107214598438966))) (node (node (node (lf 1138699) (lf 1008889886931681304) (lf 1138699) (lf 1138699)) (node (lf 9076626847213796245654) (lf 1071972721200316458) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 855777398426681386) (lf 16711885013) (lf 16711885013)) (lf 141304291852512)) (node (node (lf 14295408773) (lf 12214730806) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028280) (lf 7674485120582419595272) (lf 175926223028280) (lf 175926223028280)) (node (lf 9445746397716005126304) (lf 7674701308757696561188) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424567)) (node (node (lf 86441664369572064459407374) (lf 927851481917931592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15772278987) (lf 738678309214519308) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 1153049059365027882) (lf 15638257865) (lf 15638257865)) (lf 3457393)) (node (node (lf 7315365901) (lf 950350790235832332) (lf 7315365901) (lf 7315365901)) (node (lf 62128917192777) (lf 1153011674090078222) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114405) (lf 1153052359242137662) (lf 16712114405) (lf 16712114405)) (lf 1144021520219095098))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400999) (lf 950363984375562252) (lf 1400999) (lf 1400999)) (node (lf 123709085573325) (lf 8707628892800135020558) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 8707908145663846449220) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476770955) (lf 136349643374616) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023607) (lf 116010422599730) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885001) (lf 1098971778305130538) (lf 16711885001) (lf 16711885001)) (lf 3219847)) (node (node (lf 2080563219) (lf 927843783054721082) (lf 2080563219) (lf 2080563219)) (node (lf 1663171) (lf 828750301493657608) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 8707745998485074772004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244349)) (node (node (lf 8191210140627843104910) (lf 9150539933640156676168) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535388872717) (lf 140748226920460) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 882803388063383602) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195253))) (node (node (node (lf 2483101701) (lf 13826023502) (lf 2483101701) (lf 2483101701)) (node (lf 63225878437907) (lf 116008409333780) (lf 63225878437907) (lf 63225878437907)) (node (lf 102762089264516544363790356) (lf 1153035863346249742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13872496543863466164312)) (node (node (lf 5301854223) (lf 927828389891932190) (lf 5301854223) (lf 5301854223)) (node (lf 16711622809) (lf 127557509644348) (lf 16711622809) (lf 16711622809)) (node (lf 1810587) (lf 936853186835775550) (lf 1810587) (lf 1810587)) (lf 3457297)) (node (node (lf 10330573011789929414664) (lf 9150512904345811009594) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670170696942895236) (lf 7674593206973476683784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 8707691956389057855526) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 1315106069256880132) (lf 9150539936938691559502) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130306155323533) (lf 7010528436916257636364) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194667) (lf 8560226100085774745656) (lf 7584194667) (lf 7584194667)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 711652308303462424) (lf 13221798021) (lf 13221798021)) (node (lf 16443138197) (lf 17181696160) (lf 16443138197) (lf 16443138197)) (node (lf 103367511432038938879508502) (lf 765693304540315668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816747)) (node (node (lf 149538950201356) (lf 837769590544482358) (lf 149538950201356) (lf 149538950201356)) (node (lf 35738356244535) (lf 1004417079266902084) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843421) (lf 140753327358060) (lf 1843421) (lf 1843421)) (lf 3440927)) (node (node (lf 1269899) (lf 139650460008506) (lf 1269899) (lf 1269899)) (node (lf 57729796874309) (lf 1044909887320457224) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 8781713119864653971494) (lf 15906676933) (lf 15906676933)) (lf 3490133)) (node (node (lf 1368229) (lf 1144037459111051360) (lf 1368229) (lf 1368229)) (node (lf 100949364644900102929432590) (lf 140746884087820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 140750642249788) (lf 17114718439) (lf 17114718439)) (lf 878301993499017246))) (node (node (node (lf 4899020805) (lf 7822320290746845429784) (lf 4899020805) (lf 4899020805)) (node (lf 31339772698647) (lf 1062940778773078054) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 936838893184614436) (lf 5973385289) (lf 5973385289)) (lf 140204578889967)) (node (node (lf 1243039678253408260) (lf 8265042165009354391606) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 17114325179) (lf 140753864745076) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457348688) (lf 7674674287159932289060) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195179)) (node (node (lf 120957017735316) (lf 1144037459110920256) (lf 120957017735316) (lf 120957017735316)) (node (lf 7969930299079227113608) (lf 8707908112678497615880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 8560145027595900534826) (lf 15503777959) (lf 15503777959)) (lf 3342691)) (node (node (lf 15772115115) (lf 950363984107126792) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412361) (lf 738678309348737038) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 7674728344649111994430) (lf 16846332147) (lf 16846332147)) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 1597504) (lf 1597573) (lf 1597573)) (node (lf 1564839) (lf 1044951121422778380) (lf 1564839) (lf 1564839)) (node (lf 123159329751244) (lf 936826793187835918) (lf 123159329751244) (lf 123159329751244)) (node (lf 17114800375) (lf 8707908152260916215888) (lf 17114800375) (lf 17114800375))) (node (node (lf 13624500363) (lf 819741997895434270) (lf 13624500363) (lf 13624500363)) (node (lf 1405189058732695606) (lf 950363987328352312) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1007709) (lf 936846589766008882) (lf 1007709) (lf 1007709)) (lf 3293443)) (node (node (lf 10671562903) (lf 1116994970222854202) (lf 10671562903) (lf 10671562903)) (node (lf 46734412128261) (lf 936836692550746120) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 8781587017975575740452) (lf 1876163) (lf 1876163)) (lf 3375425)) (node (node (lf 15100813471) (lf 136352864600136) (lf 15100813471) (lf 15100813471)) (node (lf 100344827885064449117683724) (lf 7010501415318493364236) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 8707718984583891894322) (lf 7449960491) (lf 7449960491)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 14228676692) (lf 4630618117) (lf 4630618117)) (node (lf 11289920815357025861650) (lf 1044951121959649300) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406084) (lf 1153052356020912142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303956300021)) (node (node (lf 13892706443) (lf 1144001175226941470) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 129749620613180) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056403) (lf 140750240350270) (lf 2056403) (lf 2056403)) (lf 3178773)) (node (node (lf 88520954929289) (lf 9150539925943575281722) (lf 88520954929289) (lf 88520954929289)) (node (lf 98531217785703672605851654) (lf 7231889363602151653384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 1044926379994873894) (lf 7047258149) (lf 7047258149)) (lf 3375437)) (node (node (lf 1368103) (lf 1117005965339525198) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 8781415867995595816972) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906717924) (lf 1153051259327840312) (lf 15906717924) (lf 15906717924)) (lf 3539327))) (node (node (node (lf 4764803079) (lf 7379517368183718068248) (lf 4764803079) (lf 4764803079)) (node (lf 16443023509) (lf 90166329311268) (lf 16443023509) (lf 16443023509)) (node (lf 2023641) (lf 1044916484390223892) (lf 2023641) (lf 2023641)) (lf 1144052310303654074)) (node (node (lf 1543675923) (lf 8264979114614571089974) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956087) (lf 1062965524495695952) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 8707610890496253411364) (lf 794719) (lf 794719)) (lf 3178789)) (node (node (lf 12550660251) (lf 1008918473160097856) (lf 12550660251) (lf 12550660251)) (node (lf 57729259970569) (lf 140746615652360) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1153019372550635562) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 1515685) (lf 16643981424) (lf 1515685) (lf 1515685)) (node (lf 114912858300559) (lf 7674728317161321299980) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 1098992666072973372) (lf 62129856946281) (lf 62129856946281)) (lf 107212987826206))) (node (node (node (lf 110511187370119) (lf 112160387203096) (lf 110511187370119) (lf 110511187370119)) (node (lf 93696104703966975552176150) (lf 116009885728810) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120967257) (lf 91270203015206) (lf 8120967257) (lf 8120967257)) (lf 9445881521099197104318)) (node (node (lf 10268876933) (lf 113261912113206) (lf 10268876933) (lf 10268876933)) (node (lf 140200551833759) (lf 7231754255613330292744) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441489) (lf 882795691481989156) (lf 141302345441489) (lf 141302345441489)) (lf 3440941)) (node (node (lf 1302559) (lf 16643981376) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443753096) (lf 6051171644292049518604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 8560172049193664806954) (lf 66528037642313) (lf 66528037642313)) (lf 3342697)) (node (node (lf 7315218469) (lf 936823495659749384) (lf 7315218469) (lf 7315218469)) (node (lf 6510223439) (lf 1062937482520002574) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 8560226103384309628990) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954870335869190202)))) (node (node (node (node (lf 1204363) (lf 1008916274136809539) (lf 1204363) (lf 1204363)) (node (lf 1958079) (lf 116009215311886) (lf 1958079) (lf 1958079)) (node (lf 679955) (lf 140747018305550) (lf 679955) (lf 679955)) (node (lf 16577880247) (lf 1153052360450097232) (lf 16577880247) (lf 16577880247))) (node (node (lf 106501) (lf 9371765731446508404766) (lf 106501) (lf 106501)) (node (lf 12416639129) (lf 1062965522885083192) (lf 12416639129) (lf 12416639129)) (node (lf 679963) (lf 1062950677867495480) (lf 679963) (lf 679963)) (lf 3547567)) (node (node (lf 12282159251) (lf 7822320309438543102010) (lf 12282159251) (lf 12282159251)) (node (lf 117111747322053) (lf 6272631650169745866760) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 8781713118765142343716) (lf 1892547) (lf 1892547)) (lf 3506497)) (node (node (lf 319523) (lf 113263388508236) (lf 319523) (lf 319523)) (node (lf 114912724082829) (lf 8707601870102859120652) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 936849882932019256) (lf 15906726091) (lf 15906726091)) (lf 3473785))) (node (node (node (lf 9463472261) (lf 1335408) (lf 9463472261) (lf 9463472261)) (node (lf 12550824083) (lf 14161281084) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 140748226986004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445854497302812360888)) (node (node (lf 13892837519) (lf 112160789856286) (lf 13892837519) (lf 13892837519)) (node (lf 855786745484361882) (lf 17181597756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056347) (lf 140750643003460) (lf 2056347) (lf 2056347)) (lf 3375385)) (node (node (lf 7969822190145161576596) (lf 9150593969139103825978) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15503843527) (lf 1153014972222357512) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 140748628918310) (lf 7852564549) (lf 7852564549)) (lf 3539277)) (node (node (lf 10847144912192639614982) (lf 139651802185806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132620) (lf 7674674273965792755724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906668748) (lf 1062953972912341052) (lf 15906668748) (lf 15906668748)) (lf 107212584779800))) (node (node (node (lf 11208302727) (lf 8264979098121896673304) (lf 11208302727) (lf 11208302727)) (node (lf 134152365310100) (lf 140751649669156) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728663) (lf 8707745989688981749780) (lf 1728663) (lf 1728663)) (lf 14093884496544365527102)) (node (node (lf 12013707411) (lf 900819985864589366) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705567) (lf 140753059340392) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843423) (lf 7010528450110397169700) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 10805797005) (lf 1117005965339246656) (lf 10805797005) (lf 10805797005)) (node (lf 99135754527527676485877768) (lf 7674728314962298044424) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 855777391849996330) (lf 7047274567) (lf 7047274567)) (lf 3440993)) (node (node (lf 15637717129) (lf 950336496316022792) (lf 15637717129) (lf 15637717129)) (node (lf 8781650092566125297806) (lf 8781587004781436207116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510992464) (lf 1099005860212703292) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1144021518340046878))) (node (node (node (lf 13490004101) (lf 8265096191712208519192) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 1004417077522071594) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901657) (lf 801734202898137130) (lf 8120901657) (lf 8120901657)) (lf 17249059064)) (node (node (lf 117108257235077) (lf 9150593966940080570422) (lf 117108257235077) (lf 117108257235077)) (node (lf 1441187619047702584) (lf 6272532570977943535624) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9445746397716005191888) (lf 1071946878650122276) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227955)) (node (node (lf 10551960982613777399830) (lf 8265060189303468556360) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893214411) (lf 8707502790911056789516) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004680) (lf 8707800044979138199594) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375473)) (node (node (lf 4093943821) (lf 1071972718918615048) (lf 4093943821) (lf 4093943821)) (node (lf 62128917192781) (lf 738668408241160206) (lf 62128917192781) (lf 62128917192781)) (node (lf 1675405039932047444) (lf 1153049060707205182) (lf 1675405039932047444) (lf 1675405039932047444)) (lf 1116994973108994106)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144024269602144328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040419471) (lf 1062965520066510862) (lf 16040419471) (lf 16040419471)) (node (lf 1728659) (lf 8707745986390446866446) (lf 1728659) (lf 1728659)) (node (lf 9372063017957968363702) (lf 1153052362329145452) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 112159649513604) (lf 837756399626174494) (lf 112159649513604) (lf 112159649513604)) (node (lf 136901614297241) (lf 116011227922492) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608356753915930) (lf 114359947362364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293455)) (node (node (lf 6715326495144419672198) (lf 7600977394952135344186) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111747289221) (lf 8560027915313891016712) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 765703200144965670) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 1368227) (lf 13691125836) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 7674593209172499939340) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 140749836877880) (lf 16846250155) (lf 16846250155)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 16644595832) (lf 11074117765) (lf 11074117765)) (node (lf 12416606357) (lf 127557510103144) (lf 12416606357) (lf 12416606357)) (node (lf 680007) (lf 8707601874500905631764) (lf 680007) (lf 680007)) (lf 9445854496202495295672)) (node (node (lf 5435940873) (lf 10604118046) (lf 5435940873) (lf 5435940873)) (node (lf 1126002723126591642) (lf 1062965523287736382) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321741) (lf 1098992669026058320) (lf 6510321741) (lf 6510321741)) (lf 3490073)) (node (node (lf 1269787) (lf 12483166266) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 7674674271766769500168) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1153029267886997542) (lf 16443580645) (lf 16443580645)) (lf 3539279)) (node (node (lf 1892519) (lf 136353669906516) (lf 1892519) (lf 1892519)) (node (lf 61028331806735) (lf 936825693676208140) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503521126143666995278) (lf 1044942872669356092) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 1116976278525181976) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 116009617293350) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 765702107344224292) (lf 1630359) (lf 1630359)) (lf 141304358985967)) (node (node (lf 1220629) (lf 1116992771199598646) (lf 1220629) (lf 1220629)) (node (lf 12819325111) (lf 140753327775852) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 8781415881189735350308) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 14832377997) (lf 14227767360) (lf 14832377997) (lf 14832377997)) (node (lf 128107132035269) (lf 8707800026287440527368) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1062942977796046890) (lf 15638257863) (lf 15638257863)) (lf 3539297)) (node (node (lf 1044936279761125512) (lf 950350789967396872) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535523156041) (lf 1153049057351761932) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 140753326932028) (lf 1990771) (lf 1990771)) (lf 1116999922186387510))) (node (node (node (lf 2885787659) (lf 9150593950447406153752) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 1071979318270083114) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 882798996190953514) (lf 14564368537) (lf 14564368537)) (lf 17249009888)) (node (node (lf 1745045) (lf 136351656640566) (lf 1745045) (lf 1745045)) (node (lf 175926223011896) (lf 8707502788712033533960) (lf 175926223011896) (lf 175926223011896)) (node (lf 843877) (lf 8707718976887310499876) (lf 843877) (lf 843877)) (lf 3506487)) (node (node (lf 88521357582479) (lf 9150512912042392404040) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893197963) (lf 765699906978791436) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 8781713122063677227050) (lf 136904835899593) (lf 136904835899593)) (lf 3482023)) (node (node (lf 1351112876378849292) (lf 950352989259120652) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 6510223433) (lf 747675607495917582) (lf 6510223433) (lf 6510223433)) (node (lf 16712114389) (lf 8560226106682844512324) (lf 16712114389) (lf 16712114389)) (lf 109964249595968))))))
set_option maxRecDepth 524288 in
private def p28147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cec0028b1d032a156c593820704222cc457e82b10102078c374878f0dee08aa36cc005163a083436c4329865227b45af4ebb85562d124f6c00513da2c7236cc1ef1661069e0ca81a686530ca45ab8b5313d62cec0028b1d032a2d140f58b310416081c57e8b2700a209ac0dc86d90f3a1b3c0d34eb98372000c0f14b57968a08245ab8b309d6f021c0f44e9f84c2156c74f4eb5811a12e2759c70b0ee61baa758c5951d353abe23081388e03183c31d41b3832a1c04381879d0ee61b6436981b3036213fc00081a69d5b016c2314eab8c263aa624385850c753a7e0ca81b296af00140f58b1c93e314040dc49eb800a2c744f58b5f13db07e45a249eb93d627c40a489ec93e327ac0028b1d056a3a7a4f6c9ed13e22d5c74d8ea915e11c8e3a887229d53001458e81f716892d5e7518599000a2c740ca8207041a082c5938b6115fa156c02885b10a4e151c5ab8035034e06d4753c6890d9d3a8e0028b1d1d3f2cc40f58b449d370e741d784b89d2b0ccc1b64b03873612e24f7c5590aed27ae0d18005163a2d140fb81eb03f22bc45988b5f0057021c015463f866a007a194c545000a2c740108035006200b45ab8b0315e20c0c21683288c6f18dc227863e8f1b164c2d7415382a6054400f478b8b1e2d82340c681000d1e260a882ba8ecf065c12f822a8d0b1a1400347618a9216ba383c59f09711bce1818329875a0ca2373c3010a6e108c18a46c187520e6425c46b58f3a1bca34bc12b0d2b1a5c360469389660eda348c05d08c51a3618183288d131e7436c46878d121b72341c5070d261d9a332c5950b2e12e219fc11d04fd0b0e36d82698f3e1b9a002c1c7000908a638382c2800b00145a2401781a208a2002c26916a600145b1833f0556005a2f0c14905750cfe59381cf167e09a45a98261000a2d8c0cb8e951606074c1228b5d16761564068833e84d309a45a2433f84521bd434386db036509a61048b31000a2d8c1228b3b055e2c9c0cb81cf167e097c74a8b0301a208a437a86870db6074c5ae85590cc9005e1228b3a800b2c9c74f800503a62d72002c1cf167e1564312852b1d2a2c0c00b8577067a3a8c2fb87850d061b640e78b3f0c4a14ac74a8b030ab2005c2bb833d1d4617dc3c686910d6a1e2c34687210f121a24383857304d2099c1308e9b167617c4002834b067e2d5a1a5c303008e153c192433f9d2a2c0c19e8ea30a5627bc4f5830100660d2c19f8315088e1d3434a873b0f5217842d58b5e8bc31dc43b085590a56065c4f785490b6216242c985990a0e2d8459885e11d1619542e0837307851996745821515f9001674a8b03070600145ab830100660c52002c1cf167e09845a98e95160606744f68303008e153c19384c9086611f423c866516be0014752c5190b5d19962e78b6516c2199433e4ea38842108c5ab87058606011c2a78326802f073c59f86250a5609845a98e9b16763a54581819d0ed21dac34186870db21ac438287870bee17d421084230bbe2d5c18180470a9e0ca45a2800516be07cc1048b30800b2d1412d83ad15e2001416182a903e208f45988017005716640f4400580562cfc2ac8197050a038400281b49d3f2c9c0cb8e951606073c59f81d316ba14ac31285591d4610842118b570606011c2a78327067a15dc74f87689d472c9c0e98b5d0ab2073c59f8625032e3a7c29587850bed3a860cb81b29d3f1a0c36c81b28dcb1e743724e9d8b3216ba74dc1cf167e097c0cb85e31d2a2c0c068822d0dea1a1c36d81d316ba15640d94e95839e2cfc74a8b5f0a92071c0e98243049e2c9c5ae8b4516762d8c0cb855904be178c2d7859916620abc0d9822b1d331b6c74bc79f0de93a5674a8af102b62c3a74ac1fd16890eee228827e876b0eec25183b49d2739a40b54e9188f63a3e26584329d1b168404781e88b6f130c23c84f88b6716cc28585b69d17066402881b49d131a844d7c7a50d8525f62a08586917b22f405389ae92eb3a244ba897907ca25f24bac3fb07e225d2744c40107ea0fac4ca4e239c463872743c04d0ab206d2711ce210b9e388a742c1471d07023c25c4e818bd214fc3004e7f8c0e39f63158e7b85fa1e4c3ca87129cf31dfc3964e7789ae106423c84629ceb135c203837707a928260a18182940f281c50484629ce739b42e64e71857e3906326864b0a490dbe720818b029b053400f436986de11341b44e6f86060e842a780ff065139b62ce859b097139ae24481389cd305140a3801e9ccf122409d4e658eaa398e3d087429cc305340484e5f86fe0f6a72ec19d033e077a72dc4db08c6197425c4e59854203e409c4e5789b20cc41bb840507a9395626b84091ca70cc41ec4e518662135c20483d49c9f19243374e4d89ae102c26284f69c97136c30d86490ce6392610f82bc9c8f1b0c3d286b69c8b0a7c245813a857313540a0864302f204f632a86cb0eba1eb2099c13d08a204ca15bc2b9096e0ada721c5550b1e16fa720c1150296062a71fc53f0b0d38f60a781849c7711dc14486289c7306347164e37859a38aa71ac5d30ba2374a719c461089e01e40788e31854204e2717c4cf08ca12f42724e2d82860612715c10b02ed38a625f83f90719389e267840308e213a2270c4bf099e0fe423884e09723021404484b895df2e44016802715dd2e465c8802316353896299853b1a2d) (q (ReplayFast.packedGroup 6 0x135c27b4437883210da218c419086110d620c843487030c1c1c0432386060c8a192c30306490f5626c83d486770c1419d41e9834207a21ebc4d907ad0f4e26c83d287b313641ec43db89b20f6a339c4db0ce519ae26d866a8cdf136c337423d834608f2722c1131c89062626e81889c5b1374716418389ba060a0c2c4dd0309061e26e81868cdb136c336467189b619c27b4c4811ed13cf61708f3c9d9b1854766402b834200aa746c1a11d1939362408e4c9eef007c074810d02693dd60a18f7382360bac0c5c4dd031510ce23e84cb083203fc2194f7186160d527b7c17509360f0a219c5ff08651a5e23886971c5d3db61bb83b68d2f1a5c3af4f6b89b20cc42314f6989ae131420584f88e6b1d7439a4f03854a044c7814b5d89b619245ae472d8efe1104396835689cb133c2724f6782561afc3154f6586ee3d8e262840707613cd614b8f349ec3135408181768f171e2c17e46c3887a1b0a75cc70f05f51cae3ca872a8f47134c3218eb88f1f1e9426987a30ca91bde3c786f69ebf190c26982d50c16195276aced51ebb10f421d813c9eb7184c14f863c9eb30a9431b4f578c1218aa7aac4dd05e20612729c4dd016e394a213c415084d3cae26a8f2a8d87135417e870f0e261e943ca86c30f2605dc222862a9ea70c2c704477b8bba1e4c3ca877a9ea30674129455f8c7a157c2314f4f8c1e18e2347c0070ea21a3a37cc2e30df13aee26a8eba9e9b040c0944e2b89aa0b6471546d989b61b623a3ce790d791ce63ae87468e37032c355c71b0d5504b63d28738824b04b421e81249e971aec38946dd88321b727a4c75f0e320bfa3bec77f0ef93d1e22884610c711be611886f89e8b1c3c17e49ed89aa27b237cc2970df127ae164810305f227ac3a14f438b96395279bc6491e6d3d0616b813d89a604f279fc0fb003d3cf626e811b029e062a79dc45f08ba09ea79cc37709713cde0a48eda84f302740b5427784ee118413c413d827a05da79ac0f3022611fc09b4f33894a129c15d4f3186ee104a36cc2e30db13cbe2428f049e5b05240b34f0582260a5c7824eb98c0e0b2c75c4f2b82ee3ca64f582fc9e4f1e2c17d4f2584620a5c12a4f239cd20592748c4191d213c8620a830b08491bee3d286fa9d83132c7604f1f8b863c6a78ecec90f211d263d28749088d3c6e30a86190a493b3e76782fc9d1f10647474f19893a3afa78bc41901e611fc21947198e361c6278ac7ab0e7b1dfc39e4b0780d22c1a789c069025538f626e82e91c793c46239856f0c553c1e26b818f1e0d3af67208ebc964f0b7c5934f0f883a12e275ec2df05760af411d8ebc9e1b0ffc785c06903293c265c8801e9e0f046c1758e2c9e0b03c409b4ee580d2049a3adc70f0e2e1e943ae86c30eb63b940bb4ebb9d76040c3af81770d9b1c6c3664f038462184c16f827a8dfb1e5437e4f0182523bfe3ab86bb8f2a1aea306c6110c1a149277ec4c71de12d863d28b6093db27b40bb4efb8e1e1c5c3d2875d0d861d6c0bb849109c93ade1678eb71d891e2e3c587a29df3137477c4e3989ba043c1728e389df30b9471e46eb89ba0b943754ed79dae1b0a77bc6470c8a1492766c41d0c8a17ba365c6cb1d9a0bea77ac4db0c920ba43394ef3883213242194ef1883210ca777c53d0b5d10be20c842e9ddb1d743ad43298b260ca2775ce4702513ba608187429dcf16e42ed4ee5887a1392771c56b050618f2770c5c30b8e149276fc5f90bfa149276ec231056d3b6e11882ba9db3122c09b4ed589a63b5276bc7a50ea52d862698b609dab13943a987a516c31b0c3d18b609677122c59d4ed385be0aea768ce2f05f23b3e3ad8ecd8eba1c5a765c7531d931e943d14ec78c26046c118829904f53b16269860b059e1952761c0f102cd3b0607981669d7f134c30582d90ca93af60f385249d7711c42724eb98caa3ade3d187a50e1e0be2074c0ef01d2007a751c33106d91d0e26a82c9028205da394c3590e861e843944e65882a11942148b639cca38ba35cc7430f421ae25b0c177088a19525aec2e70cd92d5e08781369677044c09b4b27846209ea58ec0a7019127c63ae86ca93db0be44f5c6c30f171e9438746f98226186c13d46eb821e38f22dbc4d70b6d1ba623d84cb08611b7626483170861159e1458477025515962b3856508c51b66324861b0cd91afe3cc85058eba1afa194c53d0b6106e60d08eb6832b2d5c5a989eb16763aec4f58b3b06522d8c2f18005163a2d5c5a9819503722cc42828b2704221b7457e808103c61ba43c786f7045609740e48b3e8a0b06e459889eb16760ca45b185e3000a2c745ab8b53032a09ac11586f90ee61b7c375850515fa08645b0858f0ab63ae2282c08100a227c40f141b993d62cec1948b630bc6001458e8b5716a606541058207041a2bf45938b6104d601442ad822b1d3206e2194c005163a141419485270a6a2d7c74e8ea28a0b16242828b610db22d7c37ac5450b5d14164f58b3b16ae2d4c75d8005163a065436e8b270a0227ac59d8b5716a609ac2c78b3104162bf402881b90db61e7c37a850504551b7610382130f162cc2194cb5716a627ac59d83290dba09ac593821316c215540e68b5c8dbb2d5c5a989eb1676001458e819513da2d84106821304322cc45938afd0562014404081e30dd21e3c36e81b093db140c5ab8b5313d6) (ReplayFast.packedGroup 6 0x429623790a49fff01a47ff50a7891e1392852c46908ee21da851c4c1085126e643c8471137142862e483d6a13f1cc41c8509d8c16422e84584e2a137041409448bb91ea22ec16c89c0a13311dc3a686bb0c56111409450978922123c09e5095814e305a849c48109f5424620184e6a11f0b3408584cf05f11ba603c829b0226399a18ec14920c503f618e80fd0dd142368408364a1171e3c3a9408b8116007a844c5990ec1421e25184f6a10b38bc841cfc90ea5420601d868ca0ff0c1c25c507d84a2192c83dc54d0c0141e618483b2a0ef1d7c35580c8a0eb12f427150739dae38ba838c5810c6d41be31e866d0ce217f42aec55d1ded41b6230818aa0c301a42b786be8467095412c82330352418400f506b9c5e3c7616981410ea626bc7bd4e2b9c763c743c8849d135e38aa834c6ff0dfa27c4833c7a91e3141960a082d70c863b52005c00b20c1418e32482baa0c3133404d8e92a01f029c80783c4a0bf161431e505d89360e4282dc1e7057941660538174a0af133425c50038282400a758c379099a0ecc1d881571d61415639286d69f13042c7c45017a02e05d27a7c6751e9d414e1bd83b8a0a31b343cd504f854204ca826c0a717d5412e3248672a09311741b650478376077a822c33107a5410e0368111026939963a6872b1cc9410677684e6a07f01b4088901ca07b113c2308134a0770104191503988c204da81bc4b5076d40d62a58326a067029c0bc5031865a3962817c3270a8e0eda816c18b205702ac058801ea05313347348166a04f0b8c3395025837a0182811c60f0cd508ee11d85eea043113422f8138a03f16042924ee781423b9c1ed501d89160a9c09c501b8a9e1a32740c2511d02096280cc73d0eb1405e22183c2a01303c4804501585a605047bd4f7782223dda809c5bb20230f1c1e28443201f126c0ba500d8662103a805c5930b6140261528132a00f1da439385bca00b11741ed418585de0612394c30b09821ca4213500385ae3d82800c04106493ffe08180a7024e3ff635d873a9ff7020c04f4ff9898e05a27fbc4c7090213e27fac14302360bac0c24ff3865a029c39d872b06ad093612681669f7711d42f8843706120d647dd83549fe312cc1dc4fef8c2618f27f6c03b00f53fae050818a9f1305047c44fe980a601ea3b7c0a70edd3f9e1788fe58c9219b27f1c3c51fc31cf43644fdf854618f27eec3a7013d3f6e22286289fb3117431e4fd7852a0cfa7eac56b06d53f4e175833e9fa312643294fcf893a19527e6c1e505793f2e5c8809e9f9326bc7648f199e3238aa3b9c4790ee53f1e30386529f8b0ad425c4f1d9d7e3c7471d46bf9f5e1afc7ab4fc3829e062a7e0c037076538fe29f8e3f0a2a18027dfc3770b960f5a7c9c1171f253ef604d8fb08e771b1c39d876e9f4b0b647d28ebe9f77110c312812a9f7300dc04f801100f53ede2d285d89f6b190c7d9c6070ca93d5e1448f569f630dec1d94faf820a0a240954fad8ae61ab43b54fab80760c8a7d4c5450c753e9e1bc84b88ee304743b84fa58f5a27c40bd4fa39d9613927d0c4271cc61d542724f9f81fe1802791c4c71e453e7608a801e9f3711c42744f99890e16147cbc7a506d53e561858cb49f2708cc06e4f918a960c927c7c37707a53e362418f8b898e13e27c4c64305a604f27c3c49b07853e1621b8f83869609627c0c54106490cfe0dd827e8383070419f4e659f02189a316c74d1cca18b418485f1086d3dbe09586bb1edd3e0622083528c5b15bc3164f6f8eae13a277dc9af1cdf1d4c2744e658e561d342b78353088218aa72cc3730781392e11882768f4b117431d47a1858a1e7e0dd82768f3b0e5425c47958a820c823c9c1ab03521a323c3c6130c751dfe01c803b08611dd602c84628ee7130c27b4771822e007a3b7c4d11edd133e2678efa8eb7133c3ad436f89ba0dba3b2c4bd1cc91d8e01f8e6e8ebb0b7c72542b985ae0ae20cdc5950b5d005e0cd80168ea311fc72c417989aa05e20d8c197036113a626784e8845b066c116422b833608aa117c19b045d06d60cb81b483c706640f1431186020c42189c30106250c561808314878713441e14429882a10a2212c4150849139e26784e68cab134c32a417d89aa05f20bac4d502e905ee26a817a8caf134c32b465389a6194a32dc4d30cb50f2626883c8878f13441e343c189a20f021e2c4d107891aa63ae86a88d5b1e7c35646858f3e1a123a7c79f0f0d1c7e3cf871e8d631e7c35846d18f3e1b42399c77f0e651a9e3bf86a6888f1e54223474d8f2a1e4a24fc7a1093d1cc63d087308ddb1e8437640d38f4a034a386c70d0ee91d2e386876e8e4b1c34392432f8ea20cba34fc7510d3d1a6e3a8869a8e171dcc38547038ee61c0a359c7730d651a063ce86808e4f1e743b845078eca141a356c7630a0d127e3a7849e888f1d34223468b8e96111a197c727065d034e35680d2800f1a2c0034f7f8c0e3d0632181411e813df62ac81b7832e06da7bdc10b02ef13540bb44e3899e138a7bcc143031a043c0c2465989a6196271dc6091c7538de26a8e369eb7122c7ad4f2f83223cba59dc29f16751ba620c86e88dcf00cc3734eab853a3aaa504c4dd1411393e26d8e4e9cbf136472f432186060c82193c303064d17be20e85ee81bb107c06e44fd89ae13f227dc4d709f513e626b84f889ef))) (q (q (ReplayFast.packedGroup 6 0xa6c19f518784b209442f4823ca30b02bc72f47c58f8a1f1c00f51838fa61f5400f518182923b0a8bfc079209d3a3e0798e8ea2fb03c41508136a2f70b9485b5179899605246f6c0ff02cd1e563ca8deca2ef3cdc4295175898e11e407f8ef085ef0b0417b51238232035400f4897858e0b2c44b46bf88ee1afa7d2c10b1f491ca623387289f5f0b3c89149b9a14a26e27abc4771ead105e23b8fae81a7105c069516789b6459a216c54b0859438626290e0a1f30dfc87c4fbd899a3ef279bc2e31e6d3d3e2418f4e830b046c0c24aa588f22a9253fc19114fd45ce32182cb1f653b3611c8ecca18b16ec8628656a2e31b2c0bc46dd87b20f5c19c86dca2df050c0c6816696af06345ab516d84b209442f48600a1930fe41c990c920e945ae18184cb22d303fc218516788360c14245860f08c545960f88c88905b11c4235882ca1e3208c2d588389ec7132c87844c386060c1c7b1442f88f2130c2175163898a13ea8b0c30321e1457e32784b8a2b703c40b1514d8c0e42e28a5c4b702cd30ae2dd80a718551ef63de856f0f7143ae181830509120daa874d0eb21d1452616b8655226b11140bb5133834a2eb40fc8b96a257136c20d830515cf186c573503385ae40ca88ec48d078943c623f90f0a19b12fc1f08373219a41d2864c7330eb141be23e901f899610c275dc48b08360c143098ae78226118a571c28b21912b6680585ad0b2a19aa561c245056d2a962618430885b10b41934a9d8af6407a542c4830cea183c8378f4e94ff131c8804a77891e127475d4a218012286e008809e8de701042a386f292d329dc0f58aa49133286c10488992299237654281eb1571226689a8a1b042e136c26b81d314fe19f457184d709b644d40e98a7f0cfa288450d820911ba226489484d9095612a44b48ad90c4a2b9c12282bf223929fe22c844b222e18f2510d135222e2a7250dc899222e2b0a4b4c9690b76255a46ed12909b625ca44cd12909b625cc8a582c5225212ac25488dd0426084410382bd143629fc8ad889891bb237426e912911592376162912908b2116c46e9133229209fa46ec2d9058a12ac254912b057a083410588dd05b2136446c85bb014e28828a5c2c5095612a40f082bd2295457603180caa2b7136426e82d7114e16ec454489989b2137444c80a7120d452e162845908b6452a8acc243057545461038568a25344a48a851398346068415f5129a26a445c89c8209225144d615082a309b6135c26e819322693a1e0cb8e86a2af3a9c0d35155a27a0aea8a9c4cf05f9454688b8a46a253135c22d84dd089644a40c9813903a2453688b914ca29f12fc832514d95722a140f58a5895c32ae454281f315c1452e895833f22930a54895513ba276069a8a3cedf0c75447688e8ac2a28b178c11751438542064a8a0c1d7027144fe0a08f60a27b082415f511d88b2136c22d84dd223944e689c8ac2a2771a6c36a5139953a0bd455c512b89b6137489591392246447e88f88aea27344ac26d84dd111e238c89bc2d7118d44d633c8a469ecf040c7b34e43877e390a899c4ab09523b6a7c4c60b1f1144c63188600a25f3a9c88945f58bc617d2895c4dd225644b616882cf05962232895c4db09ba44ac46a82c9112d44ae26d84dd058e0b34452512989ae1374893c0f10325449625e9064a2470b6416a8898a2430134887511f85a6244a88ec2f3041e09f288dc5e30455446602681b6a22f136c26b867aa22b15542ba511380a2443a888c0510361443e2ad81b4a21b0144885c559036941d62329074a2133b5c0bd5107836a44162ba91038e961b8a880c48509f543fe245863ca1fb094c2168250a1f702dc79e50f9815a39821b1c3630a8200ec1934f97890e3e5a31ac53d0a8a18d287bc46d09d143d621c844309c63b5c0bb4e6588e615bc73250f38b0218ea3b3c5e30ecd43c60798430a19f11bc86784e8a1df1df43ac50cfa19e1d62876c33d0b0d437e86f8ce1176207dc6b250dfa1be07c40f58b9aa1bf437c67d50eba1d633c40f68bbea1d707c40f58b92a1d3356c5d481f719b1436e12c80d704792eb65d690db174a07bc5c650db83ea436a5d6cbc319ea07b46af4b97972e07c40fb8cdc972f2eb40f58b96a1cf07d46e550e5855e35aa6b3cd6705620aac6ae4d679b6a0abc6b350e38d561d7a870c40709ed437e5e381ed1ac943765bf81eb16f9436e0fd8cd4a1b301b400f50d7897e138a86ac4bf07ee138a059c0b3015a007a869c0a10202060a84bc10b0c1211bc16c90972107420c27250d1829205aa867c77d0bb1433684f875489271b2439e86c709aa124a3a3c4770ade01a4095874706b1124e053832d088e124c1e150cb8b96393a864c4770251431e0a48168a18b12641e050c38d121aba860c4a5094e0af278fc1bf0ad11c1e2088507081d1b761bf801e8a0f11ec36e4375807a0104218416d83d23a34383414da16606240c381190299058e0b184a702d90cbe77b866d1e3e19ba027c49306e60dd43a48507009e0cba85fc47109c942f60d385750e961b5a85dc143099a059a85cc643211542de0a78186a0e7114422f836a9ef741cc7bd50b5843e062a82ad055062142ce08a8e2ca163050c0b350af8d361db2856c373078942ae259866e9f3b04647ce47958f2a37da775c10b1dd63dea7ffc32d1ffd42a630486071205) (ReplayFast.packedGroup 6 0xe0c0a483751296040c3a3847720c2236a394c28911c1075e1c1873502920dd4263896b03ae037c7b38283051248a44a580690e51075e310867702920e0c0b5903b1ece0a0c144922912960a0c3108f5306163a0462c81d702462d6a7b3c1031ece1d1c4a55229a3aa236a901c29523a90dd607f83749ecf25247b3896086eb131c1ba4f678ade01a43038f6686eb05ac23c83752405489e04c8be2a44b0a2c081878ea15b16ec856873f0e7a1b343d58175093a3f1a846c409066212048468ea28e8f0fec3a3522389820dc23a3c30b0e8d1cd61c187350516368449f83fb243e234c73bc5ab1ced487e1458103243d48861858930a43f1824166921d845e3f3e38982fc9f03186c17686729cef0a542d991b48ef70a2c23b860705a23f3a39ac103122205043bd895f098225ac39a895906e6029c0ba86c51b031cc41c8c3fb013216ac1c847359222040c3bd814112be36044a5896b09820fec04c8735014205d474480c69b031304185896b0ade36023bdc1031efe25cc0a0880d101e11dc20c917522d211e407f85f106123e04470861b243a03f490c896b12b20fec1b980a70ef605d419584410d8a1b1c3648e770e621d3439e86a7023a189c1e2856b0b72173c1c780c905da024c03186711e4613d41b6521d8be20c244a5806907ea25ac73286a524370264065472d8142031a24fcf670e5a1af221fc4d506e6029c1f2877b02ea10fc24f86c4a433186c26384d71ed60cc4204811d0ee213dc734837f0972197c1e952098cbe12e2834c61b05da19c21c9c3931101001e00386b301c11bf630482870c5109c629e8586845f0a2c3a686bb0dfa3d5c71d8ae30ace09b413885e301a208ba75fc0990b560fec84f4da18516470a1c9c9650516040c6d0921911f2182490d82a907260b9c18e82251d334714136439391f21824145810308ee27341c991bd241241a475f87910d6e178c06882711eae159c117c22f1d323a1a90cc2cd11f136864b2828b0c42486490d8f3705be19e414a8da0a43725941459214a433259416482d112723cdc4e6520d894a483290bc2590a8a45b290ad1c31271484e05381751fc242b2908c67f0cd946f64d78ec92379483e0a384b89217483c48582d11275483e16482d712cd452e252914aa41b12dc0b5518d895a0f6a30fc5170a3e187c8d4515f8a3e146c183915e9dcf143c28b858688d312641c643718ade0c2c6c0417d86160fcc2b7846909aa05043218fb30f4e1ea43d587ad231a1cac3be89f106e20d4c19584431dce05f27a9c56f1ea5482e01e91e2a41341a416c826c9f9f18a43c889af1d923f3c7b050dba1b6094a903c50b0a1a193a902c04102d5480e23c8efd1f222a92900c3610efe0c92828c159097138ae2cc81e8872722044e68e2b11f10e3e1c7848d07253e0671d905120290d7e1af8f80a3ff0e0c2d951fd8292192415e51fb8e461b540d351f98bce193a64bc0a7078530d661a8c96a3ef142c28c8600986b30d40918b12a3eb3e4c30d8771003e070c13f51f3806e478a8f8c54b00821a328e3c10320b1092e265824b238d47be30d8670a3db112c25c51eb89b63a3404384b90c8e07a28f4c5450a8e10da8f3c46908e6260a8f2c33506d9478e043809ea3c3132c8e3ce91238d419e3639066a3bf0ce41ed51dd899612e28edcd5503e636ba8ecc0b5003d0eee22783ba9f2705147c951d7861623aa7dac2d71f69417682e8f609e6705241188f33056e09440b59123810e448a8eac1bb235d474e6e88d7903e63852891c03f013d1f760a18e2d030e020c89147db8fb61f7400f500d86d640341b451d181420f6a8e7c29b027147363af83f90e35472e2e58673096647261eb83db0662104a741c4db0c923a0c15e4fbb80d23eea7c2cef108f63e128e3c34b086d44b60ce82509d1f11fc74750bf8356096277fceff217d2c9e2278451164d362e0818f4091ab40ec6c58322914b0b3416488d4912f44b444b88a49d4712042048ea29cff0b443c7843d1cfd1b0e0a082c90d8647023bdc373014e05d47f083c28c571dec31551aba35632428dfc9af1d9246fa8e2c28b1dd71bec7a24ebf820a04a477586b7093a3b2475f51c3858227aa8e0c14105923caa8dad1b5192d46e68dc8ca28f1f181c16882fd1e561c3c24e878ea13f0bf479587110922126c84f51bf85a246f67d9849d1ec146ee165878b22e546e66ef84f51b9546de1648103227e391c2b351b59b5e13d46d451b3818e1a848d8c9af1d9205e424e8fb2a35f0b7c72551ad8b5624fa8b4c4c708f245a272ac477051618aa39ac5ab1ca239541b885b907221cd48d34f6788ee3d9a8d5cd9709ea367a8bfc141059245c616091709b030fec04c85ab0726177439ac7350f0134666c08ddd03d634626c7c0f122fd362e07d8162980f304c5fd81eb180d35366a68d691b1e0abc6db4d4d9b16357c1558d4c9b170ac41568d8aa3530c1420d8462a34f16ac2ec51a59ec611fc7c88e8e9eef11447bb51a38412081c13f51a1846e467e08680dca33b112422b8136a073113c81c519b822201828ccc3352049465e0d1819f04f9225e1648896a32b0db41b385410d19464e0788f63099611fc747854b064a0dd40b151918cfe2d728c7c145034608f428f8e68a31b1054260849e8e530fcc2b78728a31716ec32c8f1521594626176861b0226)) (q (ReplayFast.packedGroup 6 0xb3411740fd850e0a2c42940e388de0a1c847400782fa001c071819107061b0c8c9848501e606441c18f63098e13e477e854b240204d40888133060603f4126880d1cd1038e07186c302fa001c53f83830c420c3c33b80f11006201424284c7032213e453f84d7081a0a848be9043233a04cc22f810d00e6007c791837f1f96020c32f83da8d8705f40038485098e064427c838301e21b0c7b18efd232603f41b08133049a051c04f81628d8705f40038f2f01c61ca407186f9137a05f40038f2f01c61b0a394c28711e91be6003830f02f91b0e4c488f508e615bc3048e7c88d31774355878286e30b6489b40e3800e05f4260819101c625ac6c7837112950c3e0c88d8e81c705f400380e31e5e0a1c141819101e204cc210838311fa363c03985b3064623ac2d58f9481c7001c0be84c1090a0644071830f08d24704340c10122f911a6469893f059a042c17e8f2b1b021c42187c17d000e0ae626381912301038e0038f2f02f9001e4b28007050e1b0a003c00712ca1a042344007857225940be8007050e462c47c4007800e259418780e2861b0b9c186430f85ce0c3a071c0e311f10ae615c89650d86182414382cd0e66262a361c8f90d03001c8c4817c85730ae44b290ad23290ae68568965057211a647c810b238224e215cc17d0572001a187c2cd1dd60c36085860904da089418e42b985ce19240a48e33057a083482540e3800e1be40be40a59d0612e2003c9cd0e5246d44b2817d014a001c2f88e8f23ce038c1fa86c3050e189446788f106161e9a071c9191f12239a003c0a50c0e1ca448591b512ca05f40908383000e1b0c14182870e82233c0808f40800f479c0718f89000e0c3c47840e3a3ce2464187892c814b181c39491b512ca05f4090838304b6044c36182830e82479c23486250e8a0fd43d4892d105220ac15c8f410f4e03c405280a3020e14dc186868f0d0206ec36a86e10d5e069c0d880e31886074c61c47a98e8a0fd4361838302fa46d408982830e8211a431291e712ca1ca418589390f4f181c8b98f410f52110c62c4745a36a262a3a0c0f3213d11a64b28729121646d40be812123ce001c4dd830f87ea181c260830b084a1d043a28469135e3b248d88e79017619541aa849d088605da003d1e70c0e205448c8817130645cc15c8f4109821e9c05280a3020e398c21290a3061e001a361c729236a25948e789650d861ca48dd8934a39f46ec48c473388e639ea394c729139911a63a087451d921ccc23486548e53473c3948964a40b3d8c8d284cb01e648128e7d1cf050605f41c180f124330b7c79951cf82fa462c4b282d10c0e1e3c21e8e7aa36b259485689cd0e53465439488f8a32b0a1c47c518b8be23c960788f24a15b42b40be51779c664642856c0f10535427e265847f234a1dfe3bf813885c7186c171904aa0c3132c23f80f3234a1dfc1c9429b822601e414d8e6a9ea70bcc6574f4381e60e4e08991ce82fb05f41c94e7f89320e4273ec2cd1cf91ca6085878e8d8715bc73f435388e6130418584250c4a0d4a1bac7770bb905f60eb8729110a05f41ba887b09821b0c43a8373014e1cde1fd80990e6e0e42361c6c3050e214c911886d0812172c7c084b320891b0e1fd86c310b219242e58f8110a602642d58f528d871b0c84f856f01423d0c436437582fa1ca40eb837510ea029c830828722ee45fc42c506190ea029c20c84c709ae0e0c84f88590292192483084b8a13f05041648f2902f10dd623c841902fa075c44283fb0e521efc3e08375050e214c8bb917522d2216484f80fd2431427e16483090be222144368e650e263afe16082fa86eb11e420c817d0e52075c44287bf0f820dd407e921910a60b340858ebe9b03126c6c043758e52075c442838310da15bc361837510b105f639481d7110a0fec26383830c42222c33b860705a2462c43a90ad213e0a1c429817d0f2b120420484f682fb21ec303918b10ea0e0c436817d0ade0c2c42c82df0f29427e16891bb0f1e427c42c810b1bea0b7c42950ad8ee61024856518b87f6029c8c550ada2d20c248ba85f110da0dd473288590f5245ca84fc2d105fa39fc3c7870f0ade110c0968ec910da431420488749cf739ec314506185ce3a0e3248e831fb70af47b3c5a107013d4e166810b213d3a6605d835498b31cac1a947478e9a3f6a39ac0a7018d1ca60eb886086eb05241ba41d7898e1ca43a387350c92075c145814907063a641fd8c588e8f1ca40eb828b0e6a0524154810307060dd479b8e99243e23d43a388ea9d331cd43948f3703ae19240a482e71ea60c7433982250c0623f41458103059a3a627a9c649041a0af273bc4791df91ca639481d705161cd40818f530f1e131c24086210cee13dc154921f12060a2c1ee83831ced3d4e0eb828b02061e3c4e9463f860a18fa46dc3f501951ca60eb828b02061e3c4c883f500d2159c35e86a72435075e39a81d711b63cdc39484c712d605241fd86490706316617385b3063a0af42d591b503ce079411f8c5902ce13d41068e4e98b3135c56781d903b612e475183808e6f031c355873696b7309427a8bf086cf4654020836691b725ac0eb84810206131c310867709ee0f74204897312b2029c85648d78f2647c412c41d78e6a05241c1837503ae3cdc4b58b5b0512236c91188d696b725ac39a81d71e6e) (ReplayFast.packedGroup 6 0x26bc4a5875320652c0e266841916063d8a81ec0791cd540e6470895f20d62442819c3ff09d140c677684e89e7f079479f4f3989b23ce2809d1db1b3d3dbe1ff80691edd30e605390128c5b11bc2b788f107fa1d5c61c862c815f02bc8ec502f899a12d40ab83b8a04f11740304fcd899a037c0ad9079084d3c267848fcca02f15d4188900f8e3e1daa7e6c3ef201d3eee05390109f6f19bc2dc91a69f2b132c64c4f938ee209fa7c4c0ed1f253d4e1b984bf07213c3e1bb84051d060edc2dc8fb69e13110c1e34efd81fe3eea756c0ff086d3a0e1bb8405208938de80c83c49c6714947208f0e9b1f029c80b4c9981fe434264ac4b31f01322622b81111e11318619b846298870a5c0788132986f054c7e6801e960f052489c4a7783de31ea4f6c0270a6a069a4d2c06306ad2146143828b10a125ee30d9026885b011421648f187fa13a2452c70d0dc503ae2188f911de1038e07580e2820f11bc083487382160b340bd41078e1e1c5c7648eed020d218e36881a6902b068c0cf82808fcb0b4445247e1800e218a3d4c0a11cad1e3e0d181a1056d1d1e0f58c888e7f129433646e989be001a361c2e71c9d1a5e39f86cd02e91a06138853d061d155e2a385ae861f144c2d7430d861a0ff41f389a4861b26141f6897a821314742d740fd88a2219202ec05d1d59028e14a8864809f18840278651061a028c26f80fd054220541878287021103f607e855681470c3402782d10ca218840b78679195e0bcc1548209042e08541078c8919922fcc63a858f0146444c161c2c303c5155e3c7837f8206042c429430d861a3cbc02782d10c42194433c8caf037631d41048217042a32246648bf30102163c88986db04d2155c0f1430d86fe0a2c186804f05a2155e8b987af071b1c6475f437f852a013c3288621061f19dc64c4151923a488449141098d8623b2083d0a71f65038e0a891a0809f038c0278107090a0b0416482fb0e1e26bc3408742820f041c07182c901fa042209ad02f0765041e0278107051604d4797888a826b041c14180e30c360b240a082ed037609fc16081010d95041e071804f020e3cbc6d0888a820f038c164810681c7013c0718287026a03f453b88d2826b038c145813523120c36901885885ef0e8481d423f859a042c79540e3809e038c11f8903128e29dc90f888a847f08fc53b848509be234c263800709f2248c1ee840b080e24743a38928847f0bdc18682e7192623c411f831c861b137c16282cd10a623c4003847711fa037c476831d1e9a3da411f82430d7a23ac6488c6108021df42b781f90bb90bde469921f10b105f60ed8ca881c7013c0718135a406251a071cf2f01c5041e17682951925038e79b885903ae248c49f8f69123a15bc14a8c9503ba2c1a027c04f139a038c47c8287059a042c0838141058227b2083c93911f20b3414386c3133a39f444091c50619038e02789cd01c60a2c8c4888081c7013c4e6837f12720b2490a8881052e3a0a027c621020e013c33c890318860a1c1548c9901c638bc8bc89c081c71d5c09a82a11115013e027817d08de038c14182871b1e03c4475813300c60ffc27487530eae26bc395874308860d5c2b788fc81c70b04164814108de0be4187875b0be212f4071417d809e18840be8283050e234c0788e3282fb188402782f7071a4644173817c871b11bc469826d0dfa03c41a2c2250be20a8412a42f7858a0b34469919102fb03c48c08e7d207a058c8f990c0809f03f402782c9021304244d7870f05ed042616481411c6e44fc429404f809e188408482e70cfe32ba084c46f11a62164304810b045e1b1c3ab87a91ec1013e07e846f0c42135416282cd0fca1f8c3f087e710a6234c8c891790292040c324844f08ba180c47a82bd0d2e105425e8e2f03ce018c3a987550eae3c6c3a487310e9a1aec2938e550c523d342b58557068a17cc21180df11d63cb40b1836d099a024c1ee88ed009e0e32083c46f0c42096c4398f35052e462433c89c11c5e1d4c3ab89af0e561ba44c8817d0e86110c0838109037631d40d886db0d6204840788133186e018c07080330f430ffc1aa417d852e251c11887a102f93bae74480c890e71884775837f0cf2222c14588729dd73bac4458da1128d3bae7758efd0516216443d8141059212f4791c75b1d7d3bf63108efc9dd703fc7754efd852a19fc64c4eeb8c42132c0b384b71b013a0e1768c929cfb13348c04e33a07246426f6c3ff0195360630d82ed242131662658dec988705bc45286791ea504d608181348acf1adc2b34c3981be426253bc4c7230126ee0a09032925b029c8bf491985da47d2478c4c71e59239e5c8838090e70a5464c46cb8d9605da1efc3df206121a67708f8090cb06ec30d82ed04fd20ae770904a905311bc1688607020646fc53b87530f5204f240ac4c51029205e18b8f62902b19dc880480588a612e2401c2e706391e4620384f88dff0ffc87b426d8c12042c13640e381c60be447a84cf1d1e040c429426d84da1bfc77689f110050c3e17c8713061e133a37ec6fd0f221e644d78eed100738dc3d4c49109c91e9e33f86d88e8f029c2398609059a042c249817a8e8b0fc420088648e8321a41f5887287a30f4423147338b963e02394c2cd05ce32ba37cc10302e90dfe30d862123210c3e21e874682fb0b7c65741358c12)))) (q (q (q (ReplayFast.packedGroup 6 0x133426f867f0db2273c4b788ff08063c3c08582cd0ea626bc791817b136602842e5880481c7427c03784df0cf6038c23689730eb63c0c481475b908a210c0a484cd02160b3421989c108ca12f471784cf20621d4c17e89b7135e0a0c26c837702f60284078875b07b6201422e83370c9a3e92236c9d501c722ec4828f03086640f424584cd01c603c4152807521a2024c04d809d10563f2435087531c5e3c944de846d080626243d480c6905723f43f388f50806007c717811110561d7a81ec9a9210a23ba81cce2f1c6738cc40b895e9f4b122c07882a500ea3b7c31c4905939e100c78787531f92241447f4f0f9c5e43dc4df8817131d32667e48f0e91773264781903911761d4c40b8e3305a240c42478fa49c672a8c87b894a993325bc1f782d120623c8c7198753102e43dc4c74905920a32625b0c2d116c13c8e1f78498917705bc81c87531c5e23d445d8f22a0733f2447083ef05a21262819c6ff13013e9605383ef1f4a43dc475503187de139c24c87529f6f13340b583a108613ed6173904a8cb326bc76486570cb2127489a4f87853a18ea7b0c6110c793c8e05383ef1f4a12642478f0f8ea6139a780cf011c4d3bce183830307713b4e32c844121893a6672b82191d0539fe15e84b90416083422983da9cd70ddc8ef4e33897a26fa714c4911ec104f6305813c934b11f477948f1a0821eb240ac4df03251d6e26c85c90b8a38cc76f90be8dfb08e454e4499825a26bc053817b02f2110c7c34353820605ea1a2c3ef13650c7630d82ed102a21a214dc2a1207909b6164838c82ef1224839813882a326bc398905c80df01bc26f816f224d01be0b784df032601bc0a8829b02ee09b425f814105923c8a0bbc2c9028211bc313831d02ee12fc27290650eb61d543ab89d31cc61cac1fb90f505fa39ac19e835320c227020bbc46f134605dc4cf431d9e1e453c481426d84da4624476426d88de1bf41a2826c853711bc4788753135e405414d918911c10a6e23788f10ea63b247da897282a305bc26f819300de188433f89a502a20a6c8c4831d0c4e234a18ec46f097e13943ac877d0c920b9c337831d0b72089413688fd07f2469a14dc9231e6e189c476415188de38a425f84e50ea61d543ab8ec90e621cac73f8ed3128e181c16891b107f2195424e8499053643d483081509cff189c1fc90a908de12fc27287550e62240c47e82d11cfe422a714c9231da63c3a4d2c62109be19fc23788f112d61d643be89a512a22a8c488864905ce3eda4d2c9a51da62442136c46f050e0b34136415192460fe40a8891d1d3238a27d9c287059a0bf2787c8ed212e268a769c297243126964b9909711c123c627284bf12a11e861bd8090820f106c83f406f820e01bc0b784df2312064a1c6c38d0ebd05de7da840320621eb2037c7a1213e01bc08381771da61d7c38c8621193241e44a3417785a211bc3038f250ea626bc7648fb3093a05dc22186590b7246c405091730eae1cac31080f1052e32648198f0f11e224fc1bb83db07fa269481050339d9245cc787856f127d3c9671784e9080626f2787c2d11d9246c48b980a111e2395c48e4ed39c5e2702735c29b1321326614b80f119323c94118907c9ccb41ec1284c99829208c476948f1814e24a23d0c107213e01bc7b183091d1e17c440b80f308fe11bc3d08e6b193223c44e94c9988fe03cc40b8e8f0be23d8c18487a10eae274c1fe8e64920b0a5c7c48f63063e0c0c079847f099a3264118809b21fa06744824e6b88fe03cc40b8e8f0be23d8c18489910f4311bc3d084e916070ffc201898c8f4311bc30382d102261d4c3ab89af1d921d343958fb322e618a424e828302ee04e422180630f42480c48e4aa3880625aa4a6caa303d629d2482c905003d24661dc83b506ee1042482c06d072501be237806f2066041c84f87531d9224147da918912e5241684f80f1099a2c0c083909f052e026c04e8f89101e2034488801f1023070c8d74075834644b2037d09f01e201bc717894b0a0e257a037c107213e0a5c08987530ebe1d6476486ab0efa25ac4828fb500de03c4266894b080639ac7878063163a2562037c297022603c47c4809b013a01d430d919710221224735912b00dd20463ff891880eb20444a680751cd52416083909f01e213344828b03a1a22442482c297022603c47c4809b013a252c407880d120920464a6881110262416735806f80de007a20ac37707ad041e08384150c4f0a1c237810b059a454a20ac10708de427c4b5841509ab100c274441592d603c42379039029222642668627212e1824085862109be135420a894b22ee25ca20ac62109be19fc3a9846f12be10543a48973065a19244ac83772085189e078909708de141c31388f11295189e74785f101e2141c30484cd0ea61d5c4d7874d202a189c2b78905129a0524868864909b62c0a84fc4df02de064a847c10315c51c863598720884b12f4212480586ee20141ed410782de137c0c988e1020e23f4237840309d21d7c38c88d320f30b2475f50438972115433682170cd520ae355915d02711f8e89c882a820f03c407184cd21a2024c04d809d11c2041c481862109be19fc0a482e70c920af4106866e820f0b4408388fd0fce1f8c00f840323660bf4050828300da40840de919a8e6b0fbc39a503991c2244481c90150a0e) (ReplayFast.packedGroup 6 0x1e46262879087ef0fdc27347dd81f61f72830c29d10c9013e0c8804ea0bb183c33a8b5c9f4f3e9c2924415880e1052808c6432021410e263818f09f52d860818b60950b0bb45425041854e3aa273ec0e31cf93e2e2428f8aa07b043c07882a51db140e6037804e9f4711bc7d19172a0630b847bc4d8f85d6363a094c105051204a2808c2851d6d3f966ef8cfb1fc707bc6b24909921225fc3a94fe18236028a7ecd06d0ce538c622b84491c613f4610c818a9f9b17f429e86369f53183c3384ef1a3d210dc77883ad08f640027aec541064d3c561c2834906211d1e635874719493c4e63e8c9b05560ac463d4ed5994607ac6424ecb83ea31ea63ec2ab055e31f25d6d12f034d2e5e1ed840c97132eb45cb81fd03e62e222f5c5eb006200d462545eb987a00cc67745e58bca17ac12b4e6581a2039272dc5390062069a6f9c52f034d08b612f822c995b37cc65684f51bf93926142909a9c6f120427b4e3388ea3c4a0a5c14b0305363e08d80b7161b050c0c548d58706108418588d516192d860a086ca936f034407049b5969e0d3c6e349b38036003c04f400d8032003404f49a7890e120c2094971806a1c7c2d5831092c30df41ed495787f2026421c8955a1c6031a499c2e9029e3f947278461216908b634486b52232140c11647dd82b61f72495c5290ab20d442ea8574924f14b474389258622218e38f86da888714ec4314357887a110c1ab4915829e19247248ef49227167c0f4490789ba050c08348f590d23b2c8b9486988de13a240bc12d1d920f12314c477051618a23f2c4830f03131c27b46978b32165415e465b891618e2246c143030d11b609689af1b1d10e625f83f909cd0f063bb8781025a3bb427384e9091a10e41e043c5878e0f142208fd087931d4c76491730eae181c08282cf045d05ee1f789130ea611b434b417982f605e42218445093612741e48f150cb51cd6324866a8aff0d3c1884565890619d427d435d9cca09521a2c141059205e202fc05f2072427a02fc05f213e46243a989af0fca405447040b5816a39aa136c1130c260d1202fc7530fca25fc4b94057a13e015c1f7805f1c5e23d202fc05707de100c4aa826d01c6015c1f7892880af017c02b835d059213a421e8743135e1c3c75f435d80be09b402b4345853e465a02bc05712b10cfe77b886880bf038c494805780ae017c0bac2c92061017e818909f01c6017c83a86ff123a205c498405f868a0cfc1628057059a183c26d909f0916038c26687530ebe244c3d486ab0b7219cc25784b3096e234c3fd87f902260a7c13f8e5b0aca017c39a8ef70676024c2bf83191f520ee202bd031213e015c83a8e3280af0d1419f82c50fca0b4c0a080a70c1e427c24584cd0ea61d544d7812d12261ea473181750b72040421e84430ce6459c1e184af096612dc2468e5b0866257c02b833311c20a7c8cb827b0eb63bdc31d8319048e151409c835d0761015e16282d309be10447e688e10c1e136c245829f04fe04e402b856506751f9607189108eb715fc2bc8ef6867f427c071833f0eb61f9483a8907136e24260a086431eba13a2483c925102e1bfc48a47e581c60cfc3ad87530ebe1c643f28ebf12fe256a3f2c0e3067e24a23adc75b05ae0b244ad475b920e0b44495433f868a0cfc83a87e50eb60b5c164843312c11f9619f9075068a038c3ad843312660b44484433f814e427c1a28753135e126416287e5028240544dd82c902ea238c0808613053e0cfa3f2c0e3068a427c3a984990fca0a7c30982c502260cfa489c12d135e3eea3f2c7e506e2244a34bc4e709d2123434b47a9814e26bc0968499058a19c42dc9010868b01bc1a2806f136640c471b87a91fb201bc16482d32312237a3d4c0e300de249c3d483ef1fc11ea60378fd901c6249c4b8814112ae26d43218ed516c212f43a989a70dfe1ea27f0c06f12e23f847f14927928a243c49382d120670fbc818c4991fc71d4c3ad497185ae25c27f0c9af137612644b8c2c912e13f667ec806f110d3f66090909e9df73bec89f4fa580e24662792c149231d225e3f28896884b1194212423b8c2e08ea119c07504653c3e1f885da89270fac2494f098aae0eca71bc0e31be301bc4a14c97a00a19c22d1c3790b452a8e03189d58b0a0daa4e0c433131126a62268fd892ff050476489af0c8645224bdd1f90c9e24162f68254908737cc6f885cf1bdd04f6085813c8f53205c4bf475b814e0fbc81884e90922123421c81791fc2325a34bc43d0d2d11b624884e681c7427c23680e300de210a236d09f01c601bc23687a91e6e24142dc860f091613340a484db0c92041c4bd84030eb642442748e2f0922123421e88f50d2f029c34b83c48eb7100c2dc860f0ea61d7c3ac812d0e321df42ed856b0eb6209447782cd05fa171c2e18283228d1d6e053911d0eb525ee47e89b102160b3405383ef0eb605ec2468fe2920b183c7da48f5a066205c4d448bb886626f23d4d09f00de038c2368149099a22ec4ac85cb0c923ce420c895f097a183c4bd88e102161ea245dcaa30c1e192405388bb0b721d6c81c848d1c6d22ee307904b058a40e479187528f53192426d904b058a3ce422988051f1e02841ee87a8908711b4307882b8b963ed23d4d10909cd1d6e05383ef2062139c16287530ce626bc09685b91e1111b632484db0292)) (q (ReplayFast.packedGroup 6 0x1eb477684e70976241a273c82707de139a1f0c10f22cd0f0e3018d8a823f209c08f82a90a36147c53b8c1b0c860b2c3ea864f0286241c25d84c7099613344168831105e208c71783e106e61d4c84e908b025a1f9c22082eb0786046c7f54c1b823e211232bc6430b76195a53bc827023e211477486cd0f5e0b2432186570b7620e208fced10c1e136c090801d002a306c08f8a77203611f43f382c70faa20c44178ffd82823dea60dced1104e006c00a87d502060b243a189af0ea610cc4178e2f106219d405c80a705da306a768c60f0242209c0078015218a3b4441887e71ffa121c03d881d07de01a42088194a1030c0c18384cd07613b461638285218a420441882c11da14316241867520854206417847d22d5041e26b84c70292041a82cc613235131fe14c8c7e886b17fc23f8434a037135c24191a89dab3b548ce50018c263ff626e811b23513fce25784a908c5138e4aa84e29fa7131427b4c33820630ca759c2dd1d66078a7e7c6651ddd17062c785c09f2313340b44683832e156c3414f45820a3c42117c22f0e253c460348475050a3f3c0954e79859e39947a247998512041430482cf237648723cbc1031f920a147c8450586da0da418d863e86af01a42b784011e221e5c3cc8e790a0a0d5a61bcb07186d3f0e25c83971f952d5e265824d81e63a3c23f818d028609345ab443581f210d27c8c6b71c653c5e48a8fc29dcb03e48974ed3859e3f241428f449d7325fc75c417987e205e2732cec9025a16ec1f88ed282f30b440bc43c5821e43120bcc5bb078a029c0bc4c91816e45ea246c219042e1232643c0a1058a1232641cea71d0d31fe08d86131fa5124e2498447092e416263cc4751dc931b617791ee98bf029c1f5832d02063ff47194c3388ea01a47f94c318a9642025bfc1d304a5157629f855c8aff00a42bf4a77802a007408f91a893df03c403a455d8c1e3ea42ae866c8ae314b41a385d30622403c2b845f78b261bd22a0c3a106bd14c62a09000810b29dc04285a5233902164f785f70a6207cc2d28b7f193a32440e881d3038e2c246508c6f0ab201340428c9f06a224ac3b4876d0d121a6c0db825f1916090c6198b05824600940354085807e0e8480d809f0ec6132c042816693df29dc2d281cf233926961918f911cee104a3c2c5550aea46443b4474f8ab215d48818e8a8bef14c40f98a770b4a46740e881d3038e2c246508c6f0beb15641a780290a66249c74385ab220914c653b8c5f0a62074458245318bee31e453b8c5f0bea0cf42988c87049e09146188c77004a048c06881c718da01343a745f794ee073c62f453194ee317c29881c718d914c62988a7718be17d419e804d0bee30c4012812300d61a743a581d3190618944f7422d81a208b22fbc53114ee317c2fa833d048631dc12f81d3190618942ac91931ef917d653b8c5f0b4a469458281d3038e073c6418c6d18f214a42ac85f518fe153c0238327084239946438625134a090c63b825f0bee44643448784934b011c2a78e65190e1894193834b09923c5c61889a5024621ac1a88c8107422dfa732c0470a9e0c9c210842d048a30c463b802502460344732822d0d5d17d653b8c5f03a6320c0e38c6d0ab24694582804d039e31e4014834f0bea321c1278245186231dc09180d10e9f01ac11686988beb0d3c294862520e615dc618876b04861d3c2fa8c76a34b29dc0e88c5e8e431b9c01984230e4146868ab81b4a20f15640289106a2bb0d848ae807aa183156402890c0a28b03448a24ecb8e4a1a740354b7f9d962e045bf81f31709467662f8c6903e6318a748c041064a3a443464ed59daa29de0fc8a768887110c3b551998ab243028cbc559223146568ca8c5f03ee31ea8cac1f103da318a857c577215e01aa8c9d1030aed46463448e86a31f073c31b518b81fe4782765cecb190a07c46514ecb83fa3b2a390c72101cd460619e807a893f040c23b828b0ade1004034849f1c6508be304822e86af0d5c7195177890219dc821465985a219628aed1a506453e2e0c88f8a878b1b343d786c90e7a029c2dd83c4a0bf121c309829d20bd453e21d812aa2930a2c8dd51478c86195a733c6ab0e320bf4064828300c6399a89cc18d021e02dc5045137859a0b4c48651358516367a7e2c2b31f8942ae3078fe6992f42ac64b512f8bfe269287ec58521f93cc679883daa25b01cc09c51278bfe3c5a88ec95509cd37b60348deca213043c86282151ef140f60c6903c8b3b03fc7db43818b3a0e027e7c6bb1f9d44062438f6a9eef3ddc09d50fd890e0db239fc60f0e7e159287ac1a3033e09da2bfc52d0afd438e0a7864905d20af2862c18d141143060da91030ae52bf66108afd069e3072598cd6d069e2cc2577c02915dd42fe0378006900b13642668804a16b0bc405b8673096612dc1ed845f03153ad674685991d6a07a2856c0f11e5e06442639181090a45f482782a1021a07448c350a9859a0b244684cad9956173c65650a39bba37842e78dd6830b050c0c2504f81e2413a84fc60104ad2b9e26d8ae6a13704443ba430f8a120c3a83fd1f70de941f61d385b299130434644507b88ea3922763c2e11d8d38d683d8e351b92173c6e5507b9b9a37542ea8ddaa0f337943128dd8a0e70094295834f08460c4c8078576a0db41b468685331a0541b629d85351c01) (ReplayFast.packedGroup 6 0x1aa39ec4cd09961a32375c485091619fa329c40d22c61042316c4570971187e29a8bac886f06cc14643e7999233042e88cc6857338f42308ef482fb172c85a417585e2172c05b8c97216a19747ec410f9c2238542e78e16820f0fac7ff404f901e0ae4418810f02fa013c0ba81070c92043c0be8845244a1f0215cc80f021e40e40be410f821e0ae43fd43c98836457a15cc2b910621f540be86210792114482181070c9219da1e4c7d5031e3be43ea43c18486091421b42b9821e1f543fd880f07820ae40be88270996241c32088450c0e0c0c7b1846f07de13a43a987571d921d3476283c924061eca1e4c4cb060618a42f88eac878305f41e4880f105e12f41728f7924060f021e4c2b910890b861708eda878311bc27287e707921f0215cc11f02fa188426f82b908c219fc7f342b985d2208c0a7818b0142255a0bec2b902fa1f5215cc2b90c3e0f041f388128783194415c83c102fa209c28d801b0a2e0054316880b0b9a16ec05c80a707e22d6a316c2b902fa209c00d80150172029c32888270a36145c40585cd0b7630ba30fc2b9021e1faa15cc3c1107e043c41382b90c3e18b43fe87f50cea135c75d87b50c26029c1f887a90d420324034905f0fd918b630f83e71089187e41c8179104d0ae60878827001e007400d801505721f643ed83e702f21fa21f3c3c120ba20fa15cc10f0ff60f0441f905d104e21141f382b907810f9e3e083df107105f60be83e71061176e04c8bd487cf063c407883f07ce211433a82f10e7d0f9e48484832002209c37588390fce1f041efc2851cf10f06418817d82fa0f041ef43e18ebe1aac06243df89be103c00a801b0172209c1f3850f0a3616b41f790f118450f0641f817d0782209c1f784df108a19ec6468838878305d441383ef09be0c0c182860f07c23bd4207883910461f042dc847107be0f042ed881d0ad6121c1b243c7890e0daa0bec83f02ea05f41e380e30c3d0f1e1e3882707ce005400d83c70172209c1f78beb09be29dc208461f8faa0f1e71c817482fb1f0441f83c702ea3b1c1e3817508e2209c1f784cd023e241c32084e90ea63b240be88fd107a3b14405417d8fce05f442243c7802a006c05c882707de137c1e38815082241343ea43c7878e017c28d8175099a052400a801b0172209c181850f0faa029c2d78bef02ce2fa40fc8be7049e09240e88f98878f05d424384cd0292005400d847109be209c007801d0326059c7c880df01260f1c30f8e49024e040408187c52252416230fc3ef0d7a1a9c06283e7814e20b21e3c48706060c14551417d8b76182c3294175821e1fea08fc64909b60c1c20d814920ad043e1f383c7101e209c08f810f014e0d1436687af22e6368439e410f823e043c7fa87d4821f043c0c787d4821f043c418411f901e209c49687e71072047c40783c707ce043c1638287104e0bf41f887130e9a1aec0ba8831050e12040c790431ed245dc2638907031e146c287865f0cc216b46498cad02f905d618183050f9a120485687b11eae1eac20b410f87ce0f1c407811f104e003c00e801b002a11bc0ba83ef0c5a122408784e90ea61d7c38c87ad0c3e1f1414382fc8f5b0b24791462d87de11bc274875f0e321f0414587ad0fcd187e007801d0036005416282c71ef21f120bac3e7078e203c413861f091244ac23783ef09d223d43af862d02ea1f5a30fc7c107ce203c145883907ce11bc407882707da13a43af871905820bfa087c4dd021e3de4178861e8f730a1c3d6c2c705f91eae0318fd48e7b106c18288450f821224573465785963afa316c143021e3de40c68183058a028473343e9858e3ff21f3c11f107d0f7e86a901907bd0f1e08f883f078e20c428f850f078e209c08f880f0cfe0f9c41c86011dce0c0c1f6881d105e15bc83a8e091c3a1d5c2118c5b01e21f04145909887cf20e408f883f09960fa408f8ee7104e45843dd87b90f7a0f9c2088e1087d3132c14588310c5a20721e3c4d70552106c26387df078e050c8af43c78fbe203c08f8827078e1f3c41a883d22e61eb44f889ba878f1f7c407811f104e1f0c40c88410fa20cb41f486570b761eac39e80a7078d1f0e3ef880f104e1f0c3e487d722e616ec3d5877d13a91f0e407851b0a2e1f7c2e6811f1dce209c40f8feb0ade209c00d801501722c2c61587c2961715bc0c880a717d9207e40f91730f561eb439e89f120061ee47c583dd18711f7e40e880f215a047c773800f002a01ec80d818f1fea0bc43e0806916222c2c16388fd0ade1f7a80dd0ad104e1f043ea8feb9dd21b2435383eb00d22c72787c11b161910be552824f085d3b4623c916a93ab15bc78747ff80d2275424387fe823f047c40749d586060c14031806913aa1ffa02fc05f0fa93236413851b0a2e16ec2e6840f1c2d31f664d8c7d1919306e0a091c6971344cc5c448f191e23d7a53bc0790b0a43aa416c00f003a006c00a918289cf085c336443f820610fa08fc11f105a05041648827014e45c208fc4e7023e0aa481e87bb1213120c26e841b098e050c821867522bd20b627387cd023e42b43d844e789ce20b43ea46578596195a416c82d121221148b381010e8626bc3a98e2f06063d8c41749098592209c48483ed107120b608f87c089cf047c27383e10f81139e26e811f0552146c28f88450f82193c75d87e71ebe))) (q (q (ReplayFast.packedGroup 6 0xa1416687aa9c3b18c472e4d67859a240a6aacecd192f196c7da478b859e1e2a649c4011e1532367208fa69917184c7c34c8587aa013a641c6650b5d224e16782d1112531f61688eb898ef0b3c16588ce98db07ec5c04a358962062a4f0c3f10b76399451a4189880e3e3a07ac0f513c105f626284071ed90536178817d2166013c0a6417d85e205f405b84610311316e1cb83a5097115c62aa85708cb7172c0278ee08abb191c54e426d89b63d6c1368ebb05da157432d4c3985322a12617c2cf1e89254e1f58952985719fc6364be796ba113c7e94617a02a3b5c21c427b8c2e09ea09dc11102752b6630786358c6a2b625eed1c9081d2d7e25984b50575032620080c8950711bc541443d9e3a135221dc97f0ea6135421e843b1e81196e14f86130cb52d6e25284b307652c4601b807a8a87150c2a6863a96170f6c0274aef86ee172c8028fb4902f0fb440b4acf8c1e19ca551c0a114a924ce49990e295073b3c26a4a81898e063c27e4a2385be0a647c48a231e663cfc76e478b9d8a0a143c54a7d94fa2a0467981fd17292a060fc81fb178129f65ee8d1303ee374a53dcaa507421dca53ccb7b18a207d46234a7583ea3592539c44d089e15a2538c305060e0f4c0274789846e1e22233c4c108cd29be01a8a6d8a762eb20a6d02b02990e3e1f9830b071d29ae0428c8494b7171c30c8fb494ab100c83b8e2692ab100c4aa8e26949309448c3816700263c92056c0ad1cbd28d63bb85d8921331f47898909055a31da512c4c709f9288e11881c304ed17be11c85ee943313e427e84830ced09be8a28e8704dd27fe167909c87c30f8483a49f1a152224c16388a093c30a8489649df82360bac81647cf85d21f3a4eac533005e0c424ddc1d1073e1c140e9836c937307b40f88a4c92e311f419344c989923ce24abc47d08c524b61f68cc0865f013c19785cc924f26e4852846508d621fa48cc9751ba124565a08b2d05622ce2484cf131915241e6dd8d8d05623592463c46f08ca26fa2b1c5290b16401c2b9433b8ac60cea422cd671b11210616482cd11a51fb678485b2870f0e1c3f68ace907b0a8c8794835883a106430047fd883a1064898436186c23eaa3e2c7c515a91fae5188add08462b223e2cadd0c4a2a5a39fc1a1083a106c2cc85490a491bce14787030dbd0e1e1c387ea8d6b13d433c4699a01e15d229cc457089204e40ad813a8a571064229844906d60db41d08792800314e44f08001149214ac1278a25004a071c0e781d314b629b453c804d0ab21ad4539834f0e7e1a6434481b704be091453546b5809a0004524824f144a009420c8705067a091439f87fd14d514ae29c800114921064229844915021ad40e381cf03a6296c5368a790a56189437987930e0a0db41cf83a114de29ec0fe89fe8de729e42ac89e1009a00045248a73069e15dc3b48689036e097c1218a6a8d6b000452486b5039e29b235ac53913c2289401280011492106409181c703a6296c53c804d0ab214ac312907314e61c1419e90ae8a7300040e88a488a0714bc2ac857489ff1b5439186e68457085c0c540018456000453681db14f207640e489e1035e296a1b1c34f0f8906be6418df2826b12c4250816a800329bc0008a5b041e12c425782bd083a107c09a81bb047904d653882f50506115422b8a6b04f60aac12e88c68003000420c81350a7614d42978a7314f629e437983630a7227fa09ac001042a13fc09a8a73006a28645d68a7d042e000209ac1af13fe1ad436b874b0002106409a850313c20d8c1b08fab14f240d41cf8559150229ec31285730b9e085c53e45038a06000235ac001007614e64f085038176085450c4135835e27fc53a81350076140a09aca7513fe1b5c3a584ad0832128429c8a790ab21ad419e813506451ad62ba85770baa174c3128a7b14fa17dc540453988320d8c281c0c113c106be36b874b0daa1a6c20c80410a7229d42818a7906c63d744f0833d004e013439f81ae8a73010420c8541074229e48f883230ab22a0419e86250aed140e20c86f314f601042ac85d50aea15cc19e8625206a2a020d7c1af144913fe27f84190a05000620c80010a0714d429c852f14f62a0453c907f0c622a0a000c0010db61b4427fc1a7045700c40168a2513fe06be0ad8a34800329c41308419035e1ad436780011efa06dc53c84ff034e00d40138a7306c62782000c419000201340d38df313c214ec53c836314e506be5378a7104c211541418457035e09fc25884af083a107c15e823d14d63a8415585030455209e4138a5503e62922413c1f903d629ea40fca270246279240cc9df0246288a40ac44923d9204e2ad91130b7f22942df47fd845a1a623facb71017e2ea23f6c38b15891fae1c48ac88fd30ffc20189788fcf10648ee446788ce3c823f1c3fb080625da3efcc49166e048c6aa47db9232104a3ecc6db1d2e08aa3e8c4c721251f3e0a790628f9b0d3c5af4313869e0c4a3e4c2e912291f1601489268f8714ec4b847bd88ea3dba094c4770251041e23a81068f7714cc78a400b8036002a3dac5931ddd1ece0318aee811f023c7b344c38986013a3d8c6490fc508ce14a82328e8b12fc86447418e8a1d02005c01900151eb62388f4c86e30b441b8424b81fe092a3d5c23f05fa124438b8eed212107160e2827e8477192c11d473f8246) (ReplayFast.packedGroup 6 0x305a2b0cddf19f607bc1038d6484e72d3c6e389b50afe403c12540cf93aa1582011c5b3004502a60e88cfa80cb39e460b4023804601940e88cfb1bbe00dc8f18fe280fb033c0704065804601941398b4f09be377c37e833d03a63764294803f23c6027c6b28083182e012c0e38d370ab21d3c74585f50dc21b8c6e3869f0e9615dc03e85d51ba101f62a7803f0e7a027c0a3807d09be103c1de8763015201bc0b346fd807e027c0418c17082602fc6e842eb9f12007a139c02300ca377c67d81ef1aca2d3c26f827305d637448f180411b8e0cf41068de3081e0ef42c5820b040e305c69b881322260e263e186da85d707bc6b2820b017e305a139c4df04e6104c6e84273841a09cc6e382c38082478a139c2eb1bc6377c2e8838512f1092e2e791148047008c0e882c280470e246e386fd0f262f1c5a780232316071c0e780ff049634dc6cf824518aa1abc1168d8c8497108412580ff1b3e09cc62a4389858607441c442c3978e0b0c45443898b661bf45a78bc707120cf46ef8533106a1c8c3b681f51aca081c69b81d31bb2156405d8575182e173c10f8de28dfb2d3c5e38cfb03da3594365c20b0176305a2b0c211182d14c61a383108713019426f84131ba222a45e3806507121fa21bec0c11ba10bae1a883491bb214c46e342c383f633ea139c12301cd02966e38b4f1a6e17d46ec40659e2e019405285b31dc2377a052c27314fe131c15482c306fa22f4240920315722adc0a480a5117a36ec2d98ddf05d618842c28dd90d96378c73985611fbd1b2e2e7855511fa0b3c2b140a58c9202921bed203219636ec2d98ddf04e629fc26382eb0c42120c3f2837d0392076c0e781d91a6e376467d8b4f0a5201348cc85cf1bc60f3e1068fe286fb1e3c6dd85b31bbe43c40a48d9f06fa305c1e78211043239fc69b8de30c9619341308a9d11fa173c6ec437d8f1e05241be8e7f0c96193454e86370c7a184476f437d877a1e3c259837d079a2d7c15e8de3040e162c69b88130b9e1bf46ec42eb8b66377c1758d9f0392076c0e781d91a6e376467d8b4f1d0e0bee75389ec85d73bd4142828b11262402161c215042e083c1048c171bc634dc6b2858f22260204161422f8d962122032c065045e09ce0c78ca4845f0bec0328795045e258c49a89c7059636ec1758935138e190c4b188fd0eb63ada117c22f1ba209cc6c787a284e71f5413947a38f2a08bc6e887a90f4636ec10b8e528fab0fcc3f147a987f6253a117c795156e104c6c78965045e269c65287a31b7606047b589390c0627343218f270ca91e8e63b87d5127508be3ca8965016e0f146c787a9045e1e8a3eac2c711f51e8e49b88f72022272a117c7a910a21e8c11788ce8f471e8c4e647a990ae21fc44188510f451e560a181748eb70a1c14289c3207a21f217dc40f1ba20bec4cd83e513550bee2078dd107f60bea365c7e110d518d6122827c8abb050471e437f90b6001c42f42ff83da2f1a032c06514fe3c5a17dc40f13260fc46e84273882625dc2008dd080cb227c6528f130aba0bec45f8f13156e2ae445b8065058a228c42582c707f622546e8861b23de083427885b90b96241c45c837f11860a2c6cf82ff04e61c3c231812d065639621bfc7d30faa30e2032cf1310960dfc461828b1b3e07240ec81cf03b634dc5a78cfb1bb201940d7437f8fa61f546dd86351bbe0bb444a8217020a3c446f19023116a173c3ad8dd885f7131c48f800705f622144f5893e85f7247c17d82c5059221044a187f90ff6186c8f78a8507f6172c141892905fe1ea438742fb9b760dfc42c83fb02060bec387849912521e5448e82ed1e22234a1bfc1410d960bb41bf49eb93d60b241428dbb05da23f248fc91f10de2d84491491f858a0b2416688cb23de172c10c9095123d15764568f1312a2001c4b5855d058a25bc43089111f52040c1fd81410b72172c9098958917b25d42068dd08abb131c45e880d12de252c4308911101e183c3f28483020644fc20686c70d7638cc2e58283204618f4322855c8c6b183c2418634917b36ec3ca8959014e085460b489f9e2e329444f88a98b66377a44fc89f1e420b5c6dd82091aca3bd40fa81ef178e33ec0ad8fb9039e31545a781231b3d227e26387951e420b5c6dd82f3041208546b28c171dc23bd40f78cfb20be073c89a88bc85af227c16b89d2913f22a446082cb113d0b5e16882d712193c8677085ab1346248c63e88b69e3b0b5c16889109e2f16cc6ef8f15938a16ac4ce4f1383263292752c529233114362868ea49e17167c3274f09810a328a77ccbb519ca07b46a84c6d994631b463141c58c3a071277ac8850b5621ba770c96b0b56254276dccf7178a07b46b0413d85b204f2117c93b18ee08ba17cc45708aa3c5a117c105051608bc17c4ed78b1e0134452c55b036a22942de48178b76205a766c28715053b1e2d282029cf718241438e7a8d071a0c3714ebf8a76069a75cc105045d390e27a81948dbb29c436e483d8bfa20f2189c52d062527562e98e42906b0e2c4ea45ef8c9617ba3fec54510691eee29f87fc802300a43dd400b8022002a2a0c0410a8139fe26c8e7e91ab0cf446a44438062110a644c45b19113ab6297910698670fac6194e79877e204a733c2ed0f3d318626c861d18c13996443828511fd39761828307161538f616486ca8f57)) (q (ReplayFast.packedGroup 6 0x205c73740f788fe03da4bed19521ba25f23bfc20d0416397207bc0f70efd123e247813c9dd73bac1a94effa1ea070c7c94e479c8e31e2772c57b1ec1394e03891e4827701b409d46b98d7231e26c8c64902a60af2444c4bf097a2662426d0e51b211eb61998337081910d64268888885311ac214429b9dfe1eb207cc0f90bfe10d414d8461208117362c985cc8ea33fcc33943cf8a1e0f3a07ac47f0ea203d486c4df58bfa096221ac0f9054a17fc21a8ee51f05367e6fa82ad1af113260d18f5085f31064264427b85d20be211ac23504f5355e1fc8e528def41e46cf426f8dee1a1c13743e3896e3f4215cc2b91aae438a1b9c3e306e512661f284989dc700ec8ae45638aaa158a125c529049529267968a488ac7173c2b1455f8c22157a4ddc9bb0f253ade2f78ea7953a18ea744c0b7009e40aa73fc64d20b539ae7468f0b0971251681c894482cb03ec26681649aab0a8c2fe9070871b0b1c1c68e26992f183c64b85f91aa9059604e81649cb30bbc7bc4e53897e0264271473785de3c3a236c085198d0dce04c80a706e6031c39b86a1092211b271ec5cb20d1317e0ec863c8927252c249886098670b9c8654065804a019224cc0a709321a8404c80c691b701a446d489788ea01a41fa8f708e77410c0c7814308a23d52268cc5f1dc630ca1b8c89706e1124e4b78959115a0cb619683eb09a211dc08180a718be30cc39d862309253636034840116c935867f68fc080b3016473a4c1b98363a2458e4cad8b923c7a64ad055034d2c761f88b1c911f172c64a83d290e3029c447484d909a001c4384c778ad631da654ccad19510dc61b8911f11c5321664289729ab722b416c88e0990b3c74456437186e232126abc21f216d322e0508aee990b3ebc4474c778be2322a61cc085186930161f8849898070b3c1688894977731fc4754b619e0e23f22edc3fb0b56176a55cc2cb15712c2e081855c95733c9c8b94ab59e0e234a1bfc37f108d1b2e29486ca8feb1fd405d80c1180927ae2f18fac915322a44f54a858a12144c2da4a75980607b45fb49d593aa2baa189c0290625289e03a8ede93d737245a2834f1b79275659681ed163127365ce8bc115d60d8c5de414b9aba07b46794115822a052a182c305060e32124e5c0831fb9271e22b8138937300044dc8a04938733cc5e081ed1ab926de6768d5703da2eea4bed195170125e604d80e9205124de49b8b0892ef162c452496388c2409a4abc31712f9253e6ad90e7177d24ee19e8412926f2e0405d8be88eeb01543ba493596122e040608c9e925711f424387048d27129434944e78c1e139c8114925894a3fc248fc4a7206d24062088e6b082523ee127863691ef2cb45a481f515d5239e2668f38903f207c54643cf8a3e0c1c32d83ce919f35446cd81ef19c922f667b81ef1ac122e605e8aea915322a46df8351168522a61a38349168d218e4318dd2913f2c645a481ef165921464288dca9127355c67681ef1b6d220e0ad8f0890ff304c5b981fb17ed21f60fd8bba90832104698486399e607bc6ae485f97ee07bc601485b8832255a42bcdcb19e207ec5df48519ab607bc6784841999620d60f78d1e8f87055c73687c28fd3161420847e383263c223f0cf9d14111f567ce818a8f87057c47380ce8f530ad42f6823c8f470a747f746918312113487040b9807e011c1dc405b8172016c34847619c9e244c337475b88aa12bc335474f88aa033a37ecd351a56108c62046998b1639e202dc05b01710bae55a8aa10846289a0e1c1c305d516fe19e840c8a6315542ad8d2e879f0c14585437d867a0c9217fc55b0b7e4482067c15f02ae12e2054c1a11c82244a032c123136d008e03280a90b261d8467d80a900ca008c0678d6505fe084c69b8cfb0432305c3da8dd90ab214c44318e8a8153008c0328ddf015237641e7837d178d140e0fd8bc6879f0f3c67d850303a22d3a281c3cf19f6084c69b86991ba2140c0e78d9e8d330e0c1d083631b8d140e026855912560d443b4876d0d121a6c88c8b0504be31541218d8c815302a4032437d841a29d2067c20d00c902a66ef81d3079e33ea032c0230706378c03280a903a22d3c0678dd90a0634dc34c8bc706c6371c1cf837c8d3315545a78383074e0eb46e88dc7136a174c29686990afd140e0e380a8819f074c054c0651bc6008c67d80a91bb2033c69b86fd182e082c6b281ed178e0e9c1d685311ba2371c39185d3068e1db428146fd99f602a46ec80cf1a6e14bc0328de30046444c36d871f0a622f1c34fc02d175914c62978383074e0eb46e88dc7006a14c2067cde30152376467d852f00ca008c1c182071aca07b45e383a7075a37446e38035068e0c4438e8727019d02a667d80651bc6008c1c181cd1a6e02a46b281ed178e0e9c1d68dd11b8e09cc0ee8b4e84e714ec01a804d0692249488740a980ca166477740659bc6008c6ef827300ca35940f780a880cb07446ef858b19f614d40fd8bc70416081c60b8d3703ba37642e780651b8e158601a8bac84e7378c6ef802307062d3c2b0869f1aca07d45e381d31bb214a42e7827303a637641d081c71ba234dc365c3510f091a7e5a78ddf0b16008c1c182071a6e074c6ec85290b9e09cc03286cb178d15865a78cfb0ac21a7c69b40658742082c0328dd08d3f378c6ef81ef1aca009c29a820b175a) (ReplayFast.packedGroup 6 0x233c63e8cd303f2354a63ec1eb03e633a2249c2b51e150cb624982c11146250c42c8929065a2472413c82700022ab40f78a4c98db03ec076801e986f03b407d804e87af0f641eb844d210d27662c7808103c5275e0148a52938f275c4ec84b8879b11244e34381879a0e025d7cc9f170607dc6334059898a0cf40908377080e324c02c8d6100f501660298058967f0d3c1a38b3e96fb0fe44cc482d81de03a484d882c87a313641e8479d87461e725b1c3f907f627125aac7ff1f692cee33285470b691dfe3bf904a960f11c477d4ac381ba007a54ec1e9029e1f5253bc2a3101618da538c5dd21de13a2529c52d068e155480b442596c610922c3c1430b0e3e42528c29923a917ee18185fb00bd093612689c51e5e2212126c9bd099622148938f35049a273c03788be944f068c0ce80f1054a09422fdc2e50fb91576442806913190be674487e081ef0b042ae40eb89160a7c08981391676183c26d841909963a3c07b80eb213617ec02b87ef18c21fec17c4a23917e40f442bd0ad0cfd0cfe04e8856846b03c42a18235067d27fe306863a93bf0c0c1b849b39a522d046d98db50bea36da4d5cb4f166e07c457a49a79b3618946e940db81b60acc8c3416182c241424cdc123227601aa11dc6130ee209fa007c00f0475264e0078ebc92f3003c77f40af801e02ba059c00f01650cfe007833e81eb003c07a48fb801e338242dc00f144d215e00789788387003c0e140a9801e02a23f0c00f0fc11f5600787d4907f003c6464839801e288a306c00f0c1920c600789de905f003c816482d801e3dda411c00f1f3920760078c88901f003c61b47b1801e1ec218ec00f06391f7600787dc8ee3003c3b8480b801e2a720a9c00f02a508ce0078232900f003c8144801801e3b7a074c00f01d11ffe0078f1a8ff7003c77b47f1801e3a4a3f7c00f1cd11f5e0078e4086df003c1b747cb801e39c2292c00f0a49007e007801e8213144408447c78f8e344c0f58d7a8f8f07e40f98cda8a37146c42b47c19b9207f45e947b7801e364228dc51b03f207f45c94791841a2e223bfce4f0c1e19fa320c48b0c75116622a84591d35161e04d809d0b0d18a66c28c49084635ca2c3c00f1f3a38b228fccdf03ee2eba281c50319f62e6c0fe8d1a8a07147c2818dde8a3f07e428f4523811a3e4228fc1f717c5146e68681f717a9145e5be8c6c8a1f327c0fe8b8288fb00c4073435b91fa16ac47640eb88fa41bc075835b10b5133e8d689228987294452984b887cb133c26183e507de266a267c3f107f6100c4c944c393560fe44ca4445810a32ea20dcf4909a90a0630d819f03460bbc08d8280860f19245834305831e017c7538303898e063c858419181320fe4065408b899e3eca027c00f0342022a00dc1f719b5005613b88fc801f00540078303060a208c4078f6322d6132c76887c108f620c4788828b09c220743de8757088a1d3439586bb1dfa18a200ac015107d003e007850f0a360c142d6400f802a003c00d8ee6801f003c261850f009e423440e800f098600544118303107e20bc41c856f06160fcc0c88dfe860b003c28d850f0b5e130a00dc00f009e0c1c20485231ca1003e18280150a1e003c28d801b104616b433f90f1013e489a1e4c18d22b50c1628d850f0b5e005433f804f0a2e143c41c9081080a161c1e48305107d0f2670d8dd903e61dfc6be43058ade20720c8ccb309ea38220bac2c118f9047e049915a80bf050c0c78ff8803b0d1c5aa40158a36143c2d7801d00be147c08f80150f6e202c40087ff0b5602640e88af2802b017c182811f001e147c151801d009e00540ba840900f6071c0e983c9060643c40c88bc3169237046e98d3101320d8a1e4c4c7218e434427a88fa82eb017c08f8305134e147c18184130b0a0744806411f899a3bca02fc9b302ea1dfc02f811f101e3c240c8c2c10ff5017e261805e82eb00744d9819109861334181902f0efe00740c9804f02ea0a8c02784d90cf60f240e982e5158618da0c8c4c3009e0c0c0c8877f032640bc0ba8f168323146c28785af0efe3b5200ec191003a456a0c8c191003a146c287841b099a16bc779441b88360c161828523843229c228fc77f1711106e53b8412879f122c75790fe80bf19ec236401d854a26cc00e84cd009e136475d800f01e240240e88a48803b013c4d984cd09b2106c2878157003a320c840401d809e136475d83031ec63c4c4d9848b0f220a9420d8307019e19040ab815b099a024c29183dd074e3c7400e805f07920f3c050882d101e147c8bf87f08a3f147c8bf87ee8a3f119425e84e280bf0c0c7b1880300be20c473e87c70f961f5c23284bd13fd017e02f8806803b0a94027848b0f22136475d851f003a091411e811f0cf63d647a391409e3b00748c38251023e0ad478bc67b17f51e460c887909e27003c00e85231d120f12788c83107f2208a11dc29d047517f664b85438bfa150c12c4f0f85be3b72753c03d02992c9e237914c847708ec5938ea69d7b0b7c0e28ebc9beb06ac6fa45c98b92062275bc585211939be444906499c30a8c75b4c69831e0ae617482b897f73f945fd8d1b03e633825fdc1eb03f2360a2e8c5cf0ba238425fac4f508252e160f98bf496ef2ddc5b781fd17f52dde0fc81f716ed2df65be81f903ee2e125becb7d03fa31a272ec46f07da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42242d9878d0cfe00041c189f70c4207c42b889c70f8a001239fc1d10e7e074c4f9473f839e07442c983cd049210640e98a2f024621ea2c9c25f039e1154224824f03a618ec33f425f8492073c20c845508ae1cfc2c98a9b049e074c0e3824315ca2b5c534827d1516189412f88f28e7f073c22a84491875164e0e781d1079a1694124841903aa1c144938a3313f22b2c3f5887910ee219c442856f069229c2124c2490e7e1f142c947eb9536048c4fc47c58a9207542568453074e134c8058b968b27164c39f8249038e074c0e781d10f8a12c422a845709421fac122827d0ffa059c12481c7007e073c0e887c5079a20ba3fec03f08320754382819d083e128422484f70ffa16cc33a83030706026c4ef82f3003e28a44f38a8f15762af40248123148520be20c81d50e0a067420f81931d122e547de85b28fd7164c0e787c5083a107c12a823d039e11540e3845704fe07443e284ad08a608541ea806104661faa39fc7c50269164e3e2824903a215240ce84b1095e10742298455094205ac01f81d3038e1a5c2b4873f0a4a0afc12285928d2f12c4257820d20160af404d8a0e8b2712843e284b102d609240e3803f03a2067425684530d2e164c10a8b9507b6002c3f5c41903aa1c142068975158a28b42118ad08f8b092402187c502b6074c0e385b303a206741d3809b172a08641c181d10832075438289d68f8b09240e3804303a206741c580910432067412481d10086071c1c58091042a115412481c708ae067402182eb071600040e7824304fa12bc295c6730a5612c420f8457105e0dc2295c45308aa115c2248a9f03e2281a048c4b1095a02421c5c1c703a6114c22a873f041a15a2175c243096212bc89e91588493092412182ea812302445ca42eb896212840b5841903aa1c14124824505d60e2c0f98a1300010e2e124841903aa1c1412182450fd509261c58a8909421f142588aad0a5600040b5820714ca073c54b824f0492097c106820b15b6287c2ad8051036e1b6c74b876704120aac55f438b8f8a0e2c103852b00010e2e22a8457039e09f425684a10832075438287c5077227f45008a0304be28dc0fe8aa1071623b251bc41903aa1c1450591d711d9280e50181fd1519280654381fd140127f652f81fd13f91f1650287c4941f08545ca47c594260004507824f055e07cc51b42af88aa11240e781d30c76284c0008a890f8a2ab41578942941f284c00081d3039e10640ea870503a20f3456e8ac9152e28c45448ad513ea0d3c0918a0f055e215256ec1f3141d284e01f819d040e021c10581d11729283e0e981cf08320754382845508ae2a345508a87154e07440e38e3113ca207c13e8a5f069e097c4274a05896212bc8aa452b99d22ab40fa8a048493284c0fe8adc83ab074c0ea8cd3008e10643c9819d049e283a0eac52b03aa334c023852b08321e4c0ce8249141d14ae0e9852b0486334c02384190f260674507c4b1083e1284224816b00160e84729801e91ff238414488608a57334c20c845308aa115c224852b1d5226ec5bf81c7152e2a243e2827d11fe2992295ca0f151a07f45bf81d10a56280a507c41919a61e4c229845508ae11247548b7f03a2071c295836d04fa102c50781fd0cfe2ada507ca131402283c67f89fc91ff097c47f4a3782b628da67fc25f0c4a23fa674c1f303e2284266bc4b10942059a669c4530892074c0e8836a9877074c31e4b8b971607c466949fb83d627ea5cccc3b19ae07dc5cc4c3b936e07c45cc422d845a1abc0324ba7974e07b40f88c3c974f311c0fb8c3a8b6b14742da4b99936e2e9c0f58b8e9667295c52c84b88a3f3b6c28f81f103d62e6258fcb1f03d62cca66dc09d19113366041809b2391322604d801e97172e2c5da4bcb99fe2f2c0fb8db697c317542e98be0967f366c0fa8bb494870d3c2bf80291d9528fe5b38b4703e62cca4eec351167e368a4ebca3b13ba28fc51c8a430ba6275a633cc81193e07ac633405b80b6088a603cc67197607e464f4b9588ae114c20f8c88970b1134228806096df365c6d481f919cd06ce13081b3051d224e66d889290bf301c42f81f916dd21464288b8503e607e466c4b859aee07ac6864b17962e07cc5904b6f970a301a54ccbd503e235da01cc1631f2200e43f74a7594ea2dba431c4cd067e218a4e1ca971532173c54a401b9386006c0f88b9499a7334c5d181f71aa133866bf8ddb03d6345a5f0cbe11bb607dc68b4b718fba0c0a5b7cb7116de07ac5b94b9583d62e52431c7ef02d11f1e3e38862975707cc5f14b8b974607ac5c54b7792fa3ad428b401b80362eaa43fcb7710fd336e66d81f303d633fa66dccd703f235a2635c037007a04ca529c2cf05fa1c3c38b8ec91dda429c76249ff994a331c0fc8c6a93970a1476741518d420544351468382ce482c0b440eb81e603aa1fbc4bf07ed195634181b6893b040c16882fd1e561c3c389849d1d921aec8a78654827b042c09e47c38ba6294a11dd0f50475182e26489fe892717b42494567854637d2269c03f1395125e0d185e90a49070e0af87c2833f067c0e1449582060b448de8566827b134c24b84950279134e269860b088e419a659c143031e3162646c70517f5254e4a9894895ef2be40f98af68a43148484f4c8980c2007a63ec3b71d1a2e2258dc34706a22cbc0f58b1a919f) (ReplayFast.packedGroup 6 0x173c5eb4825894613345ee481f97da2fc42e78bee903311c478047fd87060d8a247cc990922123a3f5c149099a20fa3e9c20d159e19fa3e8c0871d1a244c0674295869e156414a85768f8b0e0c34b47c389160a9c77247bf8b2a193a3d6cb99136d1dae55e8ac10b9e2afa2f2cfdb097108f612b85e504791d6e17989df11251cfe64d8cab03f2319219fc09b1f2109e62668278815f02bc8ef801e81df0cfc43180ef02c51cee26390d08e6b22e457c438598260e1460646dd815e1b7237ac2e723f91b0e670838703e607e466f419f813a026c0cf4697996e331458a836318e91a4644f8b1703f207ac59a466b8cd6374233ac0bf017a2bcc0fc8ae88cdb068486f466b9a2207dc5ed46698c26120c31e4667817602fc5df459383e636146be86250b25194e6dd8dfb03e635aa320d20d0bc118a66ad89728b8f057c7e145c398222ffc57b85f51819164e0f98629137d15c6456896f00de25922b2cdf1114514e60d081e716a914ae66681f91a811486330822289ff07e46888bfd017e2c8a161c3a1058502960528dde89a334546848cd1164617d468d44859a0236ec0fc8dfa889b068c29043d385821fe21c3c8bd19c10cee80e84610c810cbe5e5832f03fa07e45c7432f90fa33b2196cb8b1df10b4e169832d03ea07f46a8432d974607cc59f42d39aa62ee40f88d9a852b1dac38f80990afd036626889f111560b4c46f40138e760cbc1c383a7072e0e842038e4d0706097c226820d042e084c24286490c8a199c19690ad013a026c27f84f102b629ec06c8013052a25e206cc35d039e07640ed85eb04ae227c3e385f107a633bc1b18cca802708f400980d906763fca27fc20d1e11121626d866d089e11540678652889b0e1c361832f074e101c27384851c9a1134196c25f215a0cb2242c1c717f511361c384e7065e0e841d3865107062fec0e981d11a6e2d3c1f18de31bb235942e78ed687c7374c1b18dc087a70f4c71f87c707c637cc2ac86cf0d123a1c0da889f00922c421f1c8351a610f4e68c81ef1ac50e1e1978e4d098a0e0c12f84db0ee63f4c27e8449089e11442428be7070e056c0ab91eb07c61a44338866b065a085410784b30c8e0f4c1d686f519061a042a485270bd613fc22685390aca14ac6f087c31b89159662587c318a514e667787c319ed14ae72d86d50e461b9c6068dc3175a34aa226cd2d181e33c45d68dcc87c70cbc2628fd3089213f45f38485089e11441c3815723d6056c3b98e4d0706097c26d82170b96084c336832d09660f4c1d685f719061a042a484ff07c631346de8dcf089a33c21f1c3e30e8113fe6798dbf1bae313c226c4ff1cb50f8e6f28dc71a6e3154211834706c6261c48b8949236e22c21e9cc8d07610e1e178867107c619b2197c32f0f02113c2408485070e097c5408b5d0b960cb448c4387865e1dcc3c0848120761214227844d0b66097c33887350cd6082425983d312ea3ee4540820f10a2001419681d31b9634b46de85f51b910cbe19784e70b660e1a273c08704121d821c3cbfb065e1d6c263800d09b600fc0e99123038e3fec7e582230cd20e1c0d587fa865f003410685c7042e172c2e1832f0b6606ac5fd44d193e2243a256c20d17f5128637b840d03e635f2206d0131c42189470d42af90e2236212fc675055e097c2068801054619d42418ee4881b191c27343fd839e30ea1c5c1dd18bd0e1e3d68568861b009c5d642eb8206391c1a942af85463d3a12fc1a1033a120c33a825f1c9a2b645c482af0fa1097e86281a1033a19d424184c70aca097c8708ad917120abe0ad827d854601d212fc675090629fc30788250fa61efc268881a84932dc402f4133852e020c6358133026b014c00f409189621dd43f7403383a202440e78539012204d40e9803f033a056c12f803303e60004103808704162e52019c091026a056c0e980330492073c20c81d50e0a2b2454b8ad513ea28c41a7812310cd097e12481cf083207543828aa113ca207c553834f10cd04d6048803319ae093c1218a05055e284c0424091896212840b581d1008610640ea8705049200cc25684a10772266409a819d083e103405784ad0066128420c81d50e0a0ee41248999026a10340ce845307b6084c1068090826b0e1c5058a11070a2832019c4a1089200cc09a825f02b61f1427c425f88aa115c0e78135038e090c13e804303a2067425782eb071600040488215043214aa09ac30d04be04d40e781d113c610640ea8705152209240e981c70f8a2a5452e8a9313ba26141fd8362861b073c0e883cd049210640ea870509621284433888502d6074c3e28401159a00141a78ac484bf07440e7819d095a107c229881f026a00fc3e2825f061a02bc1ea430d849210640e3803f03a2073c0ea819d096212bc22a897512a60a14160809b172a082c10a82bd12f2233212fca2d02460012019c033039e097c0e98a9484bf073c546859303a2278c20c81d50e0a2a442a48249033a12c4256845309420d3c4a489830582245c0b5803f038e1f1434b83d3061a2a4a019c59303a2092420c81d50e0a1cfc019825f024628ac1a7831312921c740e382850d12465c40c425f839e07441e682490832075438284b1094221dc433888502d60ff41a787c5158900ce2c9825f03a2152420c81d50e0a12c425784ad094227a44f289db0066)) (q (ReplayFast.packedGroup 6 0x15d66fd81fd179915ce6bc81f117b511ce6e48d7503d6342a216ca23226e23f21f1c37b241d0d0e6b881eb1a0d0c961bb90a0854f42b4153867c85ef275405f8a74856b026c04e82f8800300044dc81f113f50ace19b8cac852b12ac46e8b3284cf165c00041b7828e1e820d7c115042a42ca072c2b310ed01ee3008f9f203d01d6028897680ab136c3a7867280a72e740fa8d1e805b014c0168ddb00aa2d240e8879080ab014c5e1802d1bb602ec10c8c1280a7014c698802d1bb608346af8ca300aa2d2402680e51b3606bc0e9803f1ba601ec2ac8ffb1826056c7458c510dc20094091869b00d60cf41a78074835f01545a480e500a634c46cd802d1bb633d40ef8027042e08646db8c1304c202fc8888dcb0db6150436882f681cb076c02a8b49039e33d401380531a6206bc6e9407b80aa2d240298d31005a376c1c1821918260f8c05f83a11b9501566ef80e51b9600b46ed80531a62085c0ec821903a207746db8d9b182633d46e9826100a214bc2ac81b70dc61d2c13383f1080215dc31089a71bba015433b85cb11dd015601b90f504ee0eec2f486770cb621948c4854b08be01541b2807a84cf374c2978d311b3636dc130802d1bb63ab486088fd068e18844d390f504ee37046ee854b0bd2196c33b40e580c6328c04980531a6200b46ed83dd043213d40658c1303ba1a9c35581d11ba61d643c18cf50bb23ab487b89c480a700b41098dda805b00b40e38d3101ca2d240298dcb005a030405f8bc31826328c0ad820b18a2073c6af80251b36080e09182fe81cb0744016407586963702029c02d00a607445a440539946014c0728dc105862f0c105807481cb00b402981d31ba6081c69887fd005a014c0e98dd3039e081c69883dd033a16e48918bc3052a18844d38ddf237237745fa840f0cfa15341058209066225843ff91ca80a700b40e781d103a6071c6cd8b491ba634c4298804d22421b84371869b0e96014c0728dc10a5a0d3c2bb8b05134e1f6462840e5805a011c2a7868d064a2c1407f8c5080a700b46af81d11692071c69891210db609a40e981cf0b1e0e0c1f183a1178601fc0f18053042a01d605d8c1280a7448436f87031b3600b46db8d4d04c209141218ddd18a2269c027c123052500c606782b50fa100b667a80311692009c01682030422082c6988b8922421b6c36882f700770e840208ffa80630d0c10181d91b3600b467a8215039636dc1058d3117123a7c0418037013e1b6c1d086d111563702016c267169207641338b4903ba01d467a802d18a200c410182671692014c6e585b91ba638d429785551be61b4c36b82590d661d2c2ba833d068e370401d854b064e3fb4027842102420334072407599ea00b4628803100ea080c1338b491b9616e45c48037026a03340ee8dd31c6a14bc2aa8df30da61b5c12c86b30e9615d419e83471fd23704090854b064e1084072434383ba374a016c02d1ba6099c0ee8b48805b080c1338b491b9633d42b5852f0aaa174c01686d70e9615cc2ba89a706863772016c05319ea069c0168bc302b630dc76a4343867a0d1c2168dc084cf372c1018343041633d410182111a62009c6af8b8905fe099c0ed8d9a85ff4484370869b0b1e013403583eb08020bfa1a1ccf5004e372c2dc8dd31c6a14bc2aa835121790bde75f8dc084cf048c628815b1945080e2dc82f7169225a40498c1319ea2aac55781d9129a072c0ee8d9b1b9638d46988dd31cf2014429785890b1e46647568d5f040611cc3118625068e0d0c0d081b90dda1a2c6ee8dc102920404133854b132623f24a6c2f7169225a46098cf503ba374c0e5852f1a6226145108ee3129926166098d3112d233d41d0894d8ac2370217bc06312d22d2460980bf1b9633d401382f7039a15046988a6d1b810bde67a8c1312d22d2405f8ca302b631446e580270096374c297894d0392366c09181a713361b4c19e834f0d66370423e842105ed253667a8dd30a5e2d24013894d182525a66098bc312d202ec5a4496983ba2e241038cf51ba614bc5e1802d129b2eb469844978a7e125a3ecc24f1bb90c9619e834f064a3702357c55900a209ac3ec81b48ccb29345508a1d156229bc52f459794ae07ac55b44c38b2e16642ca84c3129a25a433244239a2237440f58d78802f071c4c2815b1a5e26dc6eb8017182201340148c4f0846039c3578689222606c46ea8261042e36d24dbc24f048a313c1168d88802f013401f82151ff636d41c1815b04c2082c62781230e4206c46eb86db048a3a5c6c48845002d2616091815b189d260e68e81f91c3d25d65d081fd1a91254e01189531b0607f45d8495383e22eaa09ac037010604d2316c4dd028618b21c0c397070118b6316818a929f113c824494983f2009c6078bad1a59249e6e681f91a1d24666258c41189e17d462849178b021542007c613001d19a614e8668921f151474e48f39ace231246fc069183517be2f7852491b3253c54c81fd03e62ea245ec1d3231d22e626d84b8803b00745a98de7069e37ba00ec01d16a20d446f4401d86920072455c0351be5227e5af8e8c90fb330c65a8b1306c631ca19fc7ef067e31b243cc7931ed21c1243bc02b056a3a6a159c4b7095612c425382b31d6921c60438fb090cf192448942958a5a0a52431c6c1167520d622f845724120f6a417cbd517a6) (ReplayFast.packedGroup 6 0x3344808c88807700fc0e782150432134c7fd803b005a0e0c4d985a90b4e23245a38d2f1baa36646df804d0a6244840d58261060200a436d86df0caa1c7c38185df06220c540348421052618842f98601214523262e78b4b1a6617d46e148b5961232841a78c9c916322c475248b39aba0d3c6ac48b18c4219e234ccb2516962d1434c8af891532b3c33d487998f6056c623427584ea09622dbc8670cf50d9e7b485b706cd09d613a82568e132d2c6e1834f1ba91a1e5928d2b069e34ba2dac369115203aa280c19d034216d45fd42dd8b6e21e2001c2dd0e121a1c75081b10a02000c759489b869e03aa448c01f0352461a436c2f1041608347ec486b9d4603aa038c07101d51f263188022899303ec01b81628663387426442e9860e438c174814304f2002c3e48a9c85db19ec011429f9d9e3e6a11ac33101d50716176829f02260714245861b046921a688080ea90ab120407548179c6e03aa1f6c3ed102e1d4c7cd484f93ba369a424d165170d03d608880f483ab075444c86c087a70f4c406482d890e25c240dce6512dd075620c81d50e09056625884ab096e05240ac8b7690233aac07547cf8bce24123d8c36901d51136288819d08991d7630885688c6f0a8c31b407980f203aa170cf6901d5053e0a782e08a0f141c075474386ee1afe82280ea8c8f131450c43d19e620f621e5c65b0356436a1a2c56f00d21afc470422f82264182075c98d079608bc0a183450c1e03ac48e82e90f9e1f2411c818b08a220f43d843cb845e0d141e8818f079619fc49943d1868a0ae41e5c91d01d70d1411780eb1316017c181818f007a206c0a642879e9604a2075c287129603ac16383ca8793272c7cd4287929608bc07582c7050e42443af8719207a0bf4142886c850f12f44e0422f916a05bc1a2894b079203ac08582cd07a2262c856825f10d63ecc143822f0e1e47044d78c0510aa21cc645898087a30d141e8860f129603ac16690331302191c415891c8c8f41ac4e043d1929603ac16683cb9d9a263a075c0eb11d50f264a580eb0792262c3d588ea8793252c1a280eb04be0f241e5891b11d20504142823e8797252c0758da1243e23221e4c94b01d60aa41e4828b07960bf475c88ea8797252c07582cd11d50f261a2825f131d0d161e4899081d70f240758990830b0b2458340eb868a03ac45a88b1030903ae075834504be04840b78f3711350d16075894b13163f8445a81030806389c3a989af025a1d0c1e840eb90da42b407581131fc2186c40d88b5014e260471e87330cfe1bac25786470c8a0a7c630852501e2150a075c75d10da3f841e588b51296262c0378b0301d638bc3a989af025a0d141e8c91d0c9220421e5ca1717e6044c30d84db13162c0c40d867f0dd62fac14f8e451db22b9c2088413079620b43ba803907a233623aecfe11316100c3ae875f1c5e21a443688b5131603ae40d898901d6263a3aec94b1fc21b3445a8345123a05243ae48119f021ccc2dc8fbb130119061608ca4879320444c58641129621248bc898908ca213c4c7881b079221b448588909023252c856886d1166263c9128811116922ce4a58849215a21b440d8811116a3b4c448c19f11d52046320884902923fe440d88109093252c42490ad1122263c472891c9137252c4c7891d10da368445a4891923a212444d889111d5226e32190ad10da1e2c4a54891a15a21b44a582c1161631fc45a484992962124160891c9093194433d8ca50c8321243208a51112119064a5889b13161904238890b11d5226e0c788b50c82252c76988ea8c832244436894b215a0f220cfc641053246bc0cf88389123224448e894b031a2124321886d0f162eea448c91d129605d445a48499296263c427818f215a212444882c1157122464a5889b244a2152424c94b131e213c856818f1166212490188909167252c912886c9093252c42488b3215a213a448c94b244a1e6444848b1831e22d2408c2e516e10f264c583c91c5e1d4c76489af109e38e4408898f1e0623aa1e4c84f07922d5c81e8986879305244c583c9240a3b0407188b48793262c1e4884f1e06261a427c98b1162213c4c6818d078a1884328867d016e262c4c084111259213e4c5884f116340e445a484f91ca262c0a1898d109e215471387990ea623247b98d8f014222c2427c84f1e7a028487d8e5d1301213e2378969109e0a1c529496988de0a2c52988ea91cb452443648b1902e2602408cf1911690f2645888e5091e39f45be41339f1206341e283c901e204ca320c23105320b7c78788110c82079463649618cfe008a4a6c45704163e924a2cb91010e0754413490b850a294a481c10b08e20a148a948f989ea2d3a477cd45069e34fa46ec1430fa922ae3f78ac28bfb183c2fe45c9866e17222dac5110b6922066ac82ff1a5521de44088771215220616482d1128a21de16882cd2406240a3fed0ad11091f660818e328f43048c0268a428e9f129425b816884bb098412e8d22852b099c14a84b88def2fe40fc8c228c6f18dc31e861110011a2e3a7802c8943272407188c2881b1bdc20690130d161894250478393562bd484481fd16d91d3e6ec85cf1bc51b5e20183f1135915d62ba826112e9148e01585231c551386270809923990a2644288fd0512273a345c1f31b09188e22a80308b2f23e444082891391))) (q (q (ReplayFast.packedGroup 6 0x2452017c01513aa074c5a381c7164a15640068b430a5a073c59e8aeb01322cb403f8199060200bc74580510db63a5c38f868500922d2c10b8075167224543b380d1169a093c5804075801a00845a140498e3e09a40cc800d16860c042c789d90d5a089c59c80218486091458086e7169900560068b4315d600bc1058af9002a08341038b4b164a074c5368b18802b00345a1801515d600bc0068b47040e2c941058af9168608345a5852d21122eb458c401595d600340168207164a2d3c00a85b5168e083410588c9169624dc57c807509ea014432888b0802b07ec0e98b18801b00840068015009223dc1058937037a23e402d4049802a0034010804905fe080c5df8bc709ea2e0217fc049002a0034169c20b126e06f402d84f5178d012606080bb00920054006820b126e016c27a8c1680930304010802d03ea00540068a6b11b213d44a94015801a00840168015171223dc0e381cf00a60b4c024824f048a29e41168d4b03ea2eca101c02d1712071c02981d307ba019c060821917822f1471a86ca802b0034010802d0046081c104820d041606f402d8203002a02ec0258bc5173a0a9c2d485cf1782074c1868b8c854f162c03a88130ca20ef433e84110c4216147528bc0802b0034010802d10fe305460581cf03a6012460480151821080e0068021005a2bac5a58b4103f62c640e781d300922cf45a38015848a09742e78014837b1cd4033c0bf01822dca02dcb450cce303a006c021008200341d5839b0742016c18f81bd01d6019c10183150046026c0ad8157102a0bfc10682070412082c5ca862d00aa033c0c9845b054e04e218ac20309ae0cc4043820704162e540674067837a03ac02d800d07420084016831506620834103820b082a42b41af8927168a33c46968c0f00ce187a1afc0eb08021d04034869886631a44428806908021ff218ac1bd01d6016c00683a10042008c1a5885108020ffc4e241bd804606f418a83310697021c2db4331862a06f4011805b004200b433f82ed0c421614328865f0f8e158c3614315862a0c7e00683a1063e082c5848321993e02fc5f4431f80423c2218ac021001a0e6c02d81bd0756008c0ab82ff041a082402a867a85ff209c45c82ec8407068444c8827019d06f602d800d07420e6c1d580410042135c7fb81bd128a033c20f8827129a068400f41bd801a0e847fb802309e60c6418b805b004206f42c28e9504be0a8c198904703be1f5c103818f02b61d6a0decff7037a056c22641bd837a15f43fd8676837b13cc0de405b801a0e841cd8041033a074c0e7854f1132008c02d894f04063fdc2798e5306da117c16e81bd096e067431d824f048a037464442dd8066033a101c05b001a0e842a781d3033a00840248961125617e474a82ed10021fec32d8acf0412168a02dc0230e0a016c02485ff0cfd016e3828023001a0e8444c854f038e00cc0ce839b00b60b720dac65f0a41016e279809b01fe10cc18180cf0cee219c32f87fb0cba19842e4805a801b0104010802d001a288404f87ef011206d40e981cf0a9e1e4c1a5889901fe10cc62c87e708f625848568ef5037a1e041ee91ab169e048c62a41bd89ea19dc74a87fa836b010404f80891ff6478c010802d0d22217c05f8f0910a2056c1af89a50f8e0cf429481b509ea103c5ee82130b96210433e85591d0e18848c941b58082478c0108bfa8093008c024867e81eb00b471a820d10a217543e34049839e074c495804881cf2f140fd8cf68093008c33f870105d900860708021083210842ef85470b6604243c685af073e0ea418b831f0b12165449a80eb05fe194426d886307c605143f781550dba01240de8203036a074c07a80e6836b2d145a58b2508022292073c0eb00d2019c3a08dcd1a5a313429881b52186039a101c0eb13aa019c10142ff8b660e7c01082ed09a61dca02ec4f512f900862ef854700ba1c141938321004201141cf8e9d040703ac87489d506a21e3400d81db0a3e073419681d505ee080c0918ba716f50bde68f81ed1739080e17f80c11749075661e8cd50406332a02ec05d073e16ca02ec5b31d32151c3c685b303aa05140a3831b0732137c02e819d0c7e43f44b0405d83aa051c0a48e2b095612c42a380230636177c87481090cfe19ec3f7882d0c1e017417b41d58a8e0ea401183150bbe3a740ea43998a8e16cc1d483151d3a0e6218ac4af09520c521ccc3990b66008c2ef83bf03ab445c0ea43bf8636151c0a38145021218fc4d684811ed226ec282815521fa076c8b643998b66008c2ef86c106360e641d485470fda042474e91170cfe19ec2ca882d0c1e07542588147028a1fbc31f805d137629d487483bf0a3d1b061d4802306360e642ef854709ae12043f681091d3a165439e87ef03ab07544dc86c08e7b394c0de81d30b0a43a44ea851f0cee03041f88651174a3b5c5ce46b583b609622efc3ad0b65171e1b580ea8b4f455c89044d3886619da18ac4b7190503862a38e9c807719240a4879c804b00cc01f907d004a083488b8f0909ea055c2e3865f0cf5009601d803320fa00b40e78025007e16942e788c91566153c1d082c306961e4c39e809f04463c244a284330cc21ad2012c03f033a2aa45a38d2f1baa3664026912119421b6c37084f502ae056c358869b0b8e313c58284b3004a048c070833d17ba) (ReplayFast.packedGroup 6 0x541048087004601942db87d30cf5019600685b5041226cc0168023034213ac27a90ad049213bc032888500d203ac205836b0d06117425b81490ce60b5a032c00d0b560342029cb2515f22c640068b43006a14ec5d68b4a80930e941cb803102cd0086008800d039a00845a18b1916962c9401a853b0416019a010c1cd03b6004400a800d0412082c010907d009233dc6e18c151c4a36746998db9004e012c1309157036101260ed81cd0416008483e802d04120784049858b009233bc5258a4f03fe2fdc6728ccb19da0c0401485330dde012c2ad912104c2318c36d86df0dc219540ad86b10e061a6c61e8123160a0d041a682930c0a01f42234049839a082c010907d005a012463782fb224101260e6820b004241f40168535004e01243328bad03b641f401689ed0da61acc0ad81cd14c2310469281230fa2019423e81e71a46108437e84970af63a02024c027181a01ac5ff40218642056c024802d0b3214f42d8838300a602fc5fb80211829014e2f58dbd19e234b46e68a6d181d01262d2804919e241b44a48dcc809302fc5fb8c15070a0086606827317fd004600a800d002200840248b4b1b8614ec01385b307060e9c03a8dcc809300840088015001a0124029802e80cf2eb457c4053801a2d0c01a853b03b6073459e8b25175a069c57c86cf042a1a2474f8b4080930084008800d009216d4029802703b607342d9838300ce36f40358d2c80cf009c03381231102009c29d807586923252029c021001a01242da8011002a014c29d81cd00ea00342da85b3070609cc0118eef222e297c7588c6e80eb009c2d38d2c80a7312c0ad8c9c8093005483e802180220054006802d0d220e1c0f780271ab200840248d5d1166092c22188788093217c0168535070e07345d688408043009c01685350422169c420401199ee003467780210092005458c801110a20734420804d221e1b6c370869b0e3e076c4678053067a33ec8ce8015001a33bc0ad8c3d09ea104c1c186e712c218c467c4053960a220c61e4011805a004405f871d17ee1a241089121108101260068cef004200b42998cd516321f1c1a785550b9e1e14665824b0ed21b94393858f0376084410788fd0b7a217c44982d513b100860068cef16320054010802fa0fa16d2010c02120fa33c2010c029017e2fdc10881db18c633940ad81d4802b014c00a802f0042012405d8bf680cf365c6ca8d9d04e63492024c07500ce00bc0298015001a00843d980490176081c104820d0a762ffc6048c0b182a455c74f407580ce00bc0298015001a012405d809903b607245ff83631821019e0298015005e008405d8a74805f014c0178015001a00843d9820b0422086410a851f0f5a019c0f682f71ab201ae890853b22ad019e04c80950f6633bc66a8ccb0b1e01341b1912102961b6c36f86e103b609a438f87030d360cb40f182610562338c033833d00d20a4c310868080cf0c445828537187a091c67c405380a62dcc108801500422e345ce804d00a62dcc0068bbd0a761ecc10c8bc50ab64682029c00d177a00845c6853b005e00543d9805301d60d3c5e0853d039a2e745d6878d1789014e00a800d177a00845c6853b005e1ecc19e8053039a2e748fd831107060ca45d68bc480a700bc00a800d00421ecc5de8b8d178214ec0d386d50e4647fc2bf402f802a00845c4802f0a36082c033402f804200540178b890176082c43f402f80a60034010802d005e0054035802300ea0cf45c68b89005a0734106820b173a039c43f804d054e0e24890407580d600845c4800d0fb60834105882480d700841698b8880a700845c4806b05a600340108015005a014c5c4406b80420054006802d005e01ac5c440538046081c029406b840e01fa017cbbd03f633ba010c1a50042169401782050de21ce400a81c7173a01340cb800d177a00a4180854903a6073c5e08bb5139a3a1c1a785590a5a0e0c36d86e10dc616c438f869b0e961624189806b160a15dc35684c10be610a2017c1c7002a01d40e9800d03321a1c0068069012a02640de8dbf005e30446ae8219042a1c242c791210db609a40f188450486091462787211bad06f600688b5039e025419e85b5069e15647438049181a365436d86df0dc6356410c821504d21c0c38687091b66163c13081e3136a0ac427a8d87082209141de8dc50b821894165828e8333073c04c8095033234ac5ff8d2f1a4a14b410c820b042a15fc6998d1f1a521c7439185550b1e1b943b681e30aee0ac43128d23048a34d20ccc095009a06640178c111b32357410c82151baa163c89086db0dc209a434d81e3160a21141218c4e8333013404c80951d0e0d8c36d86e1009230346ca82690d36356410c8215160a370c6d98c4b0b1e090c0f182b11b0d034664e8ca106c631ba03ac0bb0029008600a81c7001a074c01680210b6a01d4011805380a60834105807f178a2dcc5e08b9d0b9e012c153407f841600bc05d85f517fd01d600681d30042071c00a820b05a600bc05d8099181a0d8c5ff4053977a012605d820b181900be05d820b182100860e9800d005a00bc0e38053002a17d4010402f977a07d46ac40219aba07d45e0401595d60054596807f13aa00345a1809903a6071c0e78b47164a2cf42ac802f15f2086410a8b4b1682163c1308ea10db609a438f81e30042)) (q (ReplayFast.packedGroup 6 0x1b3435b87af0256451c1418285127e23f4110821a818720dc16890ad110a040c23580eb0f2e23f414789b1080e030c05084151cea0c942dc85c50672196435b812701be200411940c3a15a03ac442810306a60bac36480df0d4e030c049873b01ef03dc49f428f85a2029c1f58eea82830934856888509be050403480eb00c625ac45f89d3133e0b4400389cf0b0a3a8c24c89b08283274c4b5824d215a2214147828511fa0a2c11388bf106e273c0a08839127d0506241899f098211ac21081411dd2190c21f86c50d8e26c4731872b052603ac18583f508ce31dc1ac42938906184c41e8eb6851f274c4b5824d215a221424e88be844f25ac45f89bd049a42b4442810309be0a7c219916922ea19dc18485f10ee60a4c1ee8ee90d8e1cac1478e4d01d601a423a822706aa11046c5428f851e273a153c43301fe3e5433b8a7a853f0a7c12690ad110a10cc8ba85f10ef6273a14fc24d029210cc23c84df0cee27443b980070b3a268a126c29f0cf627144b589cf117e274c84b806f10ee20a447e8caf049a0b7c892893e853f22fc21989bd138a12f4232829f11fa420c4e9429f938a25ac7178753135e19ec528829f110a3ba449f429f8c26122c078838b07250a4e4a0877b12790a3e00389a31efe2482098c1310fe108c61028b64843b12cc25a808f0579086e1188edd1e76392c5af821b043a0f6a139c453231909c62c280ea838b102c07540c18cfe03044048a230cf6271424582a501e207142fe890c838b10cc4ae880920d6071447e40c18cfe09c44e2867b01820a942458a2701e217f2138c22f0cf5030647e8a23127e02fe1f488ba817b02fc57680bd15f502fe05f80c116e9097660c8bc901762d4a0dac46108be06d2125c37b002108b61a3834f0329089e4a089d1118246dc4b641a586d2069407541b3976e2f245c98b9f17b2189417a81b2842714bc186421185ea0984157420f801a11cc1b4819501d60d3c59881eb1a050816708834f1c090196032800c840713d476a41ff87421a3200ac015040607cc0ff8e1a8407312459b822d1a9d07fe5b6834f1c1907ee6ba8e0f03e637220fac1d310a107be22b8a3483db1f0470741a5801a07540d281f1166107560ea8dc8839307246e441d597a607c46ba41c99a1607dc5e94053801a014c0e483491a0a07ac6b741c9963e0032029cb1b0019013e0e981d1001a013c51f8053069207cc6b741bd858200320dac20d22a1069e45382d912b506965e78af117a606661b4889a82ef1024075414b88ea1ae421340e7858a1e7c1b840e3910a0a7c4e240d1860e0f4a04ac09512c9029624480ea812b0b0449c407f900218342f7407d8ce619bc567844f08ba19fc1b3827080eb08dc128406782920afa032cb3103e61f34700405396ce0d24703404f86a20d1c5ac81f3165d00ee4938e12803b00743d8402f878e03aa010c4bd1f41005e26d803a802b23bc595401198da1fc2006c0230022005400681d30b6a014c0338885038e005c01083dd034a024c01781e103fe1bc477686a91f36032c03289c4805f0044027805300ce2214010800d03a616d40e7802f187213d43f1404f8022093c027402f80220054017803f001a074c2da809b039e06744118075042a02dc05887dd16e21044455867f048a3e5a03ac0150022226400681d30b6a00bc019803f038e050c62d809b033a1f840da84f505d901ae178822280cf014c01780671446003400881d30b6a008400b81c7039e03c482790ad02ee408420883d1138a19ec10a80e3231210b44d94067801a00440e98021038e0292029c021002e004400a800d03a616d40e380250d15013e00a80110486014c0ad804e80a700840168017002200340e981c7039e2d0c5a58b3d164a2d1c5a68b39060214cc298858b0b9e065c31289ea809f00440178383001a074c0e380d0805f0044027824f048600ba027c015001a00440e985b5002e00fc7fd809f01122f7485684c7033a28843f78021005a071c0e7816709ea2d3c027891902461a2c442402f80220054010803f23c6073c441825480430054006801103a600ba00bc00d002a00440e985b5002e15241d3900a802f003400881d3042e086410681c7039e00b42e1801716862cb459e8b25168e16340408051221a1b6c134871f03c624541228243169a2c0431286e70b563a9200bc011002a00340e985b5038e08340168217136600840e780331e12226402782dd094a12dc00b85150bda191473982ed04ee09747b2835a802f0054008800d03a616d41068f0900ce226401082dd0b36085c0ce865b002e091415b864e804302241c04017801a005400881d3041a071c0168f09039e013c00b800d002a00440e981cf038e00b410682190b863c24025821713660084112815b04a9008600680150022074c0e781c7005a013c010871d0e4a1a2434e8e870d0e348c58282431881013e0298d988043008400bc0171b7d008601680211a5637146c38e8704c2189412186df12321c0c027406783560042029cd950bea3492010c5f50626348c12186fc802300441098021002208343da86910432217c05f88511e12014c27a8bfa80a70bb44b085cb0fd1008600a800d0b6a41f40068011041a00b434887c7108217d467781ef1ab10046008805304160082029c2070021008600a800d004216d4008805320fa) (ReplayFast.packedGroup 6 0x47409e8ff308c6107418e40b386ee0302048c859012242b449c409190b20244059806300f21bfc1ff875f0d56030c51380630196024c491807380e601b4266813101dd03ce079818281871bfc3af86ab07fe486a059c0b3018604cc2b280b300c63c148ad80a501261bfc1ff871b0ebd030e14b89ee8167018c26f89110116234481c80c3111a0fe41e28b57031a0284466811f07c1024626f88591222022c04888d3122206440598c43031a24bc81c889c83231084078844d0266159462140c3911a030c465409190b2137c04889108187133406140b388fe3d0a048c43301e2289c24589390116234c4988613072638bc031875f0d5602cc048819112450246266816b00e60242059c0f109160e4c04980630196100c03f408b8166022c81e88a3059a24e481980b301160a942458a27086603c444c825b126224a42328e2f1ef642143a98757027e251c4d7872b0c1e21cc03f8543207e028420185cb04e6042c80e846300c601e4195833706aa1fec18588051245042e22f810d230a2242045c0b31272022c5ab89430c4e228a045c1c302160b3449c8943118e022a0e1c0b301e224e445188c7031a0f1485d80a11aae248a059c859016624e20d6c12b0525060e265816a829f24e4068c2cd050a0bf438789af06a602843888731180a08fc24d84911e8a3b4c06840e39252251c2e5823507b103461c88929128e248c0bb8fbe818b208c00f813d204902fe031800c816711c4142810500fe100c3d588191c4e106c52983c901be1d543af82c5058e1cc4355894701a2228c0a1879512523d4c49184cd04f2002c0b587d501261cb203fc07f017e25ac06289c501660634442847101c623f41428a5313a5038e07180bf0286053c13c8f89106e20c20a7c0c5138a02fc059818d110a11c403f896b13a6267c0a7890b11f9053e06289c5017e02cc0c6888508e22d8c86b87570e5612fc03f89d30cf625ac0a7893f05963e8c85c89cf0c06110414c8433137a225c07b82710c79053e07180c5138a02fc059818d110a11c40a78f3d241a028404984e2829b02dc7b940e381c602cc0ad80c500fe19ec0ce866c81c703fc07680fb0166037c05f818d110a03144e28471017e050c4b589bd1c5e1d5c35d8e49106223f2059c0bf028602cc85d8f9101da20dc15a40b3817e050c62c80c500fe19ec4b589c51112038c0a6888508e213943ab86bb0306037c07d80ed1c9223f408d8a09106e02ca0c1c14d110a031403f867b01c602fc0a189c512d6059c25181831412061c22f811b058a0f5447e83dd0791060e05b80be829b031403f867b01c644e405f40e3818a27142078cc107f2038a03fc0bf05e201fa071c3ef132901fe05f807f0c36046c7eb407f80fe24fc05f8f7911fa0314442896b138a0b1c14281050f7a11c407182fd07f21c4c38b86bb1dda392471784e501be12ec4de899f02820a0c218407f818a02fc0a184dd060e438c324814d0f2a296c73f81e50efe24cc13d821f0cc619fc0c58311023231b403f82e9035a070c2d98790829b0ae405f40c58ffa25ac05f814d0286063c181805f20862a0406f809308a221541ee818300d2028406286a50d7641ec5b0414d817e063c181805f01be00f41648f0705c623f416b814d0ced0b5e4b580bf0346068441987f30252242435b82f11d9245cc41d42c9817e097c18180df05923c1c47e82d705c717ec172878e85af25ac4de846b1c921adc76489d31ebe24fa164ccb3017d0a2642a90428187050c0c68ec2817f02fc4b540c1846a0f5205fc289138a22fc16b893f05c6030405f88fc81830b8c14488bf138a0b5c49f82c9206626c406185cb0e6603042598885160e0f741ff86be85c722fc16b893f0512271433f89cf00de190216bc289138a22fc06182d70cfe273c36c806f0e5223f216bc0c30c920a244e288bf05ae23f417185b902f61ccc4d842d78186183c14489c5117e0b34819882b136109b616b880681830a2406180c104d90a2645f896b0636030c12f831f215a221414491c3127d0c7e45f896b063623f416680c304be42b44428289063e267c794831b11fa22fc4b582cd01860d4c05080a715de26c218fc0c304be273c26f8007117d0c6e4b580c304be273c856888501860c6c79b893e86370a2c8e188be8633213c3d8431784121f4a18ac4d910690c4e33a800c8623068454e409189560242186cafd0f610bfe4248ca485f70b3448142f78dee303a0acc4a702b10bae4c18de285bb15cc6e842d991e625ca16bc0fb067d0b562958d2c84eb0834273423d84ea08f2169c2a506750086232802085a313341f142bf8f1e1eda0ffc04103fd06de04d81b6857b0cf420842b1867a0c9a14fc33d064503ae1b680ea85270d94075428f880a03aa141c31701d5093618d80ea80ef01dc07542338afa03aa113c31901d508862c180ea843715e4075414188f603aa09ec33501d504ae19980ea81ef121c07540c3917e0934856888512d605044e980c30cee273c726855d0929030e12690ad110a089c235814113a6030c031855d0816161487e894f08be0cac09e88fd1d5606ec14e8635208d030e41b824d215a2214113846b12d6274c1688103018626c405383530d8e1aec095828511fa067c07b40c382820934856822712d6274c442846b01860b440818e571d0602842dc83530cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x19ec102402982be055c40a80cf08b6135c09c8192804f0b0c1068003001a081c105820902b6009c0148b2116b22bfc01a8051010100a60148d071c0e382c1098c1e805301fc0f080930052080468986f106c63bb468d83f709ea19ec3bf8094805300a40268ebf01021b3c0258c28810314ec75f8bad0d9e3864025c6892215009e5948d43199e34f46a38c450aaa14bc1a784431a9215dc27a86210cfd000e1ee800d0ad6076c0e6854100fe04940018a631a4e333c5338d3d03d6009c6908ebf0416082436986d51802056c69c87030d36012c62282f502462c141468341069a0994131874906e9000e0e68541024a0f74006812d0686076c00683dd0a820734092812d119e01340cb83010052000c10b82150d86217c88786db0dbe1b8436882690e06020475f8cdc810300340f5808113b21a3c15481bd019a056c8c38c3f04b6048c146400380520c040ed812d119e01340cb807f039a15ac049889304c20bd40d886db0dbe1b8409382690e061c2c156800300b20b6c15b8225026216e410c85d710be1ddc040817102e63b2434781e301a616440918fc7052104c611180a108d2031a096c1db03c20834104815b025a04c401481268263013489081b11b5a09846fc412d9bd6341c6d28c5704c20bd40918436824f15ac36d86d100fe024c75f82010dda1de42ee41258d222c845ac8b290416083429d803515fe2eb45b5411f88a2117c14940fd944a291c5228ca5019201fc2008403012a052408f84cd1f2204947e783ad198a03f42e9820d199104961f3820d08d9047e2d98f15198d03f63d881d10e8d038e323867a81a304f43ba80ea819303440648c6681a303246408c9f088a07c40e88b8303a6177c65c8b0f033232c2064c0c100562eba060c02b0a1e422465d402b84162fac103820d197a28ec51e8c71017e16640158209055216cc777890f194e039465c8cbf191e178c35740bf9976301c0e98cb90b9e01fa055c4c710aa13e2051c90901230adc02c408b843606b202cc0a301160a74309809100fe016449c8e270ebe1aac06880ab017e19ec3d1863904e237b40fe87c8817f024403f80591272034405f80a10b4a0304491808b0242038c39b81310192064c0e98516817f255452a81fd017d038e32880a10e6e038a064c0590146022c309829d015618f433d80d10b4a024403f89391c4e1d7c355812100d203246f68131014207f439b800d03a2064c28b40ab81a2024403f80591272389c3af86ab014603dc0558ded03fa0bb2068c0c11246024403f80591272389c3ac877d0ebe1aac20184710146022c14e8a710bb215ac2dc80d10cf6251c3d189a90b7603dc494806901920ddc8e840d180b201fc04889391c4e1d643be84030bb216e42388a710ad6028c045829d024202ac3c38c7f1cce3e040c98247229502ae051808b053a03f202cc91100fe022c06080a3012202ac3fc89231f12016449481791e0e228a02cc48300fe01642038271046a20447c780eb1cea17dc09a817c8117022c46940c18116234c04880d1127213840518c7f01220484068819303760a741c1806300d209c440884cf0b6603040ef40d18376028c14e83830122133c2d9843301a2018c0348271102219a40ef824f0f2630d427a87b081a30e0c05184cf00fe0fec04c8091023e3a342d9807f04be131c26b81bb053a184c104820b23460834068879f08ae117c2498e8507b608ec0929047032a16fc1384125890607741c591f3099213d4417411f814601fc1fd83830b66133c241861301220344428869104060e2a068c483053a184c0e883fd03a6065427a87870183093c61a40ab8146097c4a3408b8156228c05189110116097c03f8091031e251c7c683df185e05dc49440b18f4a171a055c0ab01162442055c07f0122034448840a38122244405580a30116137c0a7807e8147028c46940ab8146234c048891101560a2c0458609114601fc1ab8855098e0a2c02f818f0606024c27c80df07ba04a435e86bb0d4e1c4c0638c8705f902ae051891101561fdc468808b01620c1445040b19222028c468807f0116137c0a780908147250c48880910516028c05880ab1246228c00381d7217e12fc14d80df22963602051c0b11222024408f893900fe250c45180a3093e0712051c0ab0ff2030404e809b0ee2028a060c0ab023e24e4058807f1222228c3fc84cd012204940b5800b096a051424f80c0824b244404880ab023e24e4058807f1146040c06f908f0d6e1af434a89af025a1a9c3cd849f10aa03bc49483f10ede2c74195844100c639542b580ea823f02c409280ab0ca2047c05080e39146029c494828f01c5049626f80910242064c488847100d21bfc3ab86bb0262058c06f8125024e0a2c08188a082631bfc3af86ab012637b208fc4df012204840588193023e04c4049895500fd04c63a989af012213340b4813f0df2228a08fc09108e2135403f40b181560a04177824912721cdc050809100fe30ac33f84030b72087c4a18955219e024c2d28952815724440558939128e02444a192250f322ad445140ab89be022c048847111a6250c4a387f91052228c0a18f73015602c40508d57124613347c48c6d19b605aa07fc4cb01fe05aa08ec1c5102d03be11a8177111d03062668855038a0ecc060824d003d030e42a81c509f10306113861b09b6) (ReplayFast.packedGroup 6 0x1dcc217837d02ee0dfc21a8ef505ea278443a4035a02600343ef81f3006a3172026c4d7190500a6014804c806300dc50d9180805329ec83f8bfa802b057c0ab815b000600c40278029002a099c5fd839d0a8a0a542548c82802b000c0ad815702be00c402780290066153444c8c830006056c0ab815f0062013c014889903a2003412281cf03a6071c019901300a2014c62d85e706ba005428340538092474a028c89902b60e841cd91d300fe033c20085e70a0e0d72014c383005207440e381d3039e09540289013081a014c1d091d300fe100c4e44053801a0f042c98c5d1c1a2db470d87a11a91014601481ab113200cc641402984ce2fec1d383ad073a3bc414a84a91f9e2fec01481d9242d013e001804d0a0200c40af815702b6000c01981d103a6073c01f800d013e013c02882450a9a1f2c44c8059012a2e440de87fb12de15c44b98951031a0fe425f8861164e0ab43ef40518356014444c8b9080a31fec3eb87cf00b21efc0de840d12dd013e01f809f0106074400681cf03a600cc018815f02ae056c00185090aa62a1457090131722013c2068f851d22164c62e8e0d16da386c8398e20809f073c542901315c214542848601009e0144218893b0281014628a85090c0209140e781d303a20df4215812b00a2064c09c846105661c1a028c5150a1218042f8818d00a2118430e818b058a165c40d805308de0a2c73d885280a723fc40d40518a2600cc2318181056e1c1c3ca91f8809f2a1428481d303a2474c024837d0856009a024c1d303a2013c3d8403182ae056c001827d0062013401981d1038e074c0e7803f079e26a404f81930112020c44c80cf00921844772856908a208aa024c8bd0a9a091413e87cb0ff60122026c5b317f500c6001805100a601343fd803080a7027404d815b00061f0c0c9882300a60c3c5fd40538c2215ec04e809b03a2071c0e788bd07fa26a41228a7311560864030405180a2153445e40518b022fec1d383ad1f9a0764014404d82be055c0ad8003006212bc25487d70092320c5fd404980b207440e981cf117a25ec00681bd079e17c42ff8595012a2184809895f0fbe1d940f9803582462db2018c09d02be055c0ad80030062064c26e80350066073c45e80cf06f2216a01ac2671d362fea018c48b006207441c5845917f500c640e901c8053083c02987b0804f04ac075400980fe11542298827107a0eb42d782930802130a001c009000613d4013400980520a8c0ed80350006135c00e807f02b6082410680510fa2002440185e104ae19dc32587810ee6180442a854b080208c2004c00309ae08341048029054601443e8804d02be055c0ed8035003a021c0ad820b040e090401884b3046e015433b83d7001201242f240558ce614e44b185510082203a028c44908aa12bc3c086730ced013601a800309ae0074043815b0416081c0d085b3121e013404e8257172a00c2026c39d0b65009e01481db006a003400e820720fa0b0c01381f909a100a6103801d006a077c001808702b6083412c82510a7e00a43dd863109da19dc4338f810a72036c8f54029810e056c00e825104ea124c12c85e9040e00d40ef800309ae0824105820d0342055c12480090092027c0208aa51d02202c13887e50b4216fc13980288093021c0d0809d19b62e543c487d08013135c04381a100122e1404f8b9500921e0201ac00309ae007403f815b0412082c103820d03c20684049806323e600dc0ee81d902ae057c12490ad009a09d408e84012302032c35186ed00a20964128890f092600d462d83970ed6270c02a82f50c5101560e0862304ed00d620a8fd3077600d2028cec70d150136106820b000647cc20a8209034209240ec81dd006e135c00e807f010e056c10384f509e6013433b823b00a21004038801f083e01d43e8405180fe00d42b38e9c806b00d407a404d82ae021c4338f810ce6015422e8459073603d41498401006b2dbc42182f704220b52001c08702b6082410581a1000647cc01b81dd02ae23740c9812f00f201b4455801f083e00d4025c67b06960c5a01ac07f0802083413a849311ce0af45698e170ba2039470a4003803a021c0ad82090416083401a809f0082012c0c984dd161a07bc3e8845108be1dfc33d804d03b6000c0188250809b01fc2e38401127608c2025c01d040e012c15081de8097021c01a809f00823d8c0ad815f22de06840ed9021079a000c01484a90b3e244c325803110160d72001c1db006a16cc006801d0412082c1068e8d011e1dfc1ec867b000612140fc8ee105ea33aa01ac00d02be055c00e807f010e056c104820b040e068401a81db013a2e5446e81932042466c00f810d01ba04e422586eb014a3f3c024840109fe385201ac207003a077c04382090416068404e88dd22850076043815b0412082c103820d034200cc0e881d3039e00fc04f88dd02ae007425484b3006200d40c99021233e466c66d4035840e08240e78087007e00cc106820b02b607440e9801d096612a401888671226057c0ab809f2112068401a84f109ea3edc0d580871226192c254803303421f5c0da855f06b900d632584b30762153c15387d706ba0ac4095875c803b021c01f81570342237404f800d00fe239c014839707363a343d8801d0802001418c830d00d20bd401a90ad10ba029c42340358efe)) (q (ReplayFast.packedGroup 6 0x202c257814902ca071410380cf0546077a06ec4cd0292059c86385e118b6115412388fa817b052426681e510ce1dfc7da84f508aa316c863400b812e0e8c1d38209041a02f40058058817b431c06d84f50efd002e1d382a90a4638ac27a800b01e201ac0c94097840e0824106820b034201fc26680f3012e016406e83a70b32143474e890f0a4638ac293808d0016016c07382c1113229dc07888611cd615c44b791ef068a071204bc0dd01e61334103820d04160e7c1d383951d3a149c07d8097017a378c60b8cfb175a34da05ec90f03ee02f452c81d91f8a094a07dcbe517422de45e88561173503ce52b8ab703f207dc56f83a71429039e5e38de3182e33ec34f8d3681bb140c00189fe81b713d433d40d9838a064a06ace9d21d1008602c800d037a0254010895e81a720b433f80fc819f1dd48c0406b801201aa066c1930191024639d805880d701ac04840cb8c52300c16c40bd97fa2c8c05d8b9a815f132c079819302d1028e6fb8dfd0b9e37ea048d20d0101023e1cf83a11711020e25a8145015d01d65ef8c2d01762da2036c233004d01ae178867a803318343ff86768013002405b8019041a0024041845f0032068408c8e5f18d9016e00c80090106117c05b820d1cbe38aa00cc019031e023c12440198146020c07d800921f2208c00c867b033a2e2428e85110012020c2d68143099a0ddc7c8817f062900660048083023201ac3ee90f918d9002600c80bd00be103c1f2806d010604640a1809100ea032c0c3805b00121fd40ae82ad00b21e3c10e80fb1cc20042065c05f02fe08643a78081198102f603680a382b61f74047c1a3014501b60418119186e068412487dd003201b41f2840f17b6309c05d809116c901b604184570286006404784dd030e057425c859f03421f74124846108a20f94207806d0cfe074c0e7824f21e6182a048c1d100db16cc28d40198106046408d80d508ae137400c81a30b0e05fc0368c6c811721b433d406d85a21ea40db40198032020c228904308ae118408d811900d61f74011806d0202037c103820d0ce231b403f8f7909ba0b440f2809500b2481c1608e9d10c223842ba881880db01b404840198286022c0c38083031e056c266846108ae114426e867f0cf6200c05e801905a206dc2cf8645101606d441e87fa817b046422b814309ba05b4636819d02122e22045c08302fe161c0d080a28113082c10c851f0036174c874408381da03ec716815b161a082c0418b0d171204247444083833a3a22040c8a90cfd01d61f2840f032901b6036884c80d7068c0d0878f00b2241c035806d855a0aac6a7406b834606843c78059109a241a032cdaf1b56173c6d840618ade036202acc251842173c6114053846a05dc0598219031101461738058809b480c02c404985ce0afa01ac4f71b1a2152014cc9700b1004e7818058801302f412e4003806a0744012800300521f1c004801300fe19fc33b84f50dea214407a805907e2174c16086c30b96256201ac8990012004c00180350dea19da01ac029004a00240098003001a01640de896f07a601fc33f867709be13d4279818f115a001c4a8803501d6114c09587b10736089c3fd80ce806b10042b781fa80530094004801302b6000c0ee81d303b619fc03f867709ea1bd40fa805908020fec0de8e81046625444ab8aa4804b0024009815b0b6619fc1d68aa520fe00940e986b4804b0024009867f02b616cc1d68aa520fe41f401480250f6100a600480130cfe056c2d983ad154a41fc00186770dea016442b807f20fa100401281bd032a01a4430402583a2076412c40098052056c13e801302be055c0018093054610cc2b380490be218c431985f9001200d41ee81ff00fe19ec64b865b00b200943e388cf0d86173c01680950582257c71784250eca1d7c35580cb00c60d3c09185c720422182012c0590cf601fc1ee809303a2071c1228025037a399c04a895f11c212f4232843d223a22b4050806a806b18cc31786310ace10cc44c827d00a200cc0e8803f048a00d402640518ace09f4428807f0cf603d4027c403192e0252004c89920fa0022024c15b0ace10cc15188990052004c0af81570006096401981d103a600fc1698193009e320c024404f8cf61e5430782bd01ee18ea024c1d303a200d407b87a501d500d60e981d1056200d2014c01302be055c0ad800309ae13d4279818f04be01fc15184330ace012412c803303a2074c01f8c830c76117401480ea8093159c03f86310c5e0124004cc830b6600cc00440498ace10cc13e80490066074401f8245009a00a620082b10051013601f80d101d61ec422f8793013622aa024c433054609f442887c7104e03d4467840107e2174c06886c31cda085c10c885b1126217c09582b301160bd40d3846311ae0abc08b8cda806b0124014c06503f5004e00a80130fca000c0ad8157031e00a483e827d17f6120c1518ee51aaa097c0e982450cd21f2c17980e70ca500a600988bd002a1f94001907d17f5004e00a90ad02be055c0ad8003002600a403f8bfb0b6641f408e8401084500a60e881cf03a600cc26b81ab1906103401a8886802700540c784d702be055c0ad8003005200cc0e881cf048a15340268013202600d40278a7b00a20d7402987cf18b5013e03f800d0a9a00fc85684d709be027c5c885e70c02) (ReplayFast.packedGroup 6 0x1ec444c8033033a089c2628855076e3a1407d8027113e00fc05a403b80fe100c00e820b21120834104800d012a010a00ec001000a082c05980190f6201fc00e83ab01861b5c00080c0800b01fc00c8001080200ec0e88005008e082c106908900aa02ec030882e808f01fc028856f0076074400684010032000402988d9034a152402382b1011e10cc160896e80a301fc20080190002019402881d480cb00ec03f84010032000484481ed00c30074060403b80fe100400c800100760724028c003197100ee03f8401000200ec02890e88077000401d822d039601fc2b68401041608340308cf11a5a303c2b08dcc80c3000401d822d03960764184807f0ade10040288209041600041da890f036607dc5fc8ce7199a33f4886826105ea1bca01dc07f080200ac01d820d00fe00640008dbd01c238d201dc07f080200ac000803b00a6038428d405380fe100400080518006032201dc02b040e082410580011a062b145638c1d1bce34ec0fc81f7221a38045e786db0b32243c06d80e51d2e380c6c9826b223500ae00090e910a20eb46818d6d03d636f2012c001019900660ed81d3099a01fc00c800103ba06f401290ad10c200ac061822100a6000c4ac80dd07e20352015c001192500960ee800d003206f401281d3000219fc04a863104e23c3412c80f110c1009603f8019004a00ac2018095004500ae0e980010cd6108c001802a804b074c266807f000204743b984fd0fca1004740815b0cd5006603f8025003206842008061041208cc110852500ca00fc07940198802006413881d301ce01aa00cc03b03a6006201dc40107e2100c00083af0f6a1d0c00180c31359009600081d300760094211403b8002074c030820d1dde00ec28d8003017d00960ee81d300022144874853d004a0c3c3da819b01c6014403e405990aa0a4a021c04300b1002e005805882170aa408540498092016208cc19f00b102561548094822f0b8c02c410d98d20162083c7eb00b1040615483ca81ff294402c40fb855205b2079c5e100b1039e37a805881bb0aa463e40db855206e206ccc9100b1032e4158058818b39fc02c40bd9866016205cd0ab00b102d641f8058815f431c02c40a7855238aa051d0e300b102764078058813740c402c409792660162047cf9500b102367968058810b1e9c02c408396ba016203dc15300b101d679b805880e73cf402c40678db20162032c7d700b101860f3805880bb192402c405b8576016202bc14900b100fe11c8058802f0b7c02c400f85ca0162000c001033a00cc0e381d103a6005c1d0803f074a0e9c001809b0042015c0a4800f0f8a445c33d864918b5015e03f838300b206f444c88ad10fa0214105820d02da207c04180a712b100860d782b4801f135c00b8003074e0e941d0800103a607440e38033033a01fc1ee838302920b8c62d81670c921934127869710fa19dc042800f041a08240658ca8802f015c00080172112082410681d1001a074c0e7807f099a0084203805f215a016c86384f50f06028c032806905ea218202dc059037a016c4564021899a015c000801721120824106820b03a2067415e804306ee02d401080b90fdd015e000801721120824106820b03a200340e2828f008601640108095037a12dc0468143115a25640408761190a40ca021c4cd03a6073c03f8149218e1dfc0b5867b049e0024711807500ca22f431284a0802f00040e8800d033a01fc00b8059037a06a40108143115a010c02b8407215a016e4ac88df10c1015e02c8143115a051c03f8095057a10ec04185cb12e5010e00081d1001a005c02c8021028606f445684b7038a0a3c04a895900ae05ec81982ff0b720b140404021800207440d581a9113201640de84cd006606747c8816b01fe320c06f80f101da2184010892520a63ce44ac804303260af474480c48087071402f81071159008618482b1038a008200bc4cd00020524863816b0086005c0d5824301e203fc03382b7124a0b9415880d8801706740054017833a1524187800b84861f2a000c00b00c20e9c1d1805d002e097c0008073218d000600b8061074e017412f84d70016000428687bf0f3a016c0b1807381b6437a02dc15502b1005e0058061074e00041d190df0cf6005c039814305e2016c0b540738016023c03083a70212437c33d8001002e01cc0c9897c80e7016488480731ec6462400681bd012a22b4470906b12bd01760058061074e017433f90de80d719dc86f405d80c20e9c00590df00c20e9c005805c80c3002c022cb890033000c76a400b80323a340058097222e082410681a1099a01140308081096e0d2c906809d077201ac06f8309032602bc039802080c3133474681a100fe071427a824904be13bc04e8f810ce6115430a86191d0a07a428590ed00f60cbc0308a7c80f7133422a84b9028a0e840b0807b0479027625784b723d61d3a022c4cd00323a340058097222e081c10481a10cf619dc27a8249017a02741dc832f1f22058c1b8808d008a1dc414e827e813b0684104867b049219dc2668e8d041a01fc043809d0372244c28c82a312f2436c52483710c621dac0b040bd8c260dc439f40198016025c88b8209041a06840f384cd017a19ec33b84f5218e0e8406e80190c5e245a06ec1e7012e08341049117017a19dc0d0867b215a13d427780dd0c96))) (q (q (ReplayFast.packedGroup 6 0x2db200dc01b02ee00aa00dc4c70ca200d433b801b0057001400e8019031e22b200dc27110d5006600d8019005602dc504845f022a017c181803d101a0be424680ac8057006400d830300120b1402c805512b1006e00286510cf60064022896508e2435c015875301fa2384764801b00ed00ae7fa8019803200a600288ad003b01944ac4019915a194400c801d0041006600c8651004319ec0288059198d0066002810309b219442638a190042006406f8c790d6e1af44bf86a7015e024c46d401982c60064552895e8043001403484c70206048421084c1061623540a5805b01be28e465b816702c613bc02b80370786033a00ec17701550016002801c803f017407383170105005e02c804b0009004e30780ca801708d401740058016004c0028017006619fc03582c7059e0b340108097003d005e00280130016005c0108029007601c417d805700ba007c05c808b014500a601480f9009100a624580170042183c0208005001640f407882a5003e150c1f48028802f00140058027091e0b3c00f83c9207a00ea002c0050027004c00f90ad002e097c0058303021a00ec01980df050e1ee200bc0210026002c00b86430f1642b401d4017822e007a009d0ad0076004c0058ed30041004e00582cd04be42b401d80331f66368475c400b8056009c01f803b022642b40028013006619fc00b88f5004239640788297001604dc07e80010149005e85680130cfe001404d80670016007c43b8016802742b40028433002640f400f806d045e0082015c02b007e03fc01c800508e2009c274875f0e3206140de8657003e018c0184039805600fc01c80fe8003000449d407b800216fa03cc001013d01de000840e80e73d4c03f4071871a01fa01ac03500fd01be1f6807e80db0004737406b9d9a01fa032c37300fd01862ed807e80b700041b0405980023b8202ac9e100fd014e1c7807e80a300042d9404f8c5601fa025c5ab00fd01260008998808f0fcc03f404587f601fa021c56f00fd010600088208077000443740398002097c4d18f0702ea22da015c033051600ac0138039031e0c0c0a1805f01be002404982c505fa1c4c38a86bb0d4e2b8c86980c68073000401f88b7244a368403a89a2805700ac01f8001081e00cc4ce80391b1e22da01cc07f05162a0c6d0808510ed00ae0008027019200ac01c89a3007600fc4d0800100fe04840c9873705de30ac1458477133a19fc20d8067043e367a01fc00111d900ee000802b0072268c47680330002009c064818f116e368403a4039805600e4000802701922684912818f003d00e6000802b11da000401381210192064c019899d00fe000447a807301420fb46c78996806700044d04031800201fc47689a3133a2a8c39b402b800200ac4768c7f116d00ae0008027019204840b7819304be268c41088ed02ea0462013c07f00020f741fd83f10802100c0158031133a265c4d184c7215a02ac42a823509ee21bc0c78677116e3b4c476829d04e2016407587870866009a018c00100fe0fec4a8402b80fe00041fd895100fe000420183fb133a01fc00083fb08020f7485680ab04be063c45b886f134200ac6d0921f11d900ae03f800108020fc41fd80ef132d009e0008c30804b01e41c94017802e32ba010c0011345007e00088b6803b00044a8401b9ebe036200cc00100820a7c1be854b1ced00460008030801b001c456400b8002268403788b6800b2674000c0050002000c0068109001601c403b826c800300340848005001601c403b81d10002004487480d5041208342a38b5b003201ec04e866b00b6020406b809080330004006800b03a2004406a854721d23ef405340118002001400581d100fe006404480b3001a1434084830f00e201dc0ec80110036174c28f878d0bee17342a38049023e219408040118002001400581d100fe0064044800d021201c403b82091d3a151c08f836f003a13144388010803b0014005800d021201c403c81930071003600581d100fe0064000800d0a3629f45c4820d17c1003600581d1000a01fc00c800100060b840068851041a012c087400d800a000c17080010016074403f801901ea01c403b8403012a00345fd80490cf500360018005001601c403b81a1010e007c07688068017001403f801900021ec4113800b001a0074104820d1d3a0084043800301520b84040810f05d617442e98e1a8043001400080190f62089c00e8e9d0416002c28d831310fd00760058005000200643d88227061201fc0158045075a1e3400d85d30a3d00360058005000200643d8824d044e0c3c03681bf105a2154539867f0959002e002800100321ec41268227004e000c170800b01a601b2005c005004e000c170800100321ec41d5801d033a089c006807f0042413c005809508060092005c05700160232013c001000a00643d8824d113200cc0ce8227004e131442a80eb027a00ec12583b6807706743f78c82804f0074000800500321ec41268899006606741138027061e14342ab83a90b2a00ec16e867f0cf620b430780d105a2004201dc001000a00643d8889900660674113800d00fe100c04a8106804f0074000800500321ec40ce8227001a01fc4a988d90cfe013c33d401d80fe00640008209041a422400e8693004e020401d810e804f0004844801d123e1a4c10480050032) (ReplayFast.packedGroup 5 0x14400b802d002a00040018117118a00240268894800b014400b802d0006004c007801f0d421a944d786bb0fb2006c71480048003000c000800a800700340018051004e01dc01580c88007014400b802d002a015c26b84c710aa000c0b484f909f6059c520803d00f22e44043805d1daa19dc0e881cf03a61d8c12780b080070144001802b09ea0042002c1510009007e46d8004801330bc004401d80a60012003c0070009006e17a800880330a2c004401585820022009c0470009003e04c8004801b002c0bb800d001e19ec008c00500a2012c913400f800a0024006800b02ee0144025809917c600b433f82c1003500360028009001605dc028804b001a00b433d867f0582004a006c00500960054663400b800a011406480510055002600591090052003c00590ad002200042e580090016122c513800d00a200ac8c482a1027603c4085917c8023172c004800b144e003411a91850022044c08880e90542042a008c2350b960024307800b091621a43a8821504e5003e00590ad0012122c006800f12ce22bc00888e3003203c40124019800a002c85680450031002e00e80050012016404c896510c210cc270895f00c601a4866874504e22564184800a803b0024007825f12e50036004800d04be006e307801e801b003c4b94009801a137c00d8009001e19fc05e8972801b00144b780070019006e002896f001a001c00d800d0022238200dc00512de00343748009001e19fc71e8972801b22b4004800f0f2a25ca004c0050012006c26f800d12dd002600d830300120bc40c784c7143219dc03d828880372594002895908721d5439880728023185c002400f8036003c0c690ad004e0044007801d215a1944010867b04e23d6a010c00f003642b40c68570803b194400790ad004e006200dc00f0ca242b4010400f801e2182008c965115a123c470400f800a19440088045001e0066000805100b219ec70a400f802219440078679004600744b78005002201144b2847121ae1d5c35d874d0ea61bec30384bf024200640c9801b11c223fc08288f102523d5c71d826f045100760028011024200640c9804512ca11c486b87570d76003c4b7841711c2006e008896502863dd40a680a100de2562007c0050022259425f880d0ca219ec09080190326050c02280f704e21e8c47088f10c6e003c062401180360064090801d005e13d4002805100b202640088be2805f001400e801b024201440088060803b014400c801d09ea00ae002800300c1007600c818f115a001401587e502ee0072015c019031e22b40028019217e25ba00dc0050032006c03480451c86006c034805100b2)) (q (ReplayFast.packedGroup 1 0x97c07f84331116214c43d800f003a3f24397400580a2005c01680150002000c0098475000a045c004825f00ea230c44a8043003218240274009800a) (ReplayFast.packedGroup 0 0x6000426f90ad002e01440168015000a045c4258007110e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28147 : (runProg 6 (evenMask 217) (s28147,get4 s28147 0) p28147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6387 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h84 h87 h88 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u96 := (R u88 (R u87 (R u84 Z1232 84) 87) 88)
  have u120 := (R u88 (R u87 (R u84 Z1234 84) 87) 88)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4560 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u22 Z1118 22) u24 24),Z6058,(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨(R u8 Z2068 8),Z7091,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2993 u126 126),Z7819,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z5049 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1412,Z6442,Z1412,Z1412⟩,⟨(R u107 Z2273 107),(R Z7326 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3317⟩,⟨⟨Z512,Z5706,Z512,Z512⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6755 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R Z7467 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3581⟩,⟨⟨Z756,(R (R Z5800 u62 62) u126 126),Z756,Z756⟩,⟨Z1939,(R (R Z6923 u16 16) u94 94),Z1939,Z1939⟩,⟨(R u84 Z2669 84),Z7628,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3831⟩⟩,⟨⟨⟨Z35,(R (R Z4642 u62 62) u126 126),Z35,Z35⟩,⟨(R u87 Z1194 87),Z6160,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2155,Z7158,Z2155,Z2155⟩,⟨Z3052,(R Z7851 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z300,Z5265,Z300,Z300⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z6574 u94 94),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 Z2314 109),(R (R Z7365 u16 16) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3392⟩,⟨⟨Z565,(R Z5728 u120 120),Z565,Z565⟩,⟨Z1778,Z6789,Z1778,Z1778⟩,⟨(R u113 Z2519 113),Z7497,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5835 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1982,(R Z6958 u64 64),Z1982,Z1982⟩,⟨(R u113 Z2726 113),(R Z7747 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4728,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1337 90),(R Z6278 u16 16),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2222 43),(R Z7206 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3105⟩,⟨⟨(R u8 Z366 8),(R Z5309 u120 120),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u22 Z1521 22),Z6618,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2334 45),(R (R Z7387 u16 16) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3439⟩,⟨⟨(R u45 Z634 45),(R Z5749 u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1841,(R Z6848 u94 94),Z1841,Z1841⟩,⟨(R u113 Z2551 113),Z7553,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3707⟩,⟨⟨(R u84 Z970 84),(R (R Z5862 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2017,(R Z7004 u94 94),Z2017,Z2017⟩,⟨(R Z2813 u23 23),(R Z7778 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩,(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5019 u62 62) u96 96) u126 126),Z139,Z139⟩,⟨Z1365,(R Z6368 u94 94),Z1365,Z1365⟩,⟨(R u107 Z2240 107),(R Z7297 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3241⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z5670 u62 62) u96 96) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1610,(R Z6700 u64 64),Z1610,Z1610⟩,⟨(R Z2456 u64 64),(R Z7422 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3505⟩,⟨⟨(R u78 Z715 78),(R Z5778 u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1876,Z6871,Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R Z7602 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3765⟩,⟨⟨Z1042,Z5978,Z1042,Z1042⟩,⟨Z2051,Z7031,Z2051,Z2051⟩,⟨(R u49 Z2898 49),(R Z7794 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩,(R (R Z4505 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4574 u96 96) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z6072,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2080,(R Z7128 u94 94),Z2080,Z2080⟩,⟨(R u43 Z3009 43),(R Z7826 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z227 65),Z5055,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1423,Z6518,Z1423,Z1423⟩,⟨(R u107 Z2277 107),(R (R Z7331 u16 16) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3322⟩,⟨⟨(R u43 Z530 43),(R Z5711 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1731,(R (R Z6770 u16 16) u94 94),Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R Z7473 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3609⟩,⟨⟨Z775,(R (R Z5805 u62 62) u126 126),Z775,Z775⟩,⟨Z1959,Z6933,Z1959,Z1959⟩,⟨Z2681,(R Z7700 u94 94),Z2681,Z2681⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4673,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1275 u26 26),Z6202,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2178,Z7163,Z2178,Z2178⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z326 u23 23),(R (R Z5273 u96 96) u120 120),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1466,(R Z6584 u94 94),Z1466,Z1466⟩,⟨(R u109 Z2320 109),(R Z7372 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3397⟩,⟨⟨(R Z588 u16 16),(R (R Z5736 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1782,Z6802,Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R Z7531 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3653⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R Z5841 u62 62) u126 126),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1986,Z6965,Z1986,Z1986⟩,⟨(R u22 Z2747 22),Z7755,(R u22 Z2747 22),(R u22 Z2747 22)⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4928,Z88,Z88⟩,⟨(R u90 Z1347 90),Z6298,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2226 107),(R Z7226 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5654,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1575,Z6638,Z1575,Z1575⟩,⟨(R u109 Z2360 109),(R (R Z7396 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3464⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5755 u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1850,(R Z6852 u94 94),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z7563 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3716⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5866 u62 62) u126 126),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z2022,Z7010,Z2022,Z2022⟩,⟨(R u87 Z2832 87),(R Z7782 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z4220⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5025 u120 120),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1369,(R Z6398 u64 64),Z1369,Z1369⟩,⟨(R u43 Z2245 43),(R Z7303 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3250⟩,⟨⟨(R u78 Z486 78),Z5677,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1614,Z6716,Z1614,Z1614⟩,⟨(R (R Z2460 u16 16) u64 64),Z7449,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3521⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R Z5783 u96 96) u120 120),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1886,(R Z6877 u64 64),Z1886,Z1886⟩,⟨Z2626,Z7608,Z2626,Z2626⟩,Z3793⟩,⟨⟨(R Z1093 u86 86),Z6002,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2055,(R (R Z7059 u16 16) u94 94),Z2055,Z2055⟩,⟨(R u113 Z2928 113),Z7798,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4586 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z6086,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z7140 u94 94),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u107 Z3033 107),(R Z7836 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z244,Z5249,Z244,Z244⟩,⟨(R Z1436 u26 26),Z6542,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 Z2301 45),(R (R Z7353 u16 16) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3326⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1754,(R Z6774 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z7478 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩,⟨⟨(R u78 Z816 78),(R (R Z5816 u62 62) u126 126),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1967,Z6939,Z1967,Z1967⟩,⟨(R u49 Z2699 49),(R Z7711 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4704 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1281 90),Z6218,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2203,(R Z7175 u16 16),Z2203,Z2203⟩,Z3089⟩,⟨⟨(R u87 Z343 87),Z5279,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1477,(R Z6590 u94 94),Z1477,Z1477⟩,⟨(R u109 Z2324 109),(R Z7377 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3413⟩,⟨⟨Z602,(R (R Z5741 u62 62) u126 126),Z602,Z602⟩,⟨(R u107 Z1815 107),Z6812,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R Z7535 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3672⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R (R Z5848 u62 62) u120 120) u126 126),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1990,(R Z6970 u64 64),Z1990,Z1990⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7767 u64 64),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4997,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u90 Z1354 90) u94 94),Z6326,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2230 107),(R Z7261 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3211⟩,⟨⟨(R u1 Z414 1),Z5660,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1582,Z6666,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7410 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3489⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5766 u62 62) u96 96) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1856,Z6856,Z1856,Z1856⟩,⟨Z2574,(R Z7588 u94 94),Z2574,Z2574⟩,Z3756⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5870 u120 120),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2028,(R Z7021 u64 64),Z2028,Z2028⟩,⟨Z2843,(R (R Z7786 u64 64) u94 94),Z2843,Z2843⟩,Z4244⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5035,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1385,Z6418,Z1385,Z1385⟩,⟨(R u43 Z2249 43),(R Z7314 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3262⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5693,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u87 Z1618 87),Z6725,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2479,(R Z7455 u94 94),Z2479,Z2479⟩,Z3533⟩,⟨⟨Z738,(R Z5787 u96 96),Z738,Z738⟩,⟨Z1890,Z6888,Z1890,Z1890⟩,⟨Z2649,Z7614,Z2649,Z2649⟩,Z3818⟩,⟨⟨(R u22 Z1103 22),Z6008,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u8 Z2059 8),(R Z7065 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2946,Z7804,Z2946,Z2946⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4612,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z6118,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7146,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),Z7843,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R Z5258 u96 96),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u90 Z1443 90),Z6558,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2309 45),(R (R Z7361 u16 16) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3351⟩,⟨⟨(R u107 Z556 107),Z5720,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1769,(R Z6784 u94 94),Z1769,Z1769⟩,⟨(R u113 Z2515 113),Z7484,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5826 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1975,Z6943,Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z7736 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4716 u62 62) u120 120) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1287 90),(R Z6266 u16 16),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2212 43),Z7188,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3101⟩,⟨⟨(R Z348 u72 72),(R (R Z5296 u62 62) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1514 u94 94),(R (R Z6600 u64 64) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2328 109),(R Z7383 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3433⟩,⟨⟨Z615,(R (R Z5745 u62 62) u126 126),Z615,Z615⟩,⟨(R u107 Z1828 107),(R Z6830 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z7542,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3680⟩,⟨⟨(R Z962 u23 23),Z5854,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1994,Z6997,Z1994,Z1994⟩,⟨Z2787,(R Z7773 u94 94),Z2787,Z2787⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5010 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z6348 u64 64),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2236 107),(R Z7277 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z5665 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1591,(R Z6688 u64 64),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7417,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3498⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5772 u62 62) u96 96) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1863,Z6865,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z7598 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3761⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z5956,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z2047,Z7025,Z2047,Z2047⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7790 u64 64) u94 94),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4472⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5044,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1408,Z6430,Z1408,Z1408⟩,⟨(R u107 Z2269 107),(R Z7322 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨(R u90 Z501 90),(R (R Z5700 u62 62) u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6739 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2483,(R Z7459 u94 94),Z2483,Z2483⟩,Z3559⟩,⟨⟨(R Z748 u16 16),(R Z5792 u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1924 109),(R Z6900 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,(R Z7622 u64 64),Z2662,Z2662⟩,Z3827⟩,⟨⟨(R u22 Z1113 22),(R Z6026 u64 64),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u8 Z2064 8),Z7076,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u90 Z2976 90),Z7812,(R u90 Z2976 90),(R u90 Z2976 90)⟩,(R (R Z4546 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4566 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u22 Z1119 22) u24 24),Z6062,(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨(R u8 Z2069 8),(R Z7098 u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2999,Z7821,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z221 65),Z5050,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,(R Z6446 u64 64),Z1413,Z1413⟩,⟨(R u107 Z2274 107),(R Z7327 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3318⟩,⟨⟨(R u43 Z519 43),(R (R Z5707 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6758,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z7468,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3585⟩,⟨⟨Z772,Z5802,Z772,Z772⟩,⟨Z1943,(R Z6926 u16 16),Z1943,Z1943⟩,⟨(R u84 Z2670 84),(R Z7629 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4644 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1200 87),Z6178,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2175,Z7159,Z2175,Z2175⟩,⟨Z3061,(R Z7852 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z5266 u62 62) u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z6578 u94 94),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u109 Z2315 109),(R (R Z7366 u16 16) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3393⟩,⟨⟨Z579,(R (R Z5730 u62 62) u126 126),Z579,Z579⟩,⟨Z1779,(R Z6792 u64 64),Z1779,Z1779⟩,⟨(R u113 Z2520 113),(R Z7513 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5837 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1983,Z6961,Z1983,Z1983⟩,⟨Z2731,Z7748,Z2731,Z2731⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4730 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1341 90),(R Z6282 u16 16),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2223 43),Z7210,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z5310 u62 62) u126 126),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R Z6628 u64 64),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u109 Z2356 109),(R Z7388 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5750 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1843,(R Z6849 u94 94),Z1843,Z1843⟩,⟨(R u113 Z2552 113),Z7557,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩,⟨⟨(R u87 Z979 87),(R Z5863 u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2018,(R Z7005 u94 94),Z2018,Z2018⟩,⟨(R u87 Z2828 87),(R Z7779 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4120⟩⟩,⟨⟨⟨Z141,Z5021,Z141,Z141⟩,⟨Z1366,Z6385,Z1366,Z1366⟩,⟨(R u107 Z2241 107),(R (R Z7298 u16 16) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3242⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z5671 u96 96),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1611,(R Z6708 u64 64),Z1611,Z1611⟩,⟨(R Z2457 u16 16),(R Z7435 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3506⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R (R Z5779 u96 96) u120 120),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1879,Z6872,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z7603 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3767⟩,⟨⟨(R Z1068 u23 23),Z5990,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2052,(R Z7033 u64 64),Z2052,Z2052⟩,⟨(R u49 Z2902 49),(R (R Z7795 u64 64) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4506 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4576 u96 96) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z6074,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2086,(R Z7137 u94 94),Z2086,Z2086⟩,⟨(R u43 Z3018 43),Z7827,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5056 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1432,(R Z6530 u64 64),Z1432,Z1432⟩,⟨(R u107 Z2278 107),(R (R Z7344 u16 16) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3323⟩,⟨⟨(R u43 Z531 43),(R Z5712 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1742,(R Z6771 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2507 113),Z7474,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3610⟩,⟨⟨Z776,(R (R Z5809 u62 62) u126 126),Z776,Z776⟩,⟨Z1962,Z6936,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7701 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1276 u26 26),Z6206,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2195,Z7164,Z2195,Z2195⟩,(R Z3077 u64 64)⟩,⟨⟨(R u87 Z340 87),(R Z5274 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1467,(R Z6585 u94 94),Z1467,Z1467⟩,⟨(R u109 Z2321 109),(R Z7373 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3399⟩,⟨⟨(R Z590 u16 16),Z5737,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1784,(R Z6805 u64 64),Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R Z7532 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3654⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5843 u120 120),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1987,Z6966,Z1987,Z1987⟩,⟨(R u22 Z2750 22),(R Z7762 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4935 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1348 90),(R Z6313 u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2227 107),(R Z7258 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5655,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1576,(R Z6650 u64 64),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7402 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3465⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5759 u62 62) u96 96) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1851,(R Z6853 u94 94),Z1851,Z1851⟩,⟨(R u113 Z2556 113),(R Z7579 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3718⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5867,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2023,Z7012,Z2023,Z2023⟩,⟨(R u87 Z2833 87),(R Z7783 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4232⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5026,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1371,Z6406,Z1371,Z1371⟩,⟨(R u43 Z2246 43),(R (R Z7306 u16 16) u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3258⟩,⟨⟨(R u90 Z488 90),(R (R Z5678 u62 62) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u87 Z1615 87),(R Z6722 u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2475,(R Z7452 u64 64),Z2475,Z2475⟩,Z3522⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R (R (R Z5784 u62 62) u96 96) u120 120) u126 126),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1887,Z6878,Z1887,Z1887⟩,⟨Z2628,(R Z7611 u64 64),Z2628,Z2628⟩,Z3794⟩,⟨⟨(R u22 Z1100 22),Z6005,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u8 Z2056 8),(R Z7062 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u113 Z2934 113),Z7799,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4588 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z6094,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z7141 u94 94),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u107 Z3035 107),Z7837,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z247,Z5255,Z247,Z247⟩,⟨(R (R Z1437 u20 20) u26 26),Z6546,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 Z2306 45),(R Z7354 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3328⟩,⟨⟨(R u107 Z548 107),(R Z5716 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1755,(R Z6775 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z7479,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3616⟩,⟨⟨(R (R Z828 u72 72) u96 96),Z5818,(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1969,Z6940,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z7712,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4710 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1283 90),(R Z6230 u64 64),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2204,(R (R Z7179 u16 16) u94 94),Z2204,Z2204⟩,Z3090⟩,⟨⟨Z344,Z5282,Z344,Z344⟩,⟨Z1509,(R Z6592 u94 94),Z1509,Z1509⟩,⟨(R u109 Z2325 109),(R Z7378 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3417⟩,⟨⟨Z612,Z5742,Z612,Z612⟩,⟨(R u107 Z1818 107),Z6813,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R Z7536 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3675⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R Z5850 u62 62) u126 126),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1991,(R Z6983 u94 94),Z1991,Z1991⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z7769 u94 94),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5000 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6328,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2232 107),(R Z7262 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z429,(R (R Z5661 u62 62) u126 126),Z429,Z429⟩,⟨Z1584,(R Z6672 u64 64),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7413,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3493⟩,⟨⟨(R u109 Z664 109),(R Z5768 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1858,Z6857,Z1858,Z1858⟩,⟨Z2575,Z7593,Z2575,Z2575⟩,Z3758⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z5871 u62 62) u120 120) u126 126),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2043,Z7022,Z2043,Z2043⟩,⟨Z2846,(R Z7787 u94 94),Z2846,Z2846⟩,(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5038 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1389,Z6422,Z1389,Z1389⟩,⟨(R u43 Z2250 43),(R Z7316 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3263⟩,⟨⟨(R u78 Z498 78),Z5695,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1621 u96 96),Z6727,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2480,(R Z7456 u94 94),Z2480,Z2480⟩,Z3553⟩,⟨⟨Z741,(R (R (R Z5788 u62 62) u96 96) u126 126),Z741,Z741⟩,⟨(R u45 Z1892 45),(R Z6892 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2650 u20 20),(R Z7617 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3823⟩,⟨⟨(R u22 Z1104 22),Z6010,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2061,(R (R Z7067 u16 16) u64 64),Z2061,Z2061⟩,⟨Z2949,Z7805,Z2949,Z2949⟩,(R Z4538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4614 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1186 87),Z6120,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7151 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7845 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z282 78),Z5259,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u84 Z1447 84),(R Z6566 u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2310 45),(R (R Z7362 u16 16) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3357⟩,⟨⟨(R u107 Z557 107),Z5722,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1770,Z6786,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z7485 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5828 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1976,(R Z6945 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2718 113),(R Z7737 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4718 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1293,(R Z6270 u16 16),Z1293,Z1293⟩,⟨(R u43 Z2213 43),Z7189,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3102⟩,⟨⟨(R u8 Z354 8),(R (R Z5301 u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1515 u94 94),Z6602,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2329,(R Z7384 u16 16),Z2329,Z2329⟩,Z3434⟩,⟨⟨Z616,Z5746,Z616,Z616⟩,⟨Z1833,Z6833,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z7546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3683⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R (R Z5855 u62 62) u126 126),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1995,(R Z7001 u94 94),Z1995,Z1995⟩,⟨Z2795,(R (R Z7775 u64 64) u94 94),Z2795,Z2795⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5013 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,Z6350,Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R Z7286 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3237⟩,⟨⟨(R u65 Z449 65),(R Z5666 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1593 u23 23),Z6690,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7418,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3500⟩,⟨⟨(R u78 Z708 78),(R Z5773 u96 96),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1867,(R Z6868 u64 64),Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R Z7599 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3762⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5962,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z2048,(R Z7026 u64 64),Z2048,Z2048⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7791 u94 94),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5045 u62 62) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1409,Z6434,Z1409,Z1409⟩,⟨(R u107 Z2270 107),(R (R Z7323 u16 16) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5701,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6740,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2484,(R (R Z7460 u64 64) u94 94),Z2484,Z2484⟩,Z3572⟩,⟨⟨(R Z749 u16 16),Z5796,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1925 109),(R Z6908 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2663 84),Z7623,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3828⟩,⟨⟨(R u22 Z1114 22),Z6042,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u8 Z2065 8),Z7078,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2986,(R Z7814 u64 64),Z2986,Z2986⟩,(R (R Z4548 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4568 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u22 Z1121 22) u24 24),(R Z6066 u94 94),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z2076,Z7101,Z2076,Z2076⟩,⟨(R u43 Z3002 43),(R Z7822 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5052 u62 62) u120 120) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1419,(R Z6448 u64 64),Z1419,Z1419⟩,⟨(R u107 Z2275 107),(R Z7328 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3319⟩,⟨⟨(R u43 Z522 43),(R Z5708 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6766 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z7469,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3599⟩,⟨⟨Z773,(R Z5803 u120 120),Z773,Z773⟩,⟨Z1955,(R Z6928 u16 16),Z1955,Z1955⟩,⟨(R u84 Z2674 84),(R Z7632 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4666 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z6182,Z1254,Z1254⟩,⟨Z2176,Z7160,Z2176,Z2176⟩,Z3067⟩,⟨⟨(R u8 Z305 8),Z5267,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1455 90),(R Z6580 u94 94),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2316 109),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3394⟩,⟨⟨(R Z586 u16 16),Z5732,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1780,(R Z6797 u94 94),Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R Z7522 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩,⟨⟨Z883,(R Z5839 u120 120),Z883,Z883⟩,⟨Z1984,(R Z6962 u94 94),Z1984,Z1984⟩,⟨Z2734,Z7750,Z2734,Z2734⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4732 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1342 90),(R (R Z6290 u16 16) u64 64),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2224 43),Z7211,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5312 u62 62) u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1572,Z6630,Z1572,Z1572⟩,⟨(R u109 Z2357 109),(R (R Z7391 u16 16) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5751,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1847,(R Z6850 u94 94),Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z7560 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3712⟩,⟨⟨(R u87 Z980 87),(R (R (R Z5864 u62 62) u120 120) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2020,(R Z7006 u94 94),Z2020,Z2020⟩,⟨(R u87 Z2829 87),(R Z7780 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z4206⟩⟩,⟨⟨⟨(R u8 Z152 8),Z5022,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1367,Z6386,Z1367,Z1367⟩,⟨(R u43 Z2243 43),(R Z7299 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3246⟩,⟨⟨(R Z483 u26 26),Z5674,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u87 Z1612 87),(R Z6710 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7444 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3517⟩,⟨⟨(R u78 Z719 78),(R (R (R Z5781 u62 62) u96 96) u126 126),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1884,(R Z6873 u64 64),Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3773⟩,⟨⟨(R u87 Z1082 87),(R Z5994 u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u8 Z2053 8),(R Z7035 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u113 Z2921 113),(R (R Z7796 u64 64) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4507 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z6078,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z7138 u94 94),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u107 Z3028 107),(R Z7829 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z237 65),Z5247,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z6534 u94 94),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2299 45),(R Z7345 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3324⟩,⟨⟨(R u107 Z542 107),(R (R Z5713 u96 96) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1744,(R Z6772 u16 16),Z1744,Z1744⟩,⟨(R u113 Z2508 113),Z7475,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩,⟨⟨(R u78 Z804 78),(R (R (R Z5812 u62 62) u120 120) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1965,(R Z6937 u94 94),Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R (R Z7704 u64 64) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4676,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1278 u26 26),Z6210,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2201,(R Z7166 u64 64),Z2201,Z2201⟩,(R Z3078 u64 64)⟩,⟨⟨Z341,(R (R (R Z5275 u62 62) u96 96) u126 126),Z341,Z341⟩,⟨Z1468,(R Z6586 u94 94),Z1468,Z1468⟩,⟨(R u109 Z2322 109),(R Z7374 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3401⟩,⟨⟨(R Z591 u16 16),Z5738,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6809 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z7533 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3656⟩,⟨⟨(R u90 Z929 90),(R (R Z5845 u62 62) u126 126),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1988,Z6967,Z1988,Z1988⟩,⟨(R (R Z2781 u120 120) u126 126),Z7763,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4936,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1349 90),(R Z6314 u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2228 107),(R Z7259 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z406,Z5657,Z406,Z406⟩,⟨Z1578,Z6654,Z1578,Z1578⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7405,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3467⟩,⟨⟨(R u109 Z659 109),(R Z5760 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1852,(R Z6854 u94 94),Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z7584,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5868 u62 62) u126 126),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2025,(R Z7015 u64 64),Z2025,Z2025⟩,⟨(R Z2834 u120 120),(R Z7784 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z4236⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5027 u62 62) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1383,Z6410,Z1383,Z1383⟩,⟨(R u43 Z2247 43),(R Z7307 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3260⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5685 u62 62) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u87 Z1616 87),Z6723,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2477,(R Z7453 u94 94),Z2477,Z2477⟩,Z3528⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R Z5785 u96 96) u120 120),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1888,(R Z6880 u64 64),Z1888,Z1888⟩,⟨Z2640,Z7612,Z2640,Z2640⟩,Z3799⟩,⟨⟨(R u22 Z1101 22),Z6006,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2057,(R Z7063 u16 16),Z2057,Z2057⟩,⟨(R u113 Z2937 113),(R Z7802 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4601,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z6098 u64 64),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7142 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3037 107),(R Z7839 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),(R (R Z5256 u62 62) u126 126),(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6550,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 Z2307 45),(R Z7357 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3333⟩,⟨⟨(R u107 Z551 107),Z5718,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1756,(R (R Z6778 u16 16) u64 64),Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z7482 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5819 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1972,Z6941,Z1972,Z1972⟩,⟨(R u113 Z2712 113),(R Z7734 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4712 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1284 90),(R Z6242 u16 16),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2205,(R Z7184 u16 16),Z2205,Z2205⟩,Z3099⟩,⟨⟨(R u87 Z345 87),(R (R Z5283 u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1510,(R Z6594 u94 94),Z1510,Z1510⟩,⟨(R u109 Z2326 109),(R Z7379 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3418⟩,⟨⟨Z613,(R Z5743 u120 120),Z613,Z613⟩,⟨(R u107 Z1819 107),Z6814,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R Z7537 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3677⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5851,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1992,(R Z6992 u94 94),Z1992,Z1992⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7771 u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5003,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z6334,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z7264 u64 64) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z434 65),Z5662,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1585,Z6674,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7414 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3495⟩,⟨⟨(R u78 Z698 78),(R (R Z5770 u96 96) u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1859,Z6858,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z7596 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩,⟨⟨(R u84 Z1030 84),(R (R Z5872 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2044,Z7023,Z2044,Z2044⟩,⟨Z2852,(R Z7788 u94 94),Z2852,Z2852⟩,(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨Z182,(R (R Z5040 u62 62) u126 126),Z182,Z182⟩,⟨Z1390,Z6426,Z1390,Z1390⟩,⟨(R u43 Z2251 43),(R (R Z7319 u16 16) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3296⟩,⟨⟨(R u90 Z499 90),(R (R Z5696 u62 62) u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1626,(R Z6730 u64 64),Z1626,Z1626⟩,⟨Z2481,(R Z7457 u94 94),Z2481,Z2481⟩,Z3555⟩,⟨⟨(R Z746 u16 16),Z5789,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u45 Z1898 45),Z6893,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2651 u20 20),Z7618,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3825⟩,⟨⟨(R u22 Z1105 22),Z6014,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u8 Z2062 8),Z7069,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7807 u64 64),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩,(R Z4540 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4616 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1187 87),(R Z6134 u94 94),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7152,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7848 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z291 78),Z5262,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1448 84),(R Z6568 u64 64),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2311 45),(R (R Z7363 u16 16) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3359⟩,⟨⟨(R u107 Z558 107),(R (R Z5723 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1772,Z6787,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R Z7487 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5830 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1979,(R Z6950 u94 94),Z1979,Z1979⟩,⟨(R u113 Z2719 113),(R Z7738 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4720 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1306,(R Z6272 u16 16),Z1306,Z1306⟩,⟨(R u43 Z2214 43),(R Z7193 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3103⟩,⟨⟨(R u8 Z357 8),(R Z5307 u120 120),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1516 u94 94),Z6610,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2330 45),(R Z7385 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3436⟩,⟨⟨Z617,(R Z5747 u120 120),Z617,Z617⟩,⟨Z1837,(R Z6839 u94 94),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z7548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R (R (R Z5858 u62 62) u120 120) u126 126),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1996,(R Z7002 u94 94),Z1996,Z1996⟩,⟨(R Z2809 u23 23),(R Z7776 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5014 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1361,Z6362,Z1361,Z1361⟩,⟨(R u107 Z2238 107),(R Z7289 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3238⟩,⟨⟨Z455,(R (R Z5668 u96 96) u120 120),Z455,Z455⟩,⟨(R Z1594 u23 23),Z6694,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7419,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3501⟩,⟨⟨(R u78 Z710 78),(R (R Z5775 u96 96) u120 120),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1870,Z6869,Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R Z7600 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z5966 u16 16),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2049,Z7027,Z2049,Z2049⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7792 u94 94),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R Z4500 u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5047 u120 120),Z194,Z194⟩,⟨Z1410,Z6438,Z1410,Z1410⟩,⟨(R u107 Z2271 107),(R Z7324 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R u78 Z503 78),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6742,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2485,Z7462,Z2485,Z2485⟩,Z3575⟩,⟨⟨Z750,(R Z5798 u120 120),Z750,Z750⟩,⟨(R u109 Z1930 109),(R Z6917 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2664 84),(R Z7626 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3829⟩,⟨⟨(R u22 Z1115 22),Z6046,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2066,(R Z7081 u64 64),Z2066,Z2066⟩,⟨(R u90 Z2987 90),(R Z7816 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩,Z4552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4572 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z6070,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2077,Z7103,Z2077,Z2077⟩,⟨(R u43 Z3005 43),Z7823,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5054 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1420,(R Z6498 u94 94),Z1420,Z1420⟩,⟨(R u107 Z2276 107),(R Z7330 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3320⟩,⟨⟨(R u43 Z525 43),(R Z5710 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6769 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z7470,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3601⟩,⟨⟨Z774,Z5804,Z774,Z774⟩,⟨Z1956,(R (R Z6931 u16 16) u64 64),Z1956,Z1956⟩,⟨(R Z2675 u120 120),(R Z7698 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4668 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1273,(R Z6198 u94 94),Z1273,Z1273⟩,⟨Z2177,(R Z7162 u64 64),Z2177,Z2177⟩,(R Z3073 u64 64)⟩,⟨⟨(R u8 Z309 8),(R Z5270 u96 96),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u84 Z1459 84),(R Z6582 u94 94),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 Z2317 109),(R Z7371 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3395⟩,⟨⟨(R Z587 u16 16),Z5735,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1781,Z6800,Z1781,Z1781⟩,⟨Z2522,Z7527,Z2522,Z2522⟩,Z3649⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5840,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1985,Z6963,Z1985,Z1985⟩,⟨(R u22 Z2738 22),Z7754,(R u22 Z2738 22),(R u22 Z2738 22)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4927 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1343 90),(R (R Z6292 u16 16) u64 64),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2225 43),(R Z7218 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z5653 u96 96),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1573,Z6632,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7394 u16 16) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3463⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5752 u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1849,(R Z6851 u94 94),Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z7561,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3713⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5865 u120 120),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2021,(R (R Z7008 u64 64) u94 94),Z2021,Z2021⟩,⟨(R u87 Z2831 87),(R (R Z7781 u64 64) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4208⟩⟩,⟨⟨⟨(R u8 Z154 8),Z5023,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1368,Z6387,Z1368,Z1368⟩,⟨(R u43 Z2244 43),(R Z7301 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3248⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5675,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u87 Z1613 87),(R Z6712 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7447,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3519⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z5782 u96 96),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1885,Z6874,Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z7607,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3774⟩,⟨⟨(R u87 Z1083 87),Z5998,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2054,(R Z7053 u16 16),Z2054,Z2054⟩,⟨(R u113 Z2924 113),Z7797,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R Z4508 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4584 u62 62) u96 96) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z6082,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z7139 u94 94),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u107 Z3031 107),Z7833,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z239 65),(R Z5248 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1435 u20 20) u26 26),Z6538,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2300 45),(R Z7347 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3325⟩,⟨⟨(R u107 Z545 107),(R Z5714 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1749,(R Z6773 u16 16),Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z7476,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩,⟨⟨(R u78 Z807 78),(R (R Z5814 u62 62) u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1966,Z6938,Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z7708,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4688 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1279 u26 26),Z6214,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2202,(R Z7171 u64 64),Z2202,Z2202⟩,Z3079⟩,⟨⟨(R u87 Z342 87),(R Z5276 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1471,(R Z6587 u94 94),Z1471,Z1471⟩,⟨(R u109 Z2323 109),(R (R Z7376 u16 16) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3412⟩,⟨⟨Z596,Z5740,Z596,Z596⟩,⟨Z1807,Z6811,Z1807,Z1807⟩,⟨(R u49 Z2526 49),(R Z7534 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3671⟩,⟨⟨Z936,(R Z5847 u120 120),Z936,Z936⟩,⟨Z1989,Z6968,Z1989,Z1989⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z7765 u64 64),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4993,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1353 90),(R Z6315 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2229 107),(R Z7260 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u1 Z408 1),Z5658,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1579,Z6658,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7407,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3488⟩,⟨⟨(R u109 Z660 109),(R Z5763 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1853,(R (R Z6855 u64 64) u94 94),Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R Z7587 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z5869 u62 62) u120 120) u126 126),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z2026,Z7016,Z2026,Z2026⟩,⟨Z2841,(R Z7785 u94 94),Z2841,Z2841⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨Z176,(R (R Z5034 u62 62) u126 126),Z176,Z176⟩,⟨Z1384,(R Z6414 u94 94),Z1384,Z1384⟩,⟨(R u43 Z2248 43),(R (R Z7311 u16 16) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3261⟩,⟨⟨(R u78 Z496 78),(R (R Z5691 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1617,Z6724,Z1617,Z1617⟩,⟨Z2478,(R Z7454 u94 94),Z2478,Z2478⟩,Z3530⟩,⟨⟨Z724,(R (R (R Z5786 u62 62) u96 96) u126 126),Z724,Z724⟩,⟨Z1889,Z6886,Z1889,Z1889⟩,⟨Z2645,Z7613,Z2645,Z2645⟩,Z3800⟩,⟨⟨(R u22 Z1102 22),Z6007,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u8 Z2058 8),(R Z7064 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2942,Z7803,Z2942,Z2942⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4603,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z6106 u16 16),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7144 u64 64) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3041 107),(R Z7841 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u22 (R u8 Z259 8) 22),Z5257,(R u22 (R u8 Z259 8) 22),(R u22 (R u8 Z259 8) 22)⟩,⟨(R u90 Z1442 90),Z6554,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2308 45),(R Z7358 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3339⟩,⟨⟨(R u107 Z554 107),Z5719,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1768,Z6780,Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z7483,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5821 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1973,Z6942,Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z7735 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4714 u62 62) u120 120) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1286 90),(R (R Z6258 u16 16) u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2206,(R (R Z7187 u16 16) u64 64),Z2206,Z2206⟩,Z3100⟩,⟨⟨(R u87 Z346 87),(R (R Z5290 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1513 u94 94),(R (R Z6598 u64 64) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z7382 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3432⟩,⟨⟨Z614,Z5744,Z614,Z614⟩,⟨(R u107 Z1827 107),(R Z6817 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R (R Z7538 u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3679⟩,⟨⟨(R Z960 u20 20),(R (R Z5852 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1993,Z6995,Z1993,Z1993⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z7772 u94 94),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,(R Z4084 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5007,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z6346 u64 64),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2234 107),Z7274,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z5663 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1588,(R Z6686 u64 64),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7415,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3496⟩,⟨⟨(R u78 Z699 78),(R Z5771 u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1862,Z6863,Z1862,Z1862⟩,⟨(R u49 Z2578 49),(R Z7597 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3760⟩,⟨⟨(R u84 Z1031 84),Z5954,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2046,Z7024,Z2046,Z2046⟩,⟨(R Z2863 u24 24),(R Z7789 u94 94),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z4252⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5042,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1407,Z6428,Z1407,Z1407⟩,⟨(R u43 Z2252 43),(R Z7321 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨⟨Z500,Z5699,Z500,Z500⟩,⟨(R (R Z1647 u24 24) u64 64),Z6735,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨Z2482,(R Z7458 u94 94),Z2482,Z2482⟩,Z3557⟩,⟨⟨(R Z747 u16 16),Z5791,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1918 109),Z6897,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u20 20),Z7619,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3826⟩,⟨⟨(R u22 Z1112 22),Z6018,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2063,(R Z7073 u94 94),Z2063,Z2063⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7811 u64 64),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1190 87),Z6154,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7154,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3047,(R Z7850 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5264 u120 120),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1449,(R Z6570 u94 94),Z1449,Z1449⟩,⟨(R u45 Z2312 45),(R (R Z7364 u16 16) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3388⟩,⟨⟨Z559,Z5725,Z559,Z559⟩,⟨Z1775,Z6788,Z1775,Z1775⟩,⟨(R u113 Z2518 113),(R Z7492 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5833 u62 62) u120 120) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1981,Z6953,Z1981,Z1981⟩,⟨(R u113 Z2725 113),(R (R Z7740 u64 64) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4724 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1336 90),(R Z6274 u16 16),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2216 43),Z7198,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3104⟩,⟨⟨(R u8 Z360 8),(R (R (R Z5308 u62 62) u120 120) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1517 u94 94),Z6614,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2331 45),(R Z7386 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3437⟩,⟨⟨Z618,(R (R (R Z5748 u62 62) u120 120) u126 126),Z618,Z618⟩,⟨Z1840,Z6842,Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R Z7551 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3688⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R Z5860 u62 62) u126 126),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z2006,(R Z7003 u94 94),Z2006,Z2006⟩,⟨(R Z2810 u23 23),(R Z7777 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5018 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,(R Z6366 u94 94),Z1362,Z1362⟩,⟨(R u107 Z2239 107),(R Z7294 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3239⟩,⟨⟨Z459,(R Z5669 u96 96),Z459,Z459⟩,⟨(R u87 Z1609 87),(R Z6698 u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2435,Z7420,Z2435,Z2435⟩,Z3503⟩,⟨⟨(R u78 Z712 78),(R (R (R Z5777 u62 62) u96 96) u126 126),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1875,Z6870,Z1875,Z1875⟩,⟨(R u113 Z2604 113),(R Z7601 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3764⟩,⟨⟨(R u84 Z1039 84),Z5974,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2050,(R Z7030 u64 64),Z2050,Z2050⟩,⟨Z2893,(R (R Z7793 u64 64) u94 94),Z2893,Z2893⟩,Z4504⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5048,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1411,Z6440,Z1411,Z1411⟩,⟨(R u107 Z2272 107),(R Z7325 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5705 u62 62) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6744,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z7464,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3578⟩,⟨⟨Z755,Z5799,Z755,Z755⟩,⟨(R u109 Z1931 109),(R Z6919 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2668,Z7627,Z2668,Z2668⟩,Z3830⟩,⟨⟨(R (R u22 Z1116 22) u24 24),Z6050,(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨(R u8 Z2067 8),(R Z7086 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u90 Z2988 90),Z7818,(R u90 Z2988 90),(R u90 Z2988 90)⟩,(R Z4556 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28147 ok28147)
