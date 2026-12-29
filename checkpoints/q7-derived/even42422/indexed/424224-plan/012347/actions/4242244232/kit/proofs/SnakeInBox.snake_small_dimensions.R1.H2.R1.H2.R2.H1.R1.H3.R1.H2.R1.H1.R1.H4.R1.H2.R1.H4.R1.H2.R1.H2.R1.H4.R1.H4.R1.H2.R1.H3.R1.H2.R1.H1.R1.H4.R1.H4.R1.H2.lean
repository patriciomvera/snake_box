import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25529 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 26213914654) (lf 3589) (lf 3589)) (node (lf 15690632610948) (lf 7895888303269912) (lf 15690632610948) (lf 15690632610948)) (node (lf 59089553) (lf 17070915889210) (lf 59089553) (lf 59089553)) (node (lf 33484296408) (lf 25543343160) (lf 33484296408) (lf 33484296408))) (node (node (lf 4758337233298133508) (lf 51157056) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 50160295) (lf 30089975836) (lf 50160295) (lf 50160295)) (node (lf 47699) (lf 15352396292104) (lf 47699) (lf 47699)) (lf 217375)) (node (node (lf 9575649051678728) (lf 10877021469712) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8739122729) (lf 8952244912832542) (lf 8739122729) (lf 8739122729)) (node (lf 28625477) (lf 21510516744) (lf 28625477) (lf 28625477)) (lf 211285)) (node (node (lf 7656975893) (lf 11565283686424) (lf 7656975893) (lf 7656975893)) (node (lf 9816541705) (lf 17069305270316) (lf 9816541705) (lf 9816541705)) (node (lf 66969295) (lf 11291506264078) (lf 66969295) (lf 66969295)) (lf 13770105589776))) (node (node (node (lf 99979) (lf 13770111881256) (lf 99979) (lf 99979)) (node (lf 7663276583) (lf 22560133148) (lf 7663276583) (lf 7663276583)) (node (lf 8600134121530516) (lf 14596199980096) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33349183) (lf 6696735035905060) (lf 33349183) (lf 33349183))) (node (node (lf 7048439726935172) (lf 28505319500) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16380783056038) (lf 8948396622106654) (lf 16380783056038) (lf 16380783056038)) (node (lf 128715) (lf 29967806478) (lf 128715) (lf 128715)) (lf 203051)) (node (node (lf 23798817417) (lf 19344152592) (lf 23798817417) (lf 23798817417)) (node (lf 8740697655) (lf 22565385256) (lf 8740697655) (lf 8740697655)) (node (lf 29150791) (lf 8177086256685064) (lf 29150791) (lf 29150791)) (lf 213345)) (node (node (lf 8141339) (lf 11565284741144) (lf 8141339) (lf 8141339)) (node (lf 8177095005538440) (lf 17488066179116) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31736307888) (lf 16239310198804) (lf 31736307888) (lf 31736307888)) (lf 13424765463576))) (node (node (node (lf 39129733) (lf 30115938348) (lf 39129733) (lf 39129733)) (node (lf 22726658697) (lf 33317476380) (lf 22726658697) (lf 22726658697)) (node (lf 126681) (lf 8740319682144328) (lf 126681) (lf 126681)) (node (lf 205711) (lf 16240641863722) (lf 205711) (lf 205711))) (node (node (lf 6047408653) (lf 17072546181216) (lf 6047408653) (lf 6047408653)) (node (lf 91699) (lf 7893827524258846) (lf 91699) (lf 91699)) (node (lf 48671) (lf 15347303339044) (lf 48671) (lf 48671)) (lf 205113)) (node (node (lf 3898878483) (lf 19344159760) (lf 3898878483) (lf 3898878483)) (node (lf 17071673) (lf 7895890450753576) (lf 17071673) (lf 17071673)) (node (lf 65393381) (lf 14315162738700) (lf 65393381) (lf 65393381)) (lf 207213)) (node (node (lf 10069198377858070) (lf 17062862805016) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 5984585725245949964) (lf 7895067696074806) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 65399509) (lf 16239850215460) (lf 65399509) (lf 65399509)) (lf 17068642594840))) (node (node (node (lf 52252295) (lf 17479217511478) (lf 52252295) (lf 52252295)) (node (lf 10492234942923786) (lf 34124362780) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 25473609) (lf 8951426721556558) (lf 25473609) (lf 25473609)) (lf 206101)) (node (node (lf 21378702987) (lf 8947295231422480) (lf 21378702987) (lf 21378702987)) (node (lf 32795871380) (lf 17063668121630) (lf 32795871380) (lf 32795871380)) (node (lf 54887) (lf 11013942417416) (lf 54887) (lf 54887)) (lf 209221)) (node (node (lf 14588969297028) (lf 8739487532224528) (lf 14588969297028) (lf 14588969297028)) (node (lf 5840189336398889988) (lf 19952684) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8812479994762410) (lf 6697144131543052) (lf 8812479994762410) (lf 8812479994762410)) (lf 210303)) (node (node (lf 30107054224) (lf 20421050392) (lf 30107054224) (lf 30107054224)) (node (lf 13040393801) (lf 26862452794) (lf 13040393801) (lf 13040393801)) (node (lf 66973367) (lf 14316510158890) (lf 66973367) (lf 66973367)) (lf 28496930844)))) (node (node (node (node (lf 9735) (lf 15419376713758) (lf 9735) (lf 9735)) (node (lf 10351220159693830) (lf 8952244107526168) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 42515) (lf 17488066179130) (lf 42515) (lf 42515)) (node (lf 130811) (lf 32791128120) (lf 130811) (lf 130811))) (node (node (lf 27017941639) (lf 30107549760) (lf 27017941639) (lf 27017941639)) (node (lf 62750385) (lf 17070110579740) (lf 62750385) (lf 62750385)) (node (lf 42571) (lf 29972568076) (lf 42571) (lf 42571)) (lf 199973)) (node (node (lf 19499129481) (lf 7469963909544976) (lf 19499129481) (lf 19499129481)) (node (lf 16255315481) (lf 13766462822440) (lf 16255315481) (lf 16255315481)) (node (lf 26511909) (lf 7329637663262728) (lf 26511909) (lf 26511909)) (lf 221525)) (node (node (lf 9857674860046344) (lf 13764315330584) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 14112033289) (lf 30089975852) (lf 14112033289) (lf 14112033289)) (node (lf 62773969) (lf 21512089614) (lf 62773969) (lf 62773969)) (lf 14594739316752))) (node (node (node (lf 68101) (lf 17477338463272) (lf 68101) (lf 68101)) (node (lf 14103629321) (lf 13766462820380) (lf 14103629321) (lf 14103629321)) (node (lf 45639) (lf 15421642156096) (lf 45639) (lf 45639)) (node (lf 17557083503806) (lf 8315628480913444) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 11278859) (lf 14596229081166) (lf 11278859) (lf 11278859)) (node (lf 90673) (lf 21226346526) (lf 90673) (lf 90673)) (node (lf 25475669) (lf 29973626916) (lf 25475669) (lf 25475669)) (lf 201009)) (node (node (lf 6203464102779016) (lf 14587878463504) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 17062723127) (lf 14178781265960) (lf 17062723127) (lf 17062723127)) (node (lf 61197991) (lf 11015017211916) (lf 61197991) (lf 61197991)) (lf 220075)) (node (node (lf 15482395) (lf 7470652178059288) (lf 15482395) (lf 15482395)) (node (lf 104011) (lf 15417615610934) (lf 104011) (lf 104011)) (node (lf 125557) (lf 12114506833940) (lf 125557) (lf 125557)) (lf 20418691096))) (node (node (node (lf 43326085) (lf 34142485548) (lf 43326085) (lf 43326085)) (node (lf 31317118601) (lf 13768341875740) (lf 31317118601) (lf 31317118601)) (node (lf 108183) (lf 8953899817431112) (lf 108183) (lf 108183)) (node (lf 209815) (lf 15966568214576) (lf 209815) (lf 209815))) (node (node (lf 19364385924) (lf 17484863044704) (lf 19364385924) (lf 19364385924)) (node (lf 10774259677545490) (lf 13765120652318) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 114335) (lf 15972892200996) (lf 114335) (lf 114335)) (lf 220475)) (node (node (lf 11416121877) (lf 17061789070352) (lf 11416121877) (lf 11416121877)) (node (lf 99907) (lf 8952246255009832) (lf 99907) (lf 99907)) (node (lf 65393321) (lf 5992632050796556) (lf 65393321) (lf 65393321)) (lf 205711)) (node (node (lf 25677872795) (lf 7049401782529048) (lf 25677872795) (lf 25677872795)) (node (lf 6020685853485732934) (lf 15417615620150) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 126583) (lf 12116950016038) (lf 126583) (lf 126583)) (lf 42752028))) (node (node (node (lf 9804452359) (lf 26894700602) (lf 9804452359) (lf 9804452359)) (node (lf 14642600491) (lf 28476211228) (lf 14642600491) (lf 14642600491)) (node (lf 23368217) (lf 8952252160589908) (lf 23368217) (lf 23368217)) (lf 214297)) (node (node (lf 54338191) (lf 12526286288912) (lf 54338191) (lf 54338191)) (node (lf 15986880051) (lf 8950595645378590) (lf 15986880051) (lf 15986880051)) (node (lf 118501) (lf 7327988395808776) (lf 118501) (lf 118501)) (lf 214345)) (node (node (lf 14430743) (lf 15412515346448) (lf 14430743) (lf 14430743)) (node (lf 14595424355460) (lf 34124362796) (lf 14595424355460) (lf 14595424355460)) (node (lf 121579) (lf 13487825776652) (lf 121579) (lf 121579)) (lf 51150883)) (node (node (lf 26147) (lf 17062862815256) (lf 26147) (lf 26147)) (node (lf 10891858449) (lf 30089969722) (lf 10891858449) (lf 10891858449)) (node (lf 31780469) (lf 12255731147824) (lf 31780469) (lf 31780469)) (lf 33317471772)))) (node (node (node (node (lf 71301) (lf 17068644167710) (lf 71301) (lf 71301)) (node (lf 44387975) (lf 21223193628) (lf 44387975) (lf 44387975)) (node (lf 109141) (lf 15420031537216) (lf 109141) (lf 109141)) (node (lf 66975467) (lf 16244145182788) (lf 66975467) (lf 66975467))) (node (node (lf 27017941637) (lf 26894702664) (lf 27017941637) (lf 27017941637)) (node (lf 62740135) (lf 17483234322460) (lf 62740135) (lf 62740135)) (node (lf 63003) (lf 29967282188) (lf 63003) (lf 63003)) (lf 197927)) (node (node (lf 28089589385) (lf 11564210999312) (lf 28089589385) (lf 28089589385)) (node (lf 16255308313) (lf 15415736555560) (lf 16255308313) (lf 16255308313)) (node (lf 64346853) (lf 7330462296989704) (lf 64346853) (lf 64346853)) (lf 217431)) (node (node (lf 21649238665) (lf 15413589063704) (lf 21649238665) (lf 21649238665)) (node (lf 5912387942937561096) (lf 15420836846636) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 62247633) (lf 11428946791444) (lf 62247633) (lf 62247633)) (lf 17061789074960))) (node (node (node (lf 18092549) (lf 51150892) (lf 18092549) (lf 18092549)) (node (lf 7661177353) (lf 17477328719900) (lf 7661177353) (lf 7661177353)) (node (lf 42519) (lf 17484844941376) (lf 42519) (lf 42519)) (node (lf 33342017) (lf 16239836557348) (lf 33342017) (lf 33342017))) (node (node (lf 44898955) (lf 17482447125582) (lf 44898955) (lf 44898955)) (node (lf 8737018385) (lf 17063668111390) (lf 8737018385) (lf 8737018385)) (node (lf 24422941) (lf 41985592) (lf 24422941) (lf 24422941)) (lf 202035)) (node (node (lf 7330465535302792) (lf 12526287350800) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 17062196767) (lf 17477328732200) (lf 17062196767) (lf 17062196767)) (node (lf 16267907625) (lf 11291505739788) (lf 16267907625) (lf 16267907625)) (lf 207203)) (node (node (lf 19520230533132) (lf 12527360038936) (lf 19520230533132) (lf 19520230533132)) (node (lf 54367883) (lf 24447582262) (lf 54367883) (lf 54367883)) (node (lf 25579378755668) (lf 11704364717092) (lf 25579378755668) (lf 25579378755668)) (lf 26212341784))) (node (node (node (lf 51726981) (lf 13770115551286) (lf 51726981) (lf 51726981)) (node (lf 12117354301576) (lf 15417615608860) (lf 12117354301576) (lf 12117354301576)) (node (lf 102039) (lf 15421642156108) (lf 102039) (lf 102039)) (node (lf 208137) (lf 8316592164207664) (lf 208137) (lf 208137))) (node (node (lf 37033092) (lf 10464699363344) (lf 37033092) (lf 37033092)) (node (lf 91797) (lf 15414394385438) (lf 91797) (lf 91797)) (node (lf 30255981217) (lf 29975146538) (lf 30255981217) (lf 30255981217)) (lf 215361)) (node (node (lf 9716662896174084) (lf 14175560040464) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 102083) (lf 24447577132) (lf 102083) (lf 102083)) (node (lf 29153899) (lf 6907425731921932) (lf 29153899) (lf 29153899)) (lf 205173)) (node (node (lf 7824008685366414) (lf 8738251655375896) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8389164252632262) (lf 7895480012938294) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 33353271) (lf 14315973287974) (lf 33353271) (lf 33353271)) (lf 51147804))) (node (node (node (lf 9804456457) (lf 30107549754) (lf 9804456457) (lf 9804456457)) (node (lf 6588484109) (lf 26863505436) (lf 6588484109) (lf 6588484109)) (node (lf 65385173) (lf 29972566024) (lf 65385173) (lf 65385173)) (lf 212253)) (node (node (lf 7258857692533894) (lf 19347290128) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5588619149531696150) (lf 17475986561054) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 118467) (lf 7328125834763272) (lf 118467) (lf 118467)) (lf 212301)) (node (node (lf 40185479) (lf 8739899849088016) (lf 40185479) (lf 40185479)) (node (lf 101959) (lf 28476211244) (lf 101959) (lf 101959)) (node (lf 17074802255) (lf 16374054809612) (lf 17074802255) (lf 17074802255)) (lf 26210220048)) (node (node (lf 91811) (lf 8739488605966360) (lf 91811) (lf 91811)) (node (lf 54894281) (lf 17069305270330) (lf 54894281) (lf 54894281)) (node (lf 31779385) (lf 15966582919216) (lf 31779385) (lf 31779385)) (lf 34134096924)))) (node (node (node (node (lf 83591) (lf 26216519720) (lf 83591) (lf 83591)) (node (lf 8104935117636742) (lf 14589757504540) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 6128983214411523092) (lf 28476217408) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 125661) (lf 16798732839016) (lf 125661) (lf 125661))) (node (node (lf 27022144137) (lf 17069324955720) (lf 27022144137) (lf 27022144137)) (node (lf 50155151) (lf 11566090047518) (lf 50155151) (lf 50155151)) (node (lf 128733) (lf 29972569102) (lf 128733) (lf 128733)) (lf 208167)) (node (node (lf 28089588361) (lf 7892863572529168) (lf 28089588361) (lf 28089588361)) (node (lf 11056284949046298) (lf 7049403930012712) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 64342693) (lf 15961199505416) (lf 64342693) (lf 64342693)) (lf 215387)) (node (node (lf 14863981684872) (lf 10878095211544) (lf 14863981684872) (lf 14863981684872)) (node (lf 28104297097) (lf 17070915889196) (lf 28104297097) (lf 28104297097)) (node (lf 32005804240) (lf 21513662484) (lf 32005804240) (lf 32005804240)) (lf 13421544225816))) (node (node (node (lf 9710085) (lf 27700010028) (lf 9710085) (lf 9710085)) (node (lf 14105727497) (lf 26862442524) (lf 14105727497) (lf 14105727497)) (node (lf 6165082517612825622) (lf 17481623705672) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 199555) (lf 16240104992806) (lf 199555) (lf 199555))) (node (node (lf 53302923) (lf 17070935568468) (lf 53302923) (lf 53302923)) (node (lf 46486161) (lf 7049402587835422) (lf 46486161) (lf 46486161)) (node (lf 113365) (lf 29985161296) (lf 113365) (lf 113365)) (lf 210231)) (node (node (lf 13380115) (lf 7471613176998928) (lf 13380115) (lf 13380115)) (node (lf 34275683999) (lf 14591099705384) (lf 34275683999) (lf 34275683999)) (node (lf 12674634408824872) (lf 12253578421260) (lf 12674634408824872) (lf 12674634408824872)) (lf 207209)) (node (node (lf 9998687764228108) (lf 20421040152) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 10891856397) (lf 17479207780406) (lf 10891856397) (lf 10891856397)) (node (lf 65399525) (lf 13078754262052) (lf 65399525) (lf 65399525)) (lf 15419375140888))) (node (node (node (lf 18632199) (lf 14594749278262) (lf 18632199) (lf 18632199)) (node (lf 87595) (lf 26862449692) (lf 87595) (lf 87595)) (node (lf 25473621) (lf 17484844941388) (lf 25473621) (lf 25473621)) (node (lf 216337) (lf 15968447265848) (lf 216337) (lf 216337))) (node (node (lf 4165213703) (lf 10464707751952) (lf 4165213703) (lf 4165213703)) (node (lf 84629) (lf 21226356766) (lf 84629) (lf 84629)) (node (lf 15491736379552) (lf 29980392504) (lf 15491736379552) (lf 15491736379552)) (lf 198981)) (node (node (lf 40184453) (lf 17474107506704) (lf 40184453) (lf 40184453)) (node (lf 13576213061) (lf 17066889341996) (lf 13576213061) (lf 13576213061)) (node (lf 28087851) (lf 11701116228620) (lf 28087851) (lf 28087851)) (lf 215971)) (node (node (lf 30241272465) (lf 15413589079064) (lf 30241272465) (lf 30241272465)) (node (lf 107089) (lf 8740317266225206) (lf 107089) (lf 107089)) (node (lf 65400503) (lf 12254925841450) (lf 65400503) (lf 65400503)) (lf 42768412))) (node (node (node (lf 4758336132710927364) (lf 34134096954) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 46487207) (lf 17069305270300) (lf 46487207) (lf 46487207)) (node (lf 59093657) (lf 18278543368) (lf 59093657) (lf 59093657)) (lf 220445)) (node (node (lf 10876100109) (lf 17061789054992) (lf 10876100109) (lf 10876100109)) (node (lf 16930540709030) (lf 7895889108576286) (lf 16930540709030) (lf 16930540709030)) (node (lf 117349) (lf 11428943645704) (lf 117349) (lf 117349)) (lf 213327)) (node (node (lf 48049799) (lf 8951418400057360) (lf 48049799) (lf 48049799)) (node (lf 5876288089845695494) (lf 26863505452) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 122603) (lf 7331837223405580) (lf 122603) (lf 122603)) (lf 13424763366416)) (node (node (lf 10280713976038404) (lf 17062862821400) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 54894225) (lf 34124372026) (lf 54894225) (lf 54894225)) (node (lf 33484826856) (lf 13492950173746) (lf 33484826856) (lf 33484826856)) (lf 21918938142))))) (node (node (node (node (node (lf 9733) (lf 14182426123294) (lf 9733) (lf 9733)) (node (lf 85543) (lf 8740313239693336) (lf 85543) (lf 85543)) (node (lf 15421268398224) (lf 17483234322490) (lf 15421268398224) (lf 15421268398224)) (node (lf 128635) (lf 26348652600) (lf 128635) (lf 128635))) (node (node (lf 20573393543) (lf 27691621440) (lf 20573393543) (lf 20573393543)) (node (lf 46485135) (lf 33317492764) (lf 46485135) (lf 46485135)) (node (lf 47691) (lf 15343538936844) (lf 47691) (lf 47691)) (lf 218399)) (node (node (lf 9575653213215756) (lf 7047751441333264) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 8739122713) (lf 8953894180286494) (lf 8739122713) (lf 8739122713)) (node (lf 28625445) (lf 14315161690120) (lf 28625445) (lf 28625445)) (lf 212309)) (node (node (lf 7656975881) (lf 20412643352) (lf 7656975881) (lf 7656975881)) (node (lf 14112034313) (lf 17481623703596) (lf 14112034313) (lf 14112034313)) (node (lf 130799) (lf 11428945218574) (lf 130799) (lf 130799)) (lf 26210244624))) (node (node (node (lf 83603) (lf 15415754145832) (lf 83603) (lf 83603)) (node (lf 6587436553) (lf 12529507520540) (lf 6587436553) (lf 6587436553)) (node (lf 8599858840176788) (lf 15420836846656) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6885977045520137278) (lf 8315216164049956) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 7048439728771718) (lf 30115938380) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 16378902432910) (lf 21221627934) (lf 16378902432910) (lf 16378902432910)) (node (lf 104091) (lf 15349981936654) (lf 104091) (lf 104091)) (lf 204075)) (node (node (lf 28093784713) (lf 13763241596944) (lf 28093784713) (lf 28093784713)) (node (lf 8740697631) (lf 15415736562728) (lf 8740697631) (lf 8740697631)) (node (lf 29150759) (lf 8317823746088968) (lf 29150759) (lf 29150759)) (lf 215393)) (node (node (lf 7616019) (lf 6415121007530008) (lf 7616019) (lf 7616019)) (node (lf 8177644761352328) (lf 24444433462) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31255155) (lf 16789066016788) (lf 31255155) (lf 31255155)) (lf 26212332568))) (node (node (node (lf 43324037) (lf 33328787500) (lf 43324037) (lf 43324037)) (node (lf 31317118629) (lf 34124355612) (lf 31317118629) (lf 31317118629)) (node (lf 111255) (lf 8951425916250184) (lf 111255) (lf 111255)) (node (lf 206083) (lf 8316591358901290) (lf 206083) (lf 206083))) (node (node (lf 10342375949) (lf 17484844941347) (lf 10342375949) (lf 10342375949)) (node (lf 10770410849977362) (lf 8738252460682270) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 115423) (lf 15348108648484) (lf 115423) (lf 115423)) (lf 208185)) (node (node (lf 11415071251) (lf 19347305488) (lf 11415071251) (lf 11415071251)) (node (lf 17071665) (lf 8740315387177000) (lf 17071665) (lf 17071665)) (node (lf 61197001) (lf 15964430192652) (lf 61197001) (lf 61197001)) (lf 197999)) (node (node (lf 10069198377858062) (lf 17475181238296) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 5984586550283113484) (lf 8950598866604086) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 64342741) (lf 16377289169956) (lf 64342741) (lf 64342741)) (lf 17480959458328))) (node (node (node (lf 6977933276680327) (lf 17480967322678) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31451858058) (lf 26862452764) (lf 31451858058) (lf 31451858058)) (node (lf 31769177) (lf 8741145121177678) (lf 31769177) (lf 31769177)) (lf 208149)) (node (node (lf 21378702983) (lf 10877012555792) (lf 21378702983) (lf 21378702983)) (node (lf 93751) (lf 17475986554910) (lf 93751) (lf 93751)) (node (lf 58983) (lf 6202088480577544) (lf 58983) (lf 58983)) (lf 209223)) (node (node (lf 77335) (lf 8950593766330384) (lf 77335) (lf 77335)) (node (lf 5840189336935760900) (lf 27669328940) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 121453) (lf 6908250365648908) (lf 121453) (lf 121453)) (lf 211867)) (node (node (lf 18979) (lf 14176633782296) (lf 18979) (lf 18979)) (node (lf 10892382737) (lf 19955770) (lf 10892382737) (lf 10892382737)) (node (lf 64868023) (lf 15965777612842) (lf 64868023) (lf 64868023)) (lf 28505319452)))) (node (node (node (node (lf 34315) (lf 17063668106782) (lf 34315) (lf 34315)) (node (lf 5299825683971458054) (lf 8953893374980120) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 109267) (lf 26863505472) (lf 109267) (lf 109267)) (node (lf 128755) (lf 13494560786494) (lf 128755) (lf 128755))) (node (node (lf 20573393541) (lf 30115938368) (lf 20573393541) (lf 20573393541)) (node (lf 62743183) (lf 17482429013020) (lf 62743183) (lf 62743183)) (node (lf 42523) (lf 15346491738124) (lf 42523) (lf 42523)) (lf 202021)) (node (node (lf 21647138445) (lf 7892176377756688) (lf 21647138445) (lf 21647138445)) (node (lf 8739115545) (lf 22568523816) (lf 8739115545) (lf 8739115545)) (node (lf 64344805) (lf 7329775102217224) (lf 64344805) (lf 64344805)) (lf 210263)) (node (node (lf 9857679021583380) (lf 20421031960) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 14114132489) (lf 33317492780) (lf 14114132489) (lf 14114132489)) (node (lf 62773937) (lf 16789064443918) (lf 62773937) (lf 62773937)) (lf 15415078076432))) (node (node (node (lf 3412485) (lf 16799779) (lf 3412485) (lf 3412485)) (node (lf 7663276581) (lf 22568521756) (lf 7663276581) (lf 7663276581)) (node (lf 61017) (lf 17070915889216) (lf 61017) (lf 61017)) (node (lf 8989227831901374) (lf 13078728568868) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 11279883) (lf 15420862808142) (lf 11279883) (lf 11279883)) (node (lf 8737020457) (lf 14177439078430) (lf 8737020457) (lf 8737020457)) (node (lf 25475661) (lf 29974151206) (lf 25475661) (lf 25475661)) (lf 203057)) (node (node (lf 7329364009621640) (lf 15412515330064) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 17062723103) (lf 14591099699240) (lf 17062723103) (lf 17062723103)) (node (lf 60657319) (lf 5780426305054732) (lf 60657319) (lf 60657319)) (lf 221537)) (node (node (lf 41760403) (lf 7892864646271000) (lf 41760403) (lf 41760403)) (node (lf 20748875) (lf 17066889344054) (lf 20748875) (lf 20748875)) (node (lf 16271074901) (lf 7330463907602452) (lf 16271074901) (lf 16271074901)) (lf 26212335640))) (node (node (node (lf 51714693) (lf 26220196918) (lf 51714693) (lf 51714693)) (node (lf 23800924809) (lf 24447577116) (lf 23800924809) (lf 23800924809)) (node (lf 126687) (lf 14596199980108) (lf 126687) (lf 126687)) (node (lf 222127) (lf 16241447170096) (lf 222127) (lf 222127))) (node (node (lf 19364385924) (lf 17488084270200) (lf 19364385924) (lf 19364385924)) (node (lf 48064147) (lf 21226353694) (lf 48064147) (lf 48064147)) (node (lf 115297) (lf 15348109172774) (lf 115297) (lf 115297)) (lf 209815)) (node (node (lf 11415071237) (lf 17474107503632) (lf 11415071237) (lf 11415071237)) (node (lf 35395) (lf 8953895522463784) (lf 35395) (lf 35395)) (node (lf 61182633) (lf 6203738284902412) (lf 61182633) (lf 61182633)) (lf 218023)) (node (node (lf 7821947101064334) (lf 12527365811224) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 6020121941324106766) (lf 17066889353270) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33354359) (lf 12254388970534) (lf 33354359) (lf 33354359)) (lf 51140636))) (node (node (node (lf 3359904261) (lf 51157050) (lf 3359904261) (lf 3359904261)) (node (lf 6051088909) (lf 30089969692) (lf 6051088909) (lf 6051088909)) (node (lf 31765017) (lf 8953901428043860) (lf 31765017) (lf 31765017)) (lf 217369)) (node (node (lf 41754251) (lf 19342571536) (lf 41754251) (lf 41754251)) (node (lf 8470687271) (lf 14589757528094) (lf 8470687271) (lf 8470687271)) (node (lf 120549) (lf 8172413332232200) (lf 120549) (lf 120549)) (lf 216393)) (node (node (lf 14433815) (lf 17061789079568) (lf 14433815) (lf 14433815)) (node (lf 15694935983236) (lf 26862452780) (lf 15694935983236) (lf 15694935983236)) (node (lf 121573) (lf 14312462643212) (lf 121573) (lf 121573)) (lf 33337176099)) (node (node (lf 84643) (lf 17475181248536) (lf 84643) (lf 84643)) (node (lf 13040392721) (lf 33317486650) (lf 13040392721) (lf 13040392721)) (node (lf 16271600185) (lf 23664291888) (lf 16271600185) (lf 16271600185)) (lf 33328787484)))) (node (node (node (node (lf 83589) (lf 17476666063902) (lf 83589) (lf 83589)) (node (lf 24606232199) (lf 13765120637980) (lf 24606232199) (lf 24606232199)) (node (lf 15725791765) (lf 17069305270336) (lf 15725791765) (lf 15725791765)) (node (lf 128757) (lf 16793901000772) (lf 128757) (lf 128757))) (node (node (lf 22722978441) (lf 14183106911304) (lf 22722978441) (lf 22722978441)) (node (lf 50157199) (lf 17072526508060) (lf 50157199) (lf 50157199)) (node (lf 6237280849675981850) (lf 15349981412364) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 200999)) (node (node (lf 23798817423) (lf 6415119933788176) (lf 23798817423) (lf 23798817423)) (node (lf 10985779033828392) (lf 17065010288680) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 62245573) (lf 7330599735944200) (lf 62245573) (lf 62245573)) (lf 221527)) (node (node (lf 11015690987656) (lf 17062862796824) (lf 11015690987656) (lf 11015690987656)) (node (lf 5912387943877872648) (lf 17070110579756) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62247601) (lf 11703824700436) (lf 62247601) (lf 62247601)) (lf 17068640497680))) (node (node (node (lf 5511685) (lf 42768428) (lf 5511685) (lf 5511685)) (node (lf 14107824677) (lf 24441804828) (lf 14107824677) (lf 14107824677)) (node (lf 48663) (lf 17488066179136) (lf 48663) (lf 48663)) (node (lf 31769153) (lf 16789594468388) (lf 31769153) (lf 31769153))) (node (node (lf 53287563) (lf 15421659725908) (lf 53287563) (lf 53287563)) (node (lf 10700453749739536) (lf 17475986544670) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 24418845) (lf 58540088) (lf 24418845) (lf 24418845)) (lf 205107)) (node (node (lf 7330465535301768) (lf 7049400708787216) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 17062194719) (lf 7472853348814888) (lf 17062194719) (lf 17062194719)) (node (lf 12674634408839208) (lf 11428944694284) (lf 12674634408839208) (lf 12674634408839208)) (lf 209251)) (node (node (lf 9998687764228108) (lf 20416321560) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 10891859525) (lf 14180660314166) (lf 10891859525) (lf 10891859525)) (node (lf 25579782195284) (lf 12116681580580) (lf 25579782195284) (lf 25579782195284)) (lf 14182424550424))) (node (node (node (lf 3936775) (lf 26220206134) (lf 3936775) (lf 3936775)) (node (lf 15965644998792) (lf 17066889341980) (lf 15965644998792) (lf 15965644998792)) (node (lf 126615) (lf 17070915889228) (lf 126615) (lf 126615)) (node (lf 211217) (lf 8600953361059888) (lf 211217) (lf 211217))) (node (node (lf 37821060) (lf 6414020422152208) (lf 37821060) (lf 37821060)) (node (lf 125619) (lf 17063668118558) (lf 125619) (lf 125619)) (node (lf 15491736383696) (lf 29976719408) (lf 15491736383696) (lf 15491736383696)) (lf 217409)) (node (node (lf 40184467) (lf 14587878473744) (lf 40184467) (lf 40184467)) (node (lf 104131) (lf 14180660309036) (lf 104131) (lf 104131)) (node (lf 28628523) (lf 8314800625960972) (lf 28628523) (lf 28628523)) (lf 207221)) (node (node (lf 21650813585) (lf 8949357889481752) (lf 21650813585) (lf 21650813585)) (node (lf 7825252091006094) (lf 8739904949361718) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65400563) (lf 15965240741926) (lf 65400563) (lf 65400563)) (lf 42762268))) (node (node (node (lf 9808650761) (lf 30115938362) (lf 9808650761) (lf 9808650761)) (node (lf 14642600485) (lf 14183076237340) (lf 14642600485) (lf 14642600485)) (node (lf 56994457) (lf 15346490689544) (lf 56994457) (lf 56994457)) (lf 215325)) (node (node (lf 74257) (lf 14175560022032) (lf 74257) (lf 74257)) (node (lf 5588619561984085014) (lf 7895476791712798) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 124611) (lf 11015016163336) (lf 124611) (lf 124611)) (lf 216397)) (node (node (lf 48050839) (lf 8951006083193872) (lf 48050839) (lf 48050839)) (node (lf 20746823) (lf 30089969708) (lf 20746823) (lf 20746823)) (node (lf 25168269071462) (lf 16786373242892) (lf 25168269071462) (lf 25168269071462)) (lf 13421542128656)) (node (node (lf 84517) (lf 8950594840072216) (lf 84517) (lf 84517)) (node (lf 28105872017) (lf 17481623703610) (lf 28105872017) (lf 28105872017)) (node (lf 16271069753) (lf 16241460828208) (lf 16271069753) (lf 16271069753)) (lf 34142485532)))) (node (node (node (node (lf 99975) (lf 13424769657896) (lf 99975) (lf 99975)) (node (lf 86569) (lf 15414394371100) (lf 86569) (lf 86569)) (node (lf 32939281045) (lf 30089975872) (lf 32939281045) (lf 32939281045)) (node (lf 121565) (lf 16799538145390) (lf 121565) (lf 121565))) (node (node (lf 5921439234722948) (lf 17481641819208) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 62750375) (lf 11566093717534) (lf 62750375) (lf 62750375)) (node (lf 113307) (lf 15346492262414) (lf 113307) (lf 113307)) (lf 214313)) (node (node (lf 23798817421) (lf 8948394743058448) (lf 23798817421) (lf 23798817421)) (node (lf 11056284949042202) (lf 12529513294888) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 60132005) (lf 7331424369671176) (lf 60132005) (lf 60132005)) (lf 221531)) (node (node (lf 14864921996424) (lf 7892177451498520) (lf 14864921996424) (lf 14864921996424)) (node (lf 31325522569) (lf 17483234322476) (lf 31325522569) (lf 31325522569)) (node (lf 32005804208) (lf 13490531108884) (lf 32005804208) (lf 32005804208)) (lf 11566789447704))) (node (node (node (lf 18098693) (lf 28496930860) (lf 18098693) (lf 18098693)) (node (lf 14107824649) (lf 19945500) (lf 14107824649) (lf 14107824649)) (node (lf 111315) (lf 8739907365280840) (lf 111315) (lf 111315)) (node (lf 199939) (lf 12117459623978) (lf 199939) (lf 199939))) (node (node (lf 72205) (lf 17483244043348) (lf 72205) (lf 72205)) (node (lf 90793) (lf 12528171117598) (lf 90793) (lf 90793)) (node (lf 49759) (lf 31197053032) (lf 49759) (lf 49759)) (lf 214327)) (node (node (lf 13383187) (lf 7893825645210640) (lf 13383187) (lf 13383187)) (node (lf 66944671) (lf 15415736571944) (lf 66944671) (lf 66944671)) (node (lf 12674634408300584) (lf 21511565324) (lf 12674634408300584) (lf 12674634408300584)) (lf 209257)) (node (node (lf 19528687036428) (lf 14176633772056) (lf 19528687036428) (lf 19528687036428)) (node (lf 14649952781) (lf 13768342933558) (lf 14649952781) (lf 14649952781)) (node (lf 65399509) (lf 13491071125540) (lf 65399509) (lf 65399509)) (lf 17062862800408))) (node (node (node (lf 37556871) (lf 15417633194038) (lf 37556871) (lf 37556871)) (node (lf 10488934528992266) (lf 19952668) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 23374409) (lf 17488066179148) (lf 23374409) (lf 23374409)) (node (lf 220433) (lf 16244131530808) (lf 220433) (lf 220433))) (node (node (lf 10607664647) (lf 7258445358575632) (lf 10607664647) (lf 10607664647)) (node (lf 125605) (lf 14177439088670) (lf 125605) (lf 125605)) (node (lf 15491735330976) (lf 31197024312) (lf 15491735330976) (lf 15491735330976)) (lf 200005)) (node (node (lf 28628560517) (lf 13763242659856) (lf 28628560517) (lf 28628560517)) (node (lf 10353936901) (lf 17479207775276) (lf 10353936901) (lf 10353936901)) (node (lf 62248619) (lf 6696731814679564) (lf 62248619) (lf 62248619)) (lf 199555)) (node (node (lf 21650550928) (lf 17062862812184) (lf 21650550928) (lf 21650550928)) (node (lf 10892384841) (lf 8951423500331062) (lf 10892384841) (lf 10892384841)) (node (lf 66973427) (lf 22858985514) (lf 66973427) (lf 66973427)) (lf 51157020))) (node (node (node (lf 4758337232222555140) (lf 34142485562) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 50160299) (lf 17481623703580) (lf 50160299) (lf 50160299)) (node (lf 65385161) (lf 29966233608) (lf 65385161) (lf 65385161)) (lf 210207)) (node (node (lf 6581132809) (lf 17474107488272) (lf 6581132809) (lf 6581132809)) (node (lf 16930540709014) (lf 8740314044999710) (lf 16930540709014) (lf 16930540709014)) (node (lf 28627557) (lf 11703821554696) (lf 28627557) (lf 28627557)) (lf 215375)) (node (node (lf 6414433838244998) (lf 8741136799678480) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 54366919) (lf 14183076237356) (lf 54366919) (lf 54366919)) (node (lf 66969319) (lf 8177086793555980) (lf 66969319) (lf 66969319)) (lf 26210235408)) (node (node (lf 10280714512909316) (lf 17475181254680) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 59089609) (lf 17070110579770) (lf 59089609) (lf 59089609)) (node (lf 33484826840) (lf 14317583900722) (lf 33484826840) (lf 33484826840)) (lf 26213905438))))) (node (node (node (node (node (lf 34309) (lf 14594742986782) (lf 34309) (lf 34309)) (node (lf 10347921624810502) (lf 8951419473799192) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 43603) (lf 17072526508090) (lf 43603) (lf 43603)) (node (lf 33355371) (lf 27959271480) (lf 33355371) (lf 33355371))) (node (node (lf 22720877191) (lf 27700010048) (lf 22720877191) (lf 22720877191)) (node (lf 62743207) (lf 34124371996) (lf 62743207) (lf 62743207)) (node (lf 63069) (lf 21511579148) (lf 63069) (lf 63069)) (lf 220447)) (node (node (lf 9575653213215752) (lf 10877024615440) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 16257413687) (lf 12529507522600) (lf 16257413687) (lf 16257413687)) (node (lf 30722629) (lf 15964429144072) (lf 30722629) (lf 30722629)) (lf 214357)) (node (node (lf 7656974857) (lf 20416313368) (lf 7656974857) (lf 7656974857)) (node (lf 14114132549) (lf 27669338156) (lf 14114132549) (lf 14114132549)) (node (lf 122575) (lf 11703823127566) (lf 122575) (lf 122575)) (lf 14182422453264))) (node (node (node (lf 99987) (lf 15419379335208) (lf 99987) (lf 99987)) (node (lf 7661178377) (lf 22563803164) (lf 7661178377) (lf 7661178377)) (node (lf 8600133718083732) (lf 17070110579776) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17557085609182) (lf 12116654317604) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 7048439728771716) (lf 33337176140) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 16380783056014) (lf 21223200798) (lf 16380783056014) (lf 16380783056014)) (node (lf 128667) (lf 29972572180) (lf 128667) (lf 128667)) (lf 207147)) (node (node (lf 28097979017) (lf 19347298320) (lf 28097979017) (lf 28097979017)) (node (lf 17062723131) (lf 17477328729128) (lf 17062723131) (lf 17062723131)) (node (lf 27037223) (lf 8388192490790920) (lf 27037223) (lf 27037223)) (lf 217441)) (node (node (lf 7616011) (lf 11565289984024) (lf 7616011) (lf 7616011)) (node (lf 8177645701663880) (lf 24447579190) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 30729779) (lf 6907426805663764) (lf 30729779) (lf 30729779)) (lf 20417889816))) (node (node (node (lf 51712645) (lf 33337176108) (lf 51712645) (lf 51712645)) (node (lf 23800925833) (lf 24442858524) (lf 23800925833) (lf 23800925833)) (node (lf 108231) (lf 8741144315871304) (lf 108231) (lf 108231)) (node (lf 207763) (lf 13080339181616) (lf 207763) (lf 207763))) (node (node (lf 10346570253) (lf 17484854656096) (lf 10346570253) (lf 10346570253)) (node (lf 10774259678340642) (lf 8949358694788126) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 114383) (lf 29973573668) (lf 114383) (lf 114383)) (lf 210235)) (node (node (lf 11416119827) (lf 14587878470672) (lf 11416119827) (lf 11416119827)) (node (lf 17068593) (lf 8951421621282856) (lf 17068593) (lf 17068593)) (node (lf 33481411241) (lf 16239308101644) (lf 33481411241) (lf 33481411241)) (lf 201071)) (node (node (lf 10069198377856014) (lf 12527361092632) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 5984586550283110412) (lf 14180660320310) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 125669) (lf 16789606033444) (lf 125669) (lf 125669)) (lf 21918923804))) (node (node (node (lf 70153) (lf 42762298) (lf 70153) (lf 70153)) (node (lf 6588487205) (lf 19955740) (lf 6588487205) (lf 6588487205)) (node (lf 25473561) (lf 8953900622737486) (lf 25473561) (lf 25473561)) (lf 211225)) (node (node (lf 41755279) (lf 11564209944592) (lf 41755279) (lf 41755279)) (node (lf 8470687283) (lf 7895064474849310) (lf 8470687283) (lf 8470687283)) (node (lf 58987) (lf 9638995040264) (lf 58987) (lf 58987)) (lf 211273)) (node (node (lf 6565395) (lf 14175560046608) (lf 6565395) (lf 6565395)) (node (lf 30791799493) (lf 30089966636) (lf 30791799493) (lf 30791799493)) (node (lf 25028547102796) (lf 8315625259687948) (lf 25028547102796) (lf 25028547102796)) (lf 219519)) (node (node (lf 20003) (lf 14588952215576) (lf 20003) (lf 20003)) (node (lf 13040393745) (lf 27669332026) (lf 13040393745) (lf 13040393745)) (node (lf 8953906156129462) (lf 16240655521834) (lf 8953906156129462) (lf 8953906156129462)) (lf 30107549724)))) (node (node (node (node (lf 4650039322884967428) (lf 17064349200414) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10351222038742022) (lf 11566088993820) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 108227) (lf 14183076237376) (lf 108227) (lf 108227)) (node (lf 128747) (lf 16793095694398) (lf 128747) (lf 128747))) (node (node (lf 22720877189) (lf 33337176128) (lf 22720877189) (lf 22720877189)) (node (lf 50157223) (lf 15421642156060) (lf 50157223) (lf 50157223)) (node (lf 63051) (lf 15347297047564) (lf 63051) (lf 63051)) (lf 204069)) (node (node (lf 23794622093) (lf 8736601314180112) (lf 23794622093) (lf 23794622093)) (node (lf 16257413673) (lf 14178781255720) (lf 16257413673) (lf 16257413673)) (node (lf 61196997) (lf 7330049980126216) (lf 61196997) (lf 61196997)) (lf 213335)) (node (node (lf 9857679021583368) (lf 14176633763864) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 5912387943877872708) (lf 34124372012) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62771921) (lf 16236883767310) (lf 62771921) (lf 62771921)) (lf 15419373043728))) (node (node (node (lf 5509637) (lf 42762284) (lf 5509637) (lf 5509637)) (node (lf 6587435529) (lf 15415736553500) (lf 6587435529) (lf 6587435529)) (node (lf 45591) (lf 17483234322496) (lf 45591) (lf 45591)) (node (lf 33354337) (lf 14315683868708) (lf 33354337) (lf 33354337))) (node (node (lf 37558923) (lf 17070110579779) (lf 37558923) (lf 37558923)) (node (lf 6588486161) (lf 14589757511710) (lf 6588486161) (lf 6588486161)) (node (lf 25475613) (lf 29975199786) (lf 25475613) (lf 25475613)) (lf 197939)) (node (node (lf 7330463521249416) (lf 17061789063184) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8471211551) (lf 15415736565800) (lf 8471211551) (lf 8471211551)) (node (lf 119401) (lf 6906326220285964) (lf 119401) (lf 119401)) (lf 197987)) (node (node (lf 41760395) (lf 8737289582694424) (lf 41760395) (lf 41760395)) (node (lf 20223499) (lf 17479207777334) (lf 20223499) (lf 20223499)) (node (lf 25579782202468) (lf 14313536385044) (lf 25579782202468) (lf 25579782202468)) (lf 13770107686936))) (node (node (node (lf 43330181) (lf 24470388790) (lf 43330181) (lf 43330181)) (node (lf 31319216805) (lf 14180660309020) (lf 31319216805) (lf 31319216805)) (node (lf 114327) (lf 17070110579788) (lf 114327) (lf 114327)) (node (lf 198921) (lf 16791205081136) (lf 198921) (lf 198921))) (node (node (lf 19364385924) (lf 10464695169040) (lf 19364385924) (lf 19364385924)) (node (lf 63794867) (lf 14177439085598) (lf 63794867) (lf 63794867)) (node (lf 12391577405141072) (lf 29974097958) (lf 12391577405141072) (lf 12391577405141072)) (lf 211265)) (node (node (lf 11416119813) (lf 13763241607184) (lf 11416119813) (lf 11416119813)) (node (lf 36419) (lf 24444431404) (lf 36419) (lf 36419)) (node (lf 33481396905) (lf 11288799365132) (lf 33481396905) (lf 33481396905)) (lf 199029)) (node (node (lf 7824008820896918) (lf 7260508016634904) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 6020685853485732878) (lf 17479207786550) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31780407) (lf 22322114598) (lf 31780407) (lf 31780407)) (lf 24470383644))) (node (node (node (lf 9804452357) (lf 27700010042) (lf 9804452357) (lf 9804452357)) (node (lf 14641550885) (lf 33317486620) (lf 14641550885) (lf 14641550885)) (node (lf 59093717) (lf 8953903038656608) (lf 59093717) (lf 59093717)) (lf 220441)) (node (node (lf 41754247) (lf 19344144400) (lf 41754247) (lf 41754247)) (node (lf 8470160935) (lf 15414394394654) (lf 8470160935) (lf 8470160935)) (node (lf 117443) (lf 8383519566338056) (lf 117443) (lf 117443)) (lf 221513)) (node (node (lf 40185491) (lf 17474107512848) (lf 40185491) (lf 40185491)) (node (lf 8036632260609156) (lf 19955756) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 122479) (lf 15961736376332) (lf 122479) (lf 122479)) (lf 13420736819216)) (node (node (lf 85667) (lf 7472851201331224) (lf 85667) (lf 85667)) (node (lf 13040390673) (lf 34124365882) (lf 13040390673) (lf 13040390673)) (node (lf 16271594041) (lf 13492681738288) (lf 16271594041) (lf 16271594041)) (lf 33317488156)))) (node (node (node (node (lf 99973) (lf 17480961031198) (lf 99973) (lf 99973)) (node (lf 48057991) (lf 21226339356) (lf 48057991) (lf 48057991)) (node (lf 6128983214411523140) (lf 17481623703616) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 128749) (lf 15970877886544) (lf 128749) (lf 128749))) (node (node (lf 27017945737) (lf 14595423774792) (lf 27017945737) (lf 27017945737)) (node (lf 62750379) (lf 17484844941340) (lf 62750379) (lf 62750379)) (node (lf 114397) (lf 13487829714956) (lf 114397) (lf 114397)) (lf 202023)) (node (node (lf 21647137417) (lf 11564216242192) (lf 21647137417) (lf 21647137417)) (node (lf 10985778093510680) (lf 17477328721960) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 62245541) (lf 13487288905736) (lf 62245541) (lf 62245541)) (lf 210267)) (node (node (lf 7610840062175368) (lf 17475181230104) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 5912387943877871624) (lf 17482429013036) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62235313) (lf 12116141563924) (lf 62235313) (lf 62235313)) (lf 17480957361168))) (node (node (node (lf 9705989) (lf 51157036) (lf 9705989) (lf 9705989)) (node (lf 7663276553) (lf 15226908) (lf 7663276553) (lf 7663276553)) (node (lf 36375) (lf 14595394672712) (lf 36375) (lf 36375)) (node (lf 51571114048) (lf 8316590553594916) (lf 51571114048) (lf 51571114048))) (node (node (lf 40705675) (lf 15421668114516) (lf 40705675) (lf 40705675)) (node (lf 20899323729960) (lf 12528166399006) (lf 20899323729960) (lf 20899323729960)) (node (lf 59095765) (lf 29980442686) (lf 59095765) (lf 59095765)) (lf 207155)) (node (node (lf 75283) (lf 12526292069392) (lf 75283) (lf 75283)) (node (lf 50163359) (lf 7895065817026600) (lf 50163359) (lf 50163359)) (node (lf 12673603213496360) (lf 11703822603276) (lf 12673603213496360) (lf 12673603213496360)) (lf 199017)) (node (node (lf 19528687039508) (lf 20417894424) (lf 19528687039508) (lf 19528687039508)) (node (lf 10354461197) (lf 14592978747446) (lf 10354461197) (lf 10354461197)) (node (lf 65399539) (lf 12254120535076) (lf 65399539) (lf 65399539)) (lf 14594741413912))) (node (node (node (lf 10228231) (lf 14182432414774) (lf 10228231) (lf 10228231)) (node (lf 15966585310344) (lf 17479207775260) (lf 15966585310344) (lf 15966585310344)) (node (lf 8670640303869078) (lf 17483234322508) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 213265) (lf 14317562916914) (lf 213265) (lf 213265))) (node (node (lf 73231) (lf 10464703033360) (lf 73231) (lf 73231)) (node (lf 47008405) (lf 17475986551838) (lf 47008405) (lf 47008405)) (node (lf 7931769028452512) (lf 15349990849584) (lf 7931769028452512) (lf 7931769028452512)) (lf 219457)) (node (node (lf 28628560531) (lf 15412515340304) (lf 28628560531) (lf 28628560531)) (node (lf 100933) (lf 14592978742316) (lf 100933) (lf 100933)) (node (lf 29152843) (lf 11426238319628) (lf 29152843) (lf 29152843)) (lf 209269)) (node (node (lf 30241275545) (lf 20417901592) (lf 30241275545) (lf 30241275545)) (node (lf 8389164252632206) (lf 8951011183467574) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 66974455) (lf 16789874468902) (lf 66974455) (lf 66974455)) (lf 51150876))) (node (node (node (lf 9808654857) (lf 33328787514) (lf 9808654857) (lf 9808654857)) (node (lf 14642600461) (lf 14595394670620) (lf 14642600461) (lf 14642600461)) (node (lf 59093705) (lf 15348101308424) (lf 59093705) (lf 59093705)) (lf 217373)) (node (node (lf 2285640201) (lf 14587878455312) (lf 2285640201) (lf 2285640201)) (node (lf 25683650215) (lf 8739901728136222) (lf 25683650215) (lf 25683650215)) (node (lf 100003) (lf 7328538151626760) (lf 100003) (lf 100003)) (lf 218445)) (node (node (lf 41758355) (lf 7895887229528080) (lf 41758355) (lf 41758355)) (node (lf 27038279) (lf 33317486636) (lf 27038279) (lf 27038279)) (node (lf 66969323) (lf 6909212438330380) (lf 66969323) (lf 66969323)) (lf 21915260944)) (node (node (lf 10276865685341188) (lf 14588952221720) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 59089615) (lf 30089975866) (lf 59089615) (lf 59089615)) (node (lf 31773241) (lf 16791216646192) (lf 31773241) (lf 31773241)) (lf 21918930974)))) (node (node (node (node (lf 75403) (lf 22591340584) (lf 75403) (lf 75403)) (node (lf 6587436581) (lf 17063668104220) (lf 6587436581) (lf 6587436581)) (node (lf 8600134121530564) (lf 33317492800) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33618516188) (lf 6204153822991396) (lf 33618516188) (lf 33618516188))) (node (node (lf 7047339141565572) (lf 27700010060) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 62750351) (lf 11566095290398) (lf 62750351) (lf 62750351)) (node (lf 128735) (lf 15347297571854) (lf 128735) (lf 128735)) (lf 197931)) (node (node (lf 28093784717) (lf 12526286297104) (lf 28093784717) (lf 28093784717)) (node (lf 5660817893911712794) (lf 7893828866436136) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 29151847) (lf 7331836686534664) (lf 29151847) (lf 29151847)) (lf 207763)) (node (node (lf 14864921995400) (lf 8736602387921944) (lf 14864921995400) (lf 14864921995400)) (node (lf 8177645701663940) (lf 17072526508076) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32005791920) (lf 14315164835860) (lf 32005791920) (lf 32005791920)) (lf 21917358104))) (node (node (node (lf 18106885) (lf 28505319468) (lf 18106885) (lf 18106885)) (node (lf 5335924988247820296) (lf 27669321756) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 114393) (lf 8951013599386696) (lf 114393) (lf 114393)) (node (lf 201607) (lf 6697148158074922) (lf 201607) (lf 201607))) (node (node (lf 6047406603) (lf 17483252431956) (lf 6047406603) (lf 6047406603)) (node (lf 90769) (lf 7260508821941278) (lf 90769) (lf 90769)) (node (lf 48719) (lf 31733923948) (lf 48719) (lf 48719)) (lf 198969)) (node (node (lf 40708755) (lf 8738250581634064) (lf 40708755) (lf 40708755)) (node (lf 34141465758) (lf 17065010305064) (lf 34141465758) (lf 34141465758)) (node (lf 65393383) (lf 13078212148236) (lf 65393383) (lf 65393383)) (lf 199021)) (node (node (lf 81439) (lf 14588952205336) (lf 81439) (lf 81439)) (node (lf 5984586550283113540) (lf 7261748993757238) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 127733) (lf 14315704852516) (lf 127733) (lf 127733)) (lf 17064347627544))) (node (node (node (lf 43848327) (lf 15419383005238) (lf 43848327) (lf 43848327)) (node (lf 10492234943190562) (lf 30089966620) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 31765077) (lf 7895895551027278) (lf 31765077) (lf 31765077)) (node (lf 198933) (lf 16386939738168) (lf 198933) (lf 198933))) (node (node (lf 10611335695) (lf 7469551592681488) (lf 10611335695) (lf 10611335695)) (node (lf 125589) (lf 14589757521950) (lf 125589) (lf 125589)) (node (lf 52837) (lf 16797532743742) (lf 52837) (lf 52837)) (lf 204101)) (node (node (lf 55915157) (lf 7472850127589392) (lf 55915157) (lf 55915157)) (node (lf 11428727301) (lf 16806956) (lf 11428727301) (lf 11428727301)) (node (lf 62772907) (lf 8315212942824460) (lf 62772907) (lf 62772907)) (lf 201607)) (node (node (lf 30107057304) (lf 17475181245464) (lf 30107057304) (lf 30107057304)) (node (lf 13040393805) (lf 8741141899952182) (lf 13040393805) (lf 13040393805)) (node (lf 64874167) (lf 13079559568426) (lf 64874167) (lf 64874167)) (lf 27691621404))) (node (node (node (lf 4758337233296296964) (lf 26894700608) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 46487183) (lf 27669338140) (lf 46487183) (lf 46487183)) (node (lf 56988313) (lf 15349980363784) (lf 56988313) (lf 56988313)) (lf 213279)) (node (node (lf 6581131785) (lf 10877016226832) (lf 6581131785) (lf 6581131785)) (node (lf 16929599868054) (lf 8951420279105566) (lf 16929599868054) (lf 16929599868054)) (node (lf 30724709) (lf 12116138418184) (lf 30724709) (lf 30724709)) (lf 216399)) (node (node (lf 78361) (lf 8952243033784336) (lf 78361) (lf 78361)) (node (lf 60661447) (lf 14595394670636) (lf 60661447) (lf 60661447)) (node (lf 62770895) (lf 8600948529221644) (lf 62770895) (lf 62770895)) (lf 21915271184)) (node (node (lf 44386949) (lf 8739900922829848) (lf 44386949) (lf 44386949)) (node (lf 30253879953) (lf 17482429013050) (lf 30253879953) (lf 30253879953)) (node (lf 17144231350488) (lf 15966851354674) (lf 17144231350488) (lf 17144231350488)) (lf 26213908510))))) (node (node (node (node (node (lf 5639) (lf 15415081746462) (lf 5639) (lf 5639)) (node (lf 10351222039006754) (lf 8741137873420312) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 58963) (lf 17484844941370) (lf 58963) (lf 58963)) (node (lf 33355323) (lf 31180509240) (lf 33355323) (lf 33355323))) (node (node (lf 22722974343) (lf 28505319488) (lf 22722974343) (lf 22722974343)) (node (lf 50160271) (lf 15420836846620) (lf 50160271) (lf 50160271)) (node (lf 47643) (lf 28361955340) (lf 47643) (lf 47643)) (lf 198949)) (node (node (lf 9575653213214728) (lf 7258857675439120) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 7664849433) (lf 22565378088) (lf 7664849433) (lf 7664849433)) (node (lf 30722597) (lf 16789062871048) (lf 30722597) (lf 30722597)) (lf 217429)) (node (node (lf 9855475836790792) (lf 20417886232) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 10890807817) (lf 28476217388) (lf 10890807817) (lf 10890807817)) (node (lf 62773993) (lf 12116139991054) (lf 62773993) (lf 62773993)) (lf 14590444349456))) (node (node (node (lf 6836920372497540) (lf 17068646789160) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14107824679) (lf 22565376028) (lf 14107824679) (lf 14107824679)) (node (lf 45651) (lf 17482429013056) (lf 45651) (lf 45651)) (node (lf 17557085600958) (lf 6697147352768548) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 71179) (lf 34142485580) (lf 71179) (lf 71179)) (node (lf 16380783053966) (lf 13765120645150) (lf 16380783053966) (lf 16380783053966)) (node (lf 8811378329097370) (lf 28363014180) (lf 8811378329097370) (lf 8811378329097370)) (lf 198961)) (node (node (lf 28097987217) (lf 14175560030224) (lf 28097987217) (lf 28097987217)) (node (lf 8740695583) (lf 13766462832680) (lf 8740695583) (lf 8740695583)) (node (lf 64869095) (lf 8599298724896776) (lf 64869095) (lf 64869095)) (lf 218465)) (node (node (lf 15481371) (lf 7048439709847576) (lf 15481371) (lf 15481371)) (node (lf 8177645701662856) (lf 14180660311094) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8813030826419378) (lf 7329639273875476) (lf 8813030826419378) (lf 8813030826419378)) (lf 21917368344))) (node (node (node (lf 39131781) (lf 34134096940) (lf 39131781) (lf 39131781)) (node (lf 31319216807) (lf 24444431388) (lf 31319216807) (lf 31319216807)) (node (lf 126675) (lf 8952250549977160) (lf 126675) (lf 126675)) (node (lf 208131) (lf 14317294481456) (lf 208131) (lf 208131))) (node (node (lf 10346576397) (lf 17484844941379) (lf 10346576397) (lf 10346576397)) (node (lf 10774259140674578) (lf 21223207966) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 130783) (lf 15349987703844) (lf 130783) (lf 130783)) (lf 212283)) (node (node (lf 3898878469) (lf 15412515337232) (lf 3898878469) (lf 3898878469)) (node (lf 21998972989488) (lf 8741140020903976) (lf 21998972989488) (lf 21998972989488)) (node (lf 65393353) (lf 16789063919628) (lf 65393353) (lf 65393353)) (lf 203119)) (node (node (lf 5155429569463331854) (lf 12527362665496) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 14918915599) (lf 14592978753590) (lf 14918915599) (lf 14918915599)) (node (lf 125653) (lf 11704633152550) (lf 125653) (lf 125653)) (lf 26213891100))) (node (node (node (lf 3359904263) (lf 51150906) (lf 3359904263) (lf 3359904263)) (node (lf 6588487181) (lf 27669331996) (lf 6588487181) (lf 6588487181)) (node (lf 31765065) (lf 8741145926484052) (lf 31765065) (lf 31765065)) (lf 213273)) (node (node (lf 27824824975) (lf 19338901520) (lf 27824824975) (lf 27824824975)) (node (lf 7664854567) (lf 8739489411272734) (lf 7664854567) (lf 7664854567)) (node (lf 6381115388755739682) (lf 6905775927597064) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 213321)) (node (node (lf 8139287) (lf 14587878479888) (lf 8139287) (lf 8139287)) (node (lf 15696547384002) (lf 33317483564) (lf 15696547384002) (lf 15696547384002)) (node (lf 25028547102764) (lf 13075507343372) (lf 25028547102764) (lf 25028547102764)) (lf 205185)) (node (node (lf 22051) (lf 15413589082136) (lf 22051) (lf 22051)) (node (lf 13040392777) (lf 28476211258) (lf 13040392777) (lf 13040392777)) (node (lf 127609) (lf 16790411339818) (lf 127609) (lf 127609)) (lf 30115938332)))) (node (node (node (node (lf 69253) (lf 17063668123166) (lf 69253) (lf 69253)) (node (lf 48059047) (lf 21217950748) (lf 48059047) (lf 48059047)) (node (lf 124627) (lf 14595394670656) (lf 124627) (lf 124627)) (node (lf 66975475) (lf 15969267273796) (lf 66975475) (lf 66975475))) (node (node (lf 22722974341) (lf 34142485568) (lf 22722974341) (lf 22722974341)) (node (lf 44912271) (lf 17070915889180) (lf 44912271) (lf 44912271)) (node (lf 38427) (lf 15348102357004) (lf 38427) (lf 38427)) (lf 207141)) (node (node (lf 21647138441) (lf 8947707548285968) (lf 21647138441) (lf 21647138441)) (node (lf 16257413657) (lf 14591099689000) (lf 16257413657) (lf 16257413657)) (node (lf 61196965) (lf 12112896221192) (lf 61196965) (lf 61196965)) (lf 214359)) (node (node (lf 9857679021582344) (lf 14588952197144) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5911824443228325896) (lf 14596199980076) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62759601) (lf 11291507836948) (lf 62759601) (lf 62759601)) (lf 17061789058576))) (node (node (node (lf 9703941) (lf 17596460) (lf 9703941) (lf 9703941)) (node (lf 14105727525) (lf 17065010286620) (lf 14105727525) (lf 14105727525)) (node (lf 42567) (lf 17072526508096) (lf 42567) (lf 42567)) (node (lf 33354305) (lf 15964957601828) (lf 33354305) (lf 33354305))) (node (node (lf 40704651) (lf 17070130262094) (lf 40704651) (lf 40704651)) (node (lf 8737020433) (lf 15414394378270) (lf 8737020433) (lf 8737020433)) (node (lf 24422989) (lf 29976772656) (lf 24422989) (lf 24422989)) (lf 199987)) (node (node (lf 7330465535302796) (lf 17474107496464) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 17062196791) (lf 17065010298920) (lf 17062196791) (lf 17062196791)) (node (lf 14119375401) (lf 7328538688497676) (lf 14119375401) (lf 14119375401)) (lf 200035)) (node (node (lf 21247108234) (lf 8948395816800280) (lf 21247108234) (lf 21247108234)) (node (lf 61710027) (lf 13768341880886) (lf 61710027) (lf 61710027)) (node (lf 13096848487663700) (lf 11429486808100) (lf 13096848487663700) (lf 13096848487663700)) (lf 21917374488))) (node (node (node (lf 51718789) (lf 26220199990) (lf 51718789) (lf 51718789)) (node (lf 31317117577) (lf 14592978742300) (lf 31317117577) (lf 31317117577)) (node (lf 126663) (lf 17482429013068) (lf 126663) (lf 126663)) (node (lf 206089) (lf 6909217270168624) (lf 206089) (lf 206089))) (node (node (lf 37821066) (lf 5921439209238544) (lf 37821066) (lf 37821066)) (node (lf 91813) (lf 14589757518878) (lf 91813) (lf 91813)) (node (lf 30257029793) (lf 15348110221354) (lf 30257029793) (lf 30257029793)) (lf 213313)) (node (node (lf 9716662359303172) (lf 19347308560) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 101059) (lf 13768341875756) (lf 101059) (lf 101059)) (node (lf 8741766846058664) (lf 6696319497816076) (lf 8741766846058664) (lf 8741766846058664)) (lf 200053)) (node (node (lf 7824008820894862) (lf 7893826718952472) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 6020685853485730830) (lf 7473267544726582) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33353319) (lf 13491339560998) (lf 33353319) (lf 33353319)) (lf 26220194844))) (node (node (node (lf 5509489161) (lf 28505319482) (lf 5509489161) (lf 5509489161)) (node (lf 14641550861) (lf 34124365852) (lf 14641550861) (lf 14641550861)) (node (lf 56994505) (lf 9639002118152) (lf 56994505) (lf 56994505)) (lf 211229)) (node (node (lf 54345359) (lf 13763241588752) (lf 54345359) (lf 54345359)) (node (lf 5588619561984091158) (lf 17063668127774) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 117411) (lf 11014210853896) (lf 117411) (lf 117411)) (lf 211277)) (node (node (lf 41759383) (lf 7473262444452880) (lf 41759383) (lf 41759383)) (node (lf 15696546595972) (lf 27669332012) (lf 15696546595972) (lf 15696546595972)) (node (lf 17074804303) (lf 16236615331852) (lf 17074804303) (lf 17074804303)) (lf 21915252752)) (node (node (lf 87715) (lf 7895063669542936) (lf 87715) (lf 87715)) (node (lf 30253883081) (lf 15420031537210) (lf 30253883081) (lf 30253883081)) (node (lf 31779433) (lf 14317315465264) (lf 31779433) (lf 31779433)) (lf 33337176092)))) (node (node (node (node (lf 71303) (lf 22591330344) (lf 71303) (lf 71303)) (node (lf 60649127) (lf 14177439071260) (lf 60649127) (lf 60649127)) (node (lf 6128138514200037396) (lf 27669338176) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 125677) (lf 16795511613520) (lf 125677) (lf 125677))) (node (node (lf 27022140041) (lf 15420057501768) (lf 27022140041) (lf 27022140041)) (node (lf 62740111) (lf 17488066179100) (lf 62740111) (lf 62740111)) (node (lf 113355) (lf 16236615345676) (lf 113355) (lf 113355)) (lf 204071)) (node (node (lf 23794621065) (lf 7470651104317456) (lf 23794621065) (lf 23794621065)) (node (lf 8471209515) (lf 12529510149160) (lf 8471209515) (lf 8471209515)) (node (lf 64342725) (lf 14311925772296) (lf 64342725) (lf 64342725)) (lf 212315)) (node (node (lf 14864921996436) (lf 10878093638680) (lf 14864921996436) (lf 14864921996436)) (node (lf 31327621829) (lf 15421642156076) (lf 31327621829) (lf 31327621829)) (node (lf 61186737) (lf 12253580518420) (lf 61186737) (lf 61186737)) (lf 26212317208))) (node (node (node (lf 18094597) (lf 27691621420) (lf 18094597) (lf 18094597)) (node (lf 14107828777) (lf 16799772) (lf 14107828777) (lf 14107828777)) (node (lf 60951) (lf 15420031539272) (lf 60951) (lf 60951)) (node (lf 197891) (lf 8600951750447140) (lf 197891) (lf 197891))) (node (node (lf 44906123) (lf 17070927179860) (lf 44906123) (lf 44906123)) (node (lf 10700453749739536) (lf 12528167971870) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 115421) (lf 27959273040) (lf 115421) (lf 115421)) (lf 208179)) (node (node (lf 6040083) (lf 7260506942893072) (lf 6040083) (lf 6040083)) (node (lf 66944695) (lf 8950596987555880) (lf 66944695) (lf 66944695)) (node (lf 6489412817325690920) (lf 12116139466764) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 201065)) (node (node (lf 19528687039500) (lf 13764315338776) (lf 19528687039500) (lf 19528687039500)) (node (lf 14651005509) (lf 15417615614006) (lf 14651005509) (lf 14651005509)) (node (lf 125683) (lf 22053679140) (lf 125683) (lf 125683)) (lf 15415080173592))) (node (node (node (lf 10231303) (lf 14592999467062) (lf 10231303) (lf 10231303)) (node (lf 15966585309320) (lf 16806940) (lf 15966585309320) (lf 15966585309320)) (node (lf 111193) (lf 17072526508108) (lf 111193) (lf 111193)) (node (lf 215313) (lf 13494536666168) (lf 215313) (lf 215313))) (node (node (lf 10607664651) (lf 10464704606224) (lf 10607664651) (lf 10607664651)) (node (lf 64317093) (lf 13765120655390) (lf 64317093) (lf 64317093)) (node (lf 15491736383648) (lf 15972895346736) (lf 15491736383648) (lf 15491736383648)) (lf 222127)) (node (node (lf 55913107) (lf 17061789073424) (lf 55913107) (lf 55913107)) (node (lf 11428729413) (lf 15417615608876) (lf 11428729413) (lf 11428729413)) (node (lf 29152811) (lf 6204150601765900) (lf 29152811) (lf 29152811)) (lf 203659)) (node (node (lf 30241275537) (lf 13764315345944) (lf 30241275537) (lf 30241275537)) (node (lf 8389164252630158) (lf 7895892329801782) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 65400551) (lf 12117486886954) (lf 65400551) (lf 65400551)) (lf 26894700572))) (node (node (node (lf 4757210232804084740) (lf 33337176122) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14641547789) (lf 15420031537180) (lf 14641547789) (lf 14641547789)) (node (lf 65389273) (lf 18275397640) (lf 65389273) (lf 65389273)) (lf 218397)) (node (node (lf 6581132813) (lf 15412515321872) (lf 6581132813) (lf 6581132813)) (node (lf 13081309170838) (lf 8951007962242078) (lf 13081309170838) (lf 13081309170838)) (node (lf 8530729332999330) (lf 11291504691208) (lf 8530729332999330) (lf 8530729332999330)) (lf 210255)) (node (node (lf 48053911) (lf 8740312165951504) (lf 48053911) (lf 48053911)) (node (lf 19172871) (lf 34124365868) (lf 19172871) (lf 19172871)) (node (lf 62772943) (lf 8316587332369420) (lf 62772943) (lf 62772943)) (lf 26210228240)) (node (node (lf 10280714513697314) (lf 15413589088280) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 30253883025) (lf 33317492794) (lf 30253883025) (lf 30253883025)) (node (lf 17144231350488) (lf 23932727346) (lf 17144231350488) (lf 17144231350488)) (lf 26213898270)))) (node (node (node (node (lf 83595) (lf 26216529960) (lf 83595) (lf 83595)) (node (lf 7661178405) (lf 17475986537500) (lf 7661178405) (lf 7661178405)) (node (lf 7755433910044820) (lf 34124372032) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 130687) (lf 11704337454116) (lf 130687) (lf 130687))) (node (node (lf 7048438653193348) (lf 28496930892) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 13080367549582) (lf 7892865451577374) (lf 13080367549582) (lf 13080367549582)) (node (lf 108187) (lf 15348102881294) (lf 108187) (lf 108187)) (lf 199979)) (node (node (lf 28097979021) (lf 19342579728) (lf 28097979021) (lf 28097979021)) (node (lf 97855) (lf 8738253802859560) (lf 97855) (lf 97855)) (node (lf 27577895) (lf 8176261622958088) (lf 27577895) (lf 27577895)) (lf 211297)) (node (node (lf 79387) (lf 8947708622027800) (lf 79387) (lf 79387)) (node (lf 7614145052117128) (lf 17484844941356) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32004743344) (lf 15964432289812) (lf 32004743344) (lf 32004743344)) (lf 26212325400))) (node (node (node (lf 37032581) (lf 30107549740) (lf 37032581) (lf 37032581)) (node (lf 23800925861) (lf 30089959452) (lf 23800925861) (lf 23800925861)) (node (lf 111303) (lf 7895894745720904) (lf 111303) (lf 111303)) (node (lf 203659) (lf 8315629286219818) (lf 203659) (lf 203659))) (node (node (lf 10342373899) (lf 17072537792608) (lf 10342373899) (lf 10342373899)) (node (lf 46486161) (lf 7471615056047134) (lf 46486161) (lf 46486161)) (node (lf 65119) (lf 15346766466084) (lf 65119) (lf 65119)) (lf 201017)) (node (node (lf 76309) (lf 8949356815739920) (lf 76309) (lf 76309)) (node (lf 8740696625) (lf 17477328738344) (lf 8740696625) (lf 8740696625)) (node (lf 61198025) (lf 13490529011724) (lf 61198025) (lf 61198025)) (lf 204141)) (node (node (lf 10069194215795726) (lf 15413589071896) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 5984022775292528652) (lf 7472855227863094) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65399525) (lf 15964972306468) (lf 65399525) (lf 65399525)) (lf 17062862816792))) (node (node (node (lf 43855495) (lf 17068650459190) (lf 43855495) (lf 43855495)) (node (lf 10492233063875594) (lf 33317483548) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 23374361) (lf 8740320487450702) (lf 23374361) (lf 23374361)) (lf 205077)) (node (node (lf 10611334663) (lf 8736188997316624) (lf 10611334663) (lf 10611334663)) (node (lf 64309909) (lf 15414394388510) (lf 64309909) (lf 64309909)) (node (lf 54885) (lf 16797534316612) (lf 54885) (lf 54885)) (lf 206149)) (node (node (lf 55913093) (lf 7895062595801104) (lf 55913093) (lf 55913093)) (node (lf 5840188786643076100) (lf 26862449708) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61707947) (lf 12113433092108) (lf 61707947) (lf 61707947)) (lf 213919)) (node (node (lf 30107057296) (lf 13764315349016) (lf 30107057296) (lf 30107057296)) (node (lf 10892384785) (lf 8952248134058038) (lf 10892384785) (lf 10892384785)) (node (lf 66973415) (lf 13491876431914) (lf 66973415) (lf 66973415)) (lf 27700010012))) (node (node (node (lf 4758337233298133510) (lf 42768448) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 62743211) (lf 28476217372) (lf 62743211) (lf 62743211)) (node (lf 65385113) (lf 14527762571272) (lf 65385113) (lf 65385113)) (lf 215327)) (node (node (lf 9573450028423176) (lf 10877019896848) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 16930540702870) (lf 8741138678726686) (lf 16930540702870) (lf 16930540702870)) (node (lf 30726757) (lf 12253577372680) (lf 30726757) (lf 30726757)) (lf 221519)) (node (node (lf 3361483273) (lf 8953892301238288) (lf 3361483273) (lf 3361483273)) (node (lf 102985) (lf 15420031537196) (lf 102985) (lf 102985)) (node (lf 122599) (lf 11015017736206) (lf 122599) (lf 122599)) (lf 26210238480)) (node (node (lf 60117669) (lf 8951007156935704) (lf 60117669) (lf 60117669)) (node (lf 54891153) (lf 15421642156090) (lf 54891153) (lf 54891153)) (node (lf 33484820696) (lf 16791485081650) (lf 33484820696) (lf 33484820696)) (lf 13770109259806))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58c16275b48372888016684805201e807268e99ea1a788361b74c730f18a0e0fb4acf2a88acd2fcc43e68b4523688845668b44bb16281531729a2d030c0c210c401731e852268680162ab9a4a2709a2e1679a2631c85ca75a414f3248ea9005c15231e9a2e1219a4216d9a4e2f9859e689801628e9a4a0539d6912dcbf22208c01053c15268b852268683ce12d84360539a2219f8cc217284ba1899d8234e401716780166894c731489a1a0f385b216d99ea69382722d28d5a31f40170548c7a1219a421489a1a0f384b616c85b667a9a4e2d289fa31f8c7234e8e5a12f80162734c7f0548c7a68b84866908be627e843639a8e9a29b8b5e1bf9d7531ec5226859a1a0f3815210d9a2e31f859e68985ce1038d2631e8d5e1489a1a0f385b267a82721638b4a7625d7f0f38d2234e8412353c00e12f4c7f27181521489a1668683ce10d9d7e16785b268999ea31f82720038d4d75fda2e68585ce75f5d4b692853a6784c7f1489a1668683ce12d815210d89c227184be34f8d4231e8c7e68b8d2635885ce7528409757caae6924d4f1639d5a1024c6f31b8019148c15210d814e6889a2e148867e68d85b216d859e67a9a4e68982722d283d23539a16173858e3578c7a3499daa1034d4f68b814e688852219f851a68d45231489a3676b83ca1489a3668b84b605484360539a2214999e27579dbd148cd4e31c8d2268b815210d814e14b9a1612185222cf4d4f12d815210d814e6888d4e15a5dbf14b80ae68d9daa1044c7731d801976cc3ca103841217680ae68d852667844b70539a2276c84b576aca4614a9a4914bc3ca175840e1028a4602b9a4a14b99e112dc14e68885b267a84b601480666749dbe69184d276a9a1976bc51a68544b70539a2276b84b66749dbf02498fe64081a276ecc3630a815d76dce9e3ae8e6d751c69628288261b144b716c99ea12d8c2e69344b72d4814e68884ce6868ab663f827e12d859e6899a2e0a89a3a1a786de7519d79754c8de2104d5b31c8d5a16342a309c8b4a1a58a0a2098c821b1818e0a844b70539a221339a1a0f584b5054c14e68883d60549db6100802202499d213384ea7549a1976dc1520539a2276cca2a76bda4613a84d26749a1a0249dab05881a1336ceb63564c973258cd90a8cb620a88c8b3228ea5769cdba768ce923a85d9f1a786dd75ac53668d415316d9a4e0539a220f598fe16c99ea68b8152024840274f8a1e68e9a42209846e2f9961e75a9625054da2e1679a2616c99ea16d9a4e0f599d20199d3e68e8696282882632086c605487766918a2a2ad840212dc02213141536749d3e68e85b66938a0a16c99ea0198696209859e6899a2e32086c609c8b4a0539a22686815231c8cba3538e9a0a782a22d78186188861e159415305485b267a859e689827216d9a4e2d283d268b814e6888d3a35684b612f858e3308aae1739a3669285366854c8309c8b4a0f48db236e8c723208d5a32f8ea21638b5e184829d354ceba3545d9b3ad8d21765cc7e34a4e672738c923995d932a984b9757c56a3488eb635342f30bc85fd754dd6e69144b705484ce12d414f7579d527579d96764814d765c3ce7635d937638cc318b9d7d053c5b267a9d5e11f9d3e68e85b669388262829a2e0f59d92008814e1008a1e28a9a4269184f22f99a1a2a984c234e8c723305d93764809268182360655d9368b9d921729d7d764d9d216c9d5e11f9d3e68e85b616799ea693882628280761a59a2e68982722d285863568c7232e8db23a682a20a786c62d7818e188861e5835d8f13c9a19757dd5e762c5b6693458709c8585761cd5a760ceb635e5d5f6859d5e75fc59e6895d7b1a780a228d86d575dc8222099a3a1a780a228d86d975cc69e0288a361b75d6f2ad84c575ac8e22114cc33a68b65322cc8a3305d673ad8d39757c3ca16c99ea68b82722d285ce1638d5a31c8e9a7579d3e68e8a0a2099d632f88b5d757da2e17383ca2d285b267a82721638d5e31e8d2610d849a6908a3e1035d5b3499d573ae8d5d754c50268d474f0f4844e173874d753c236681474f1d39d4b004858d751c8de750c9722105d3f0f580a228d84012afceae34543f728180720fd41732af81721315d3b25a88da26a5d370f380ae1045d333299d2f3b18cf574aca2630e5d2721c8cfe3ac8e1d748c61a182861e4d15d1f02a8a3e1045d1b26189a231289421e85d173a58dd5744c98623b89ad734dcd20e89d0f0d6804d1d3ca3e10547431d3887e1d05d0b23e8331741c8fa0cd5d033908a773af8e0529cca7626e8a7173fc96220b836673ece0a73dceb23395cf325683662669cef3388ebe3905ceb1d5877d739cc1a27b5cdf23a89861f79cde24b89a5738c6f61eb5cdf1bd89861f787a5736c98223582ce187838a0c69cd733d8ec6332433b3418e523b243270ce88860c9416f05b84c5734c2ea0d583a1733c9820d09cc5732c1321d15cc71939cc30b58381059c9561f5877d057c15e059894d72fca022849aa5) (ReplayFast.packedGroup 6 0x25d8952202944258582921f386ae20b9d0206941472638676348401f051801e05245672a085652dacbaa2638b6a2dc8c12345458b0a4880a1624d2f2ea8d2b2638d233048c4d345cc4a344caea2bd89ed31fc8fe0cb4c7b3b18e3d30ac9920ea85212fcc35a070839519fc8be202867d2c9ce4e3948da92b9cbb22abc8f62a38bfd2a8cec63b04a5726185d5288c98219183520e049cb1ca89c338189bf3af8dcd20dceb2382467f20c8316176ce063af8ccd175c8ee148458b20c856b3828eb23398369159cbaa2638a7a27b8c222ba8c4914ec98e3048baa3128af62ba8bf614dcb6a2dc89ed14bce52341452b3af8ce1148c96e26b451733d8ec63664513193860a70044ff0d09cce13cc36a130ccf63b18cdd12fc98674e44bb25c88e2210448f2ea8b820fbc8e22fd41a72328999058c61e2358319054cbc231340c327e8bde299400b0f68a5603040070019a220059a1200284e669184ca68683de1388162674400f02381a1002c006688800a68d80166849a2e115867e31f8835001c00a68d81a6689801668483c60549a4e2838b4a003862e68684fa13c84fe6789a1669280ae1768a461068d223498eb63ae8d0e357858e0018bf20fc400f0699a260549a4e2d28016684800a68d83c61239a1a0039a1614183ee67881561308d423ab8d6212e400f1239a1a0699a260549a4e2d28016684800a68d83c6176858a3598e9234b8d4612f99e21459a4a2ab8a4600344bf05580ae75a84c1123c1a668981526938b4a0059a120029a360f184fa13c84fe6789a1669285da02b8a461629d5a106415305489c21449a4a12384bd144caa212fcc2e69143ef13c850a7579a19054c00a68d81a668983ee054800a68d81a6689801668483c612f9a4a13f850a1459a1a68599e218b80ae05584c23508eae34a8bf210244bf271800a68d81a6689801668483c62919a1613c850668699e218b81561308d423ab8d6216243ef30b9a4612383ee692448f0029a360699a260059a120f184fe14285166869a1667884be17680ae3509d9610643ef30b9a460029a360699a260059a120f1848e3ae8d3e12f9a1a13e84f26789a1602b85da0fb841912fc3c618b84da764448f0029a363a28cc10fdc21a06443ef34a8c423ab8e8e2b9400f106800e130400b0028016684852212f800b0059a120f1800a6858502146853614c9a226869a4a67884ca31c8d423ab8d1620d400b0059a120fb9a1a0029a4613683f5002c00a0fdc3ee6868016684883626f8d0e6788eb614e9d7e692400b0fb9a1a0699a260059a120f184ca688850e14499e26928aae2919d363488d263ad8eba3438e5e30b9a4e2838b4a0fc800a27343ef0699a260059a120f784f614a9a226928a4676c8d223ad8d0e20d84e21398a2267441a70059a120f19a2e0699a22115848e0fd8d0e3ad8d220fb9a1614b9a361599a1a1499dbe678456714b9a360fb9a1612383f63438eb668b801668481a6688845675f89be752452f0fb9a1612383f63438eb634e8d2268b801668481a668884560f185d614b840e1029a1a2708d4d147c8f62fd43ef0fb9a3612383f63438eb634e801668483c6146853614c8eaa686448f0698c7a68843ef68b81a6688867e0059a1211583e20f189ca686851e678856667481626918a06139856a12383ed159da2e0059a120699a221158565272da2e0699a2219f801668484561328c7e0fd456713881ee0fd8566123cd5234443f768b801668481a6688845620d41a70fd9a2e1698d7a6938d0e3468be23ad8e9234e8ea20059a1206999d212384f668684d62838b5a272801668483c61439d8112fda2e0059a1210f850268541a7753819f067802206944a723f8331123c4a62c99a3612385a668b9a426938be612d86825ba44a70058b2668d848e1299d8e6919a3668b86822c9848e6908bea10d801635e8d123ae8d7e18984a664085a612d97d6142865e30a8c52619448f10d9a2e0059a121239a1617584be1a086262f885a66934b2736083f768b8016684846669083f62c99a45360da360059a1263f99023609a1a67a84da1359a466749a0608d9dba06759eb68b86825834d8368b9d6e3488eb63438d7b0059a120f185a61689a4e67a8a0e01c83f126ec8a60cc44bf0f18d7a3608eb63a48d22346840e10289ba00083f10fdc0166849a2e0f1843e68585066789d8e13c9a1a2a9815612f8d423ab8d160fd85a267a5d8f0059a121369d8d760dd826785dab168833175fcaae75f4eab69299e231ccaae76048370059a120f1883526fc0ae0f189be10489ba27083ee3aa9d8126fc3c63488d263ad8eba3438d3e0fb89be76048370fb8c720fa8a0669388366915d8b21f88827465d8305584bd75fca4675f5d7725a884175bc01668484f213d9a1668d843e14b5d6b27084191b1c6961dd86c5759c15e0684eab7598d0d36fce3a36f4d5b7668d0d330cc422b94c931a588261b04c7f3448d5215a4c7b0f8801668484e213284e66749a1a288da46)) (q (ReplayFast.packedGroup 6 0x5bb960e5529dda3328ec633d9de1583cc122568976054969a0b49d6a3348eb2391899a5b687d61ee924279996dd31ed60e55296ea0528c7a76f96e5738c0e678e4c7b5ae834e256954a31696ee30488c6260905a4189e8e4909de65b59ce25b787ca31e9de1738c98e2c086f61f88c4a3149ce21e8875e14394422a18b3d7a3cc12552898279e96de7788cf63b18e3e26687ba5b65de3304898e778969a756cbc27565e7b2638b02312889e0749a15583d60e58496e5357c9921bd87e6357560f5ba960e5bb96ba79e9242231895a25d834e5b681861f5899a7a2ce427a1cebe338836d7a0ca6203986ae1ca5e7b0b783a67418c1279996de0e996ea05288c625d82de264905a41896d62989dce1b996da1d59e7a3b18dee1e5879206a8ada0e58c4a0d5835a2209a260cd5e7f25689760d389262029a1a5b85e7b372871a1ab96e279dc8e6686415326486720545e731d596d979bc6763145e6b2e28c39799c9922c081ce312889e6855e6376e8dc9797c9920779ce1796c80a20b560f5ba96125835e57061836d794c98626b89a6793c8020ed5e4b18686164e0467f0a4867d791d7067819e43039820d78fc52a3675e3b764820a3748eb232b5e3749697265c59daf15881ba0e19d3276b452f15881ba14b868d690d36a0d0837a2359dda3338cd63af8e963388dd64da88d6690896e78d88da5b889627535e374da898626b89a60ed87b21fe87ee5b596de03a9e331b9872578bc7b226093421fa96d65b796da03981ba1b9875606182021e59dba32945f325985f176fc8f225b898626b89a60ec92421ec89824d087ea78a96d65b796da37281ba1b987563b19dbd78ad3421fa96d676496dd789c27e12e5e2323f8bf5787cbb2786cb7a2fd5e172ea8bf5784c9725b686ae5b85dd31ec8b3e2a39dd135acd6a321c01a38e8c85686cb8e6865e0f0b38315782c1760965e0749781865c65e0348e81865a85dff09f836977ec9821999cc177dcb063125df3202827e20c5def5b6819e06187d66a05deb1f596d9778c9827785de7231898229880e640b87da38f8e463b18eb233d8dd21c9886a0e0863e2488839778dcc2777c63e2485ddb0b3862275a5dd72e48b9a22a82e65a65dd35b59dcf1f396d935ec6f635e5dcb14a8ca9771d562552898605288f226b89a60ec91fa15887b24d087ea553955655480e67648186376820e32dcdae32d5dc33a28cad76fcdee1e55dbb3b18ded0c7c0de039936d0c3c31e216830d690c96e29893425b5561325b89860ea9611248c98e690490b248890a0da5db33a28da1750c816750485721688561795daf06187be0815d9329888ce03986e61f18725763cc5e5cf5d833199d7f318974175dc8862298bf575bcbae29e8bed20ecc5a5bb46cb1b2883975ac3160c6827e0a480ea5b896d6754c81625c8b8e7545d432dd9d41757c1ca0f05d0322f9d01686c81625c9a19692ca7a2de8bed58ac2925b884bb2de84b9583cc5a5b94d837358381052d60e05289863609a4a58a8bc23049d5b19b8c4d753c2920da5cf725981863349cf60d95d4b0af82ae01345f3061836517bc5ee22985f174ecbc234a5627239832d210c8162e38841588c986584414b583814a5898c665885d0704a9d0568dc9866915a2704581060135a2323e832d587cebe363561720286ae20a4d733b18d71584c8f226b560b1b995333b18e1621c54432ed8bbe27b534326187f623a89a537ece9637e52230388319360d442582960e360961e54c888205296265838c5e0519629360d60a0529626583944248895327338d023a58dfa3199622261898225b8d81488d60a0529626583860a688899268996220ea83ae4889342510896e26987f6585819e584801e06180e26725a23510960a68d9532688960e587c8ae0b5814a589860a7338cf63b18cca319962223c88da4d0961e740c2920c55ce72618521688d60e0529626692962a2638c666885a4b0528c5e5895a37510814a589960a68d88ae689962223a88f223696124d0961e0b4861220289620a483163338ebe381882e1ab9615691c80226c5a432c18c5168dc9926889a270529626319960d688c5225885a1b0ae8841685c7f21eb59eb2ec8bf5678ca8258689ed640c86a0c458ff0388311586cad23068c3940cc356013502f23087da26644bb20584b93aac81675d4d0b36b8d09052d60e2de84b6052962a40b9032318962225b898623b8a8229e89a62fd8b222e99ce630e4ea33ac8d753a3ce463a2ceb23344e4f2eb8e0b2e989ed360c9a61ec88021fa87f6488961658696121d581ba1b9879535fc18623480e21b998de0c688723328ec63854d7b2c087a131ec99a308cc7a33d4c1f3088c1e27b4d672078c1e2d34d5f07387a5354c8162104d4f0b58a2114bcdaa14b8385351c81620e4d433948e4d052cb7a2ea814a2fd4d3f0d38369052c8ae23f88e223b88f60524d3b0da8d2314a8ccd13cc3420b384f20e04d1773583152dcc2ce288414b588961e5849342) (ReplayFast.packedGroup 6 0x557864a303897e19e96ae2e89cc60b58cfa33f8d063af8eb23948d8e35d8eca18d85e631184b231ac4062b6854111ec32a052852e2c685d61928c0e0d396125bf907e42081164958562039868e3668d9e3688ec63af8eb23628ce234d86321608b7a6868e165cb8a5a258847a34f83e609f85c1175d6d25b28dee25f898625b85d6269834219583b21fa923e5b19dae5b04b1b2c686023188c692c6c91a746895a25d8b1a318970655988c2760899a38f8ec633d9cce31a5d831f39719746c64a1908c6b78796b52c6cc6a2568c62424908e2c68976158902e2c9868d246cc625b4452f0ca814a14b887a220891a39fcc1277d4e0778f868d246c91a23a8c7933ccdae33c491b2469d8239f8e062369e4a7718c5e4e097027469731771d3865c19736746c0ea675c9620a497230c38d2234f491b23c8c7914bc32a052852e792891a3b0972267596ca0d38ece74659d75c89e4a25d8c665b3834e3b395621919dc5246c14a0ca852e79299d6773891a76f96fe5b2955e4df88d203a82ce0c69cd62885dcf7608e0676fc96e79459d73b399d575fc96e69159d7052832a14b9d822649e4a381896e2699a46007819e675925a5c59382037818667259d70678c5e4e197064979e0603a8a6215899d62cb99c5756d25e158925e1a38da63a58cb2791452f0ca814a14b972275f9d5a3b096ca0d39d1a1869739746cec25b2955e1918982420907e304898e2c18c4a2f08bb62ef96ae76f9cc64959d1a33d5d5b304898e25d8c665b395620d38646771860275696b1771d562421908a304898e2488b0619b8c4a5ac8bb62ef9cc676f8cf64969d1b3b185627465dbf1ff857a2cf8b3a2a19d8f2b489ed75fc32a14b8ece5c85d0f2c29e5d5c8cc7a3b0c96e4d04c7b31e8eaf75f973931ecc66763452f0ca814a31e8ec22638eae5bf97025af896e14889a6584861a0d383b21fa954e49196f6260864614b4eaf3b0898e0ca814a5c8896e14889a658483b21fa9dc626083423ab96ce49697265c5864676b4eaf0d089821ec861a29888ce7308b922f09ce27438eae7319d6b33d8ec6746cd9a1a34eaf5a98eae48e5d0f158923e493923a1b98d4e0b58cf633f8ec63ac8dca35d872611185e5738cc127775cc33048d615c8cec2304898e052832a31e96ca5ce861a2338ece55789821918b063128b922f096ae35382d633d8cfe3b18eb23668e1e1a385624959a1a79e972e5c8880a1b98871690c7b65c44ecf3048dd53b0c32a31e8ec25c08c5e5c14ec3052832a39f834e381898625b89a658487b220087ea77189821919e36317925e5ca85623abc1ba7384e7f5b38c5e5b44e07763973937bd6ca584954531edd82246cc122468c665c0491b319891a0d38d622f0895a25d96b21908dd65589cc233d8ec638f902e31e9e7a4964dd72638b0679b4d632639df531ec8c22568976319899a1f0972531acc625c14b1b045925d297ceae358491b31996cd1dacce63a2830d0cacc7a1da96e623b896e26189a61ec832a4da8bce5ae834e4169062052934220087ea5b5924200796de5b6819e23480ea25e896606187566378c6a3b38e9239f891a2498c0630396ee2ea8b6a3128b1a2fb491b1d586e625e8e2e38a8ebe3b18dce37c8dde1c987921e18a5e2b3476b0ca8c7a052936a25689765ae834e38196ee2638c122ea8c4a2b68b025b78dd623888f65b896d61f086e6069876a38f891a3b18dee1e44dd72ea90624168dd5381d36a0d38c0e3b0969a78788e223d96e25b59dce1dac29220288ca25689760699cf238f8e423b18ebe38a8e06249882e1da96d93b0cc0e4da88ca256899625d865e1838ba20b49d6a3328cd23b18eb23b08e4631181a62b687b2774857a0f08d8163ccbaa14ec8fe786432b31e88fe4169062052853a0ca96e6261896e17589a658483b25529e2e490453b23f8539375cb6a2fd432b31e96ba05296ee37592420ca954a63c88fe6909e1e5a65a432308662303895a25d834e0b58ba277e8cf633e8cfe3418ec63af8eb23948e3e38b8e1e3b2899a79f8c461ec87c21d489122b696de21c898a1b887a1375cdd663cd6d663bca8e385560f2ec8bfd385cb7a12d4dd72568976230902e03987da3918eb237488fe41690622de9d6e2fd84b62e98a5a6789e121ca4d8377b92410cac8fe4169062045c3a60b7899215e81ca0e583560d69a260ca800e09441070e982de264857a07282620e5810604583567434c7b05296ea31e960e5b9896e261936a18888d64d096d603a8d825bb8c12690954a0549a465a692420078b9a0b498f263b9d6a6808cca3358ec63a58e16375887278a9d921b889a65b788822c09d19360c14a5ba8c7a58396e625b936a23596ba0d3897e3039dbe691954a77682ce1988d8176fd36a05293425b580ea18892420079dbe78a87ea37296de5b6819e3b189661d5818638a98de2495dbf26189a623696e225882920c38cce3af8ce20d981865b65a4726183ae691560f4da862223596ba0d38c5a))) (q (q (ReplayFast.packedGroup 6 0x10d9d020b482ca6d69c8e15b8d562af8a5e0fa858e71685aa72a5cff107854d73cdcd25b8442710785fd0bcc4260bc5cd325a88da21246e315f8e423788e3e76e88de2a587e61d287425b796da1b886aa1d587961df81aa7825cc767689565b65acf2f88831685cb02678cc1231259031d587915b1cc1279e56bf25699d93aec12e2a68eba1d24eb73518d522a2824d091c2460fec8e20ca8b763ad84b62a284ba25c83f93b1cd4635482be1b54eb72a684b50fecd46093c09e1b5424751b936a5b888be25882923b18eb6091824e5b683fa26696e60eb87fa55296d60b393671ab83124d8c5da7964eb73b1946e4da96e20a4896222f832a5b68eb604b96d61ab9e5a3838e127458c96640871d40bc41e17b47275af87253b1d46e4da96e225888be03296da3ad824e0fe899a20096e50fed6da4da96e20a4896222f832a3908a7679688320fe86ae2d496d63afc8f62a687463aec89e2fe4eb751b936a0a4896222f832a3ad9e5a3808e1229d9d2e33c8e4226696e60eb954a0d082ce3acc37e0d981aa05d8eb13adc6aa1ab8e9e5b54eb315c82593a7ca9a1d043fb0ca83fa12b8a9a0ffca1a1b343fb0ff83fa7674e971bd87390cac32a51b4e9318393613a1ca7a67848e725e93650aac8e60aa44f326084f1162c9621624e772649cd1398c80a73f4e5f25d9cf1396c8b65b14cc328e8cc135ec7e235e4e532629a1538ec97640b4acf27d8acd1b1ca021b145870f4858536bc4527474c470ea94210e1c9820e1440b0f28409163c3d216345930f48591104c3ca104441b0f28419103c3ca10346bf1a586bd1b0c6961b0479725e879520cc80a20c482b20288290e3c9820e3437f260837d0e2c9820e2479f25f8c451e6c97a1e7479325e87910fcc97a1e643c70f183f10fac3c60fa4d9336b8d9133bce5233b4e2b3ae8e2931dceba31d4e233ae8e9d36dceba36d4de73a58de532cce9632c4dc73ac8dc5387cebe3874de33af8de1365cec63884d8b3b18d891bccd961bc4e373658e75370cd963704c9f38e8c9d32fce9232f49cf3ad89cd31bceb631b4e333ad8e85273ce5a2734e2f39889cd38ace5e273492738d8925389ce322494e2338a8925387ce2e24948733888871386ce2621c4dc73878871323ce1a21c46f337186f1006cc8e0065a1b28f84170f28415684c2d60e0c9820e059db232899b25d89995c8c98273146cb25c86c9583c8fe5834c731f89d0d248cc12248452326385212d3c07675149b30f38c711b3c69e1b346db1a786d9207c81e2d3416f0f7816d100c3d610044330f6843126bc98626c49ab26189ad269c98626a484b26189a5205c816212483f205883d211c81621146d31a786d11b5c69e1b547a726287a526dc98626d44c70f784c51eac98a1ea47a326287a11ebc98a1eb4c572638c55312c98e3124c532638c51005c016684439f264839d0e5c9920e5439b2648399313c98e3134d672ed8d6505cc3de05c56c71f49e815afca5a12d56b72fd84b675b8ba667843a326483a14d9c37e24787951f9c6f61f987494d8c2d2069c8ca25d831a3a381a53b2ca8e2fb413701f81351b2c8162e186c939fcc120544def2b49441293ca4e2a74deb5878cf9300cbaa05142ab0cb83360aa9a252fcc9922fc46df23d90622a387f63008bfe227873a1d28a2e02286dd374cbaa2ff4d8f3948de935dcb5212d49bf1b99cea1c789be3784d630b9833134dc9c21c64cf734e830d306c9820b38381246c9620a48d3d14bcc1a30589ed0c7c32a052852e0c7887a22088fe23888ee23d8cf639f8919341ceb2374482f202829234f9cfa20b4cf75bf96ca5cb937e338c0ea18599d5246c91a1858c624e1491b2468c62771431f14b831e334cc122c6cbaa35845d71a39db20c6447b2b59d8d0c7c31e63b852d0c7c52e0ca814a11e8b1a1758cf60c797065cf938603a9dbe75f801e0679e06672431f0ca852e052864a3419dbe25b832a052852e2c689922699d7e1ec9e1e33885620c7868e3688da63ac8e963348cb2083818678093725bc82d22348319338d1a2491924a48e88d203a89660b499d60c692523339d423af827e3388d3d341cb1a5bf937e03a99d65cb9d4209f830e3338ebe3388d3e259971133dc32a14b847a0528b1a17596d24d996be5b280ea261896e2699dbe75f87b2007923e5b0819e1588186671820e2c78cb26768e963108da61a345d717589192c6c6021859e1e4d845d72568c625c1938677180ea750827e5c8447b14b832a0528b1a175847a1808cf6261896e2699612200819e787867a5ad923a7808e1619285622cb9ac133dde1e5ab447b052832a14b8b1a175847a5cf898625b89a658487b220095661919d5911ec14a0ca852e2c685d60d3897e303864a11e8d06261896e26988021fa9e1e067867a34d85621a38d9a3b18cf66b381867809cc65544d37493923a47e924a73189661d58cfa13f8ebe09f8e2e75089262029251341c64a25f834e5579e1e5ab8d06731855275a4d07) (ReplayFast.packedGroup 6 0x2a6cde633a4a8b12d8a9a2a286d52afd36a22f883635d8831297dace0c349c33138c4a18f8ada0e283f225dcdfa340476306a8201174c0d2490936a1748ec273496e25b6946e06782920618761239c91e1df481f176830d1f9c66a10947932ee859a20747635b896da03492424da96d603887d21ab99d26979af202086d11c9c9ee1c1c75e2bb87a11c0c9c220a462733f8df623945d303483c115bd44231243eb21a871d0c1c6f61e943030b486120c642ff1b98795096ce2a39b422302286d1034c0d21ec82220968eb10a3c57e04b8a9609982621d0809605681a1096d6da08880d21ec936a0eb954a51b82ce259896e3b082565b596ea21288d223696e20a48a5e4d9425723b8849088c0d21ec832a5b9857e5b687ce1ee96d65b7812e2a587e61d088de08882660259d9e2898b41088c0d25b996da1f396d61ec832a04b8a961d087ba5b7857e0ee8d5e0738762096809606841c73798e0d046c95e04640d30348802071411b1ab8d36796410b2369ce5034c0d2036c7924da40d304281c64da80d203296e67318e463418ace51b40d3036936a03483020bf9a01034d6e6042936a071946e7318e463418ace0c280d1042d36a5b988ca07180da0ca905a41882567318e463a2828e032810a04682220c482c60b3954a2fc90320e5428f5b982560a396e20fe96e90a3d6ea51b895a4da88ca7318e4229d832a20c9e5a2d486aa3af9a2d095d6ea4da827e58a946d091c0ca1c741c7071896e03689ae071c28e17496e24da96e62328246036832a6ce83065ba86125a6946e5af8e3e3919d2e3a281c655282ce09580ca0c441c70af905a41881c50c1c28e0369b3a17496e24da96e6232832a416906251b96be3918e8a0c19a060c4810a0b182ce5528bf275243074da96e6036824617496e251b96be3918d0638f88ca25d832a0c189722388b823ae96d665b8d461aa83ea54c871a2e48a5a2fe43eb5b58b8223887063ad9c290a3d36a5b988ca25d8246036832a0c28302681812e5b58626184946e5af828e38f83ea35581e610d857e15b9bdd0fad96e10d8abe76583ea6de849e1209c2a6e88bda68686ee54c462709f85d25b884ba5ba45d35b9936a2328e2e1748246254899a3908a766b345d35b996ea1748e2e254936a23280da0ca9a06266812e3908e465b58a763418e8a20c83122d4886a1c945d35ba8e2e5b98952202936a232897609180da0ca80ca0c1899a6ce8e3e3908a7620c9e5a1aa8a0a3a796d61c095322d1862617485a26fd46270ca84362d686260538d85095c342397837e05d81aa0954eb325b89ad3a0c8ee26d4e2f4da829251b4bd71d587950a0c91e1e5424770280db03688024da82465ba8282036946e5b9895a5af8e4239196ba14a8d060d3836a2b3c8d609f82925b889722e3877a20588de1aa96d61c786e61fc96dd0a0c0da2008281210c6aa1ab96e22e38d450a0d36a0a0830a1e4d46e5b9895a5af8e425ae852a34f428303688020a0477b09f88410bcc9660a49d021ab93610a0c0da51b936a09196ea5b9895a5af8e4214a80d20bf8eb1034d6be3918e8a3418e423788e3e76e895a235905e4159d020c596e209f828e0a089722e387fe1fc88165b596de5b686aa03486e673a875605f871a1de87923218e822b341c33218e2d036d46e4da82465ba88d60368bd60eb896e55283420b381c2184969a0bc8c1a33f8e8a0c4827e0a496e22368841070cbd651b80da09196ea73c83ae552936a0b388d60c68cce29d832a258829279681c204b9a2f5b586ae5b64bd751b936a5b9895a5af8e4214a8bd63accd3e5ae4bd74da82465ba96e62f586125a6946e5af8e4634183ba03688d60ca905a418827e0a496e225c8b8e354881621f88de1aa96d61c7872a1b98be65b79d7a69381ce1e985c2042811a1d885960134bd74da946e5af8e463a28d0625680da09196ea235832a069830e21a827e0a496e22e389722059a2e1aa812e1c796d5036d46e09196ea03683ae5529cf2297d36a0b3834226080ca235832a20289620a481c274086125a68a5e5b582f23068cfa3428a7679688321c08bd638642f318f82f274e96ed297c96e1b8c8ea21242f319896b9070c3423328cce74b852a3ac40db51b936a09196ea0ca905a41896e60ee895a5af8a5e5b8897207086125a68b8e03682be071c2f220e40db4da830a0ca857e03281e610d86e26d588165b5856e0368d562af83ea75e9b4d070c32a15f8a5e5b8936a51b96e60ee80ca09196ea235905a4189c8e0bf96ba0d38e5e05d825a6d681c60705c8f0ca8a5e5b889724da946e5b996be3918e8a38f9dba25683ba03282465ba88d60c5827e1b88b8e35488825b58c5a5bb8c127998c4a5b78ada1b99e721e45c5b28686d50bcc2ee19c8bc20bc8e76070c1c27524b572378d51297d36a51b96e65af8e463a28e4229d8e3e256897603282465ba88d6079832a202829279688321aa80622d5857e29783062f595321c096d62a58741297d36a0a4832a)) (q (ReplayFast.packedGroup 6 0x6644a4702b8a4554dd64254d86565925e9b02b8411291ca461045e9726189920ee99517a4c3320ee5e8f38f924322c92417a1cc6254f59b729a99af38d8d31664c0b6078446711999b6669845e662446f23f8bfd119c46e66b8466661446f115846e66447331cc9d797a0d14244f804d79fc8e225c8b7635146df2be86fa1e8427b1ef86dd05ac27a05a804d308c85221a899a308838179ec08a28687361b556c3020814148fd23e51a81865b0407b01c807a01a9a59780de025194e5732d8e55743c8b27435e73061820d79bde6e06381824a15e6f475818a52d5d2b7a18cf92e1c9722e19d2a3515e673339b4314a83612aec1722ae816f05b894d0ddc4da6d04373259818e0dc43630d8890e0dd5e5f25c8ad62e18c39792c3f2791c9062665e3b0268815178c3ca0f485e1244cd0237e8cfe26081ba1b98dc6244879578dc6e63715e2f23583151ebc7ae1ea88a225183a120ec83a7405e2b1f88b022cf5e1b5528a69784c4e6710474304b8741782cdea18c42eb0d582ea0e6428f1ff828d781c1861ab9a59760c2d27605dfb038830d345c29222f83423455df706181c577bc8ba23393d977ac1ca0e75de72c18b35778dd1621c467f25882d219f430323580e20c05ddf1b99d256d5db560e34d170b58d1668447432a587fe1d05dd32319dd1776c2ce3458c19775c2d60b49339774c8ba2359401773d40623298cd771cb962e6927d76bc2d20c55d971ab9e59763cb962e697bd760c2ce5615d5b1ab81c5752c7ea26b5d4717b85aa12856db2de88ee5ad4b7f12d889e2df874a5b68739750cbe26b45d3b0b3836633f8be23a29d01747cd3a0c45d1b29e84b5382c8f61479d6e3825d0f308924173cc8f62a38739731c02204e5cab23b9e1d723c7566d6cd963374e673708019033ce660338019096c25a29b5b5725d87995bac92e21256e337b8b3904dc0ba04d56df3448c495b6c08a76756d71a9894d552ce36006420b039820951bcb025bd52432548999360cb021e84d5f2548e392f6de1e519489374b8365036c1ba03683f11b7c1ba080457f06e837d0d9c35235741330378e91034c57e03488f273980d215f88f20ec83aa490954a51b83425b6896606181325b587d21b7896a73487ea5b787561b981ba1e58df214a8de20d98bda73a46df15f80d20ec92425b681325b587d251b818625983aa552834223c96e20c7880a22d86ae398827e25b936221296ea1fa96de1b989be032889104cc57e03483b2490946e5b681860ea954a0d088f24d0831e1fd81322a5896a1d0874a5b886de1aa8d825ba827e22e8e616d3cc1225983421ab8e6209f9e8633e8dce1c6872a21a80ca0e0833218f88a63135acf0d09df9693c3420e05a2f06e82fd071c95e73a81c620a5a1b3658ddd65bcdfe34283855bbccde74b9dba26ac9aa0df4893034857e0ea954a0ec924206e898223c89860cc88920b1862528bca2e1b3457f15f9e7603456e738f89995aec2e204f569b2b586d558ac6f61e842ab2fc82a926ec3420da457f5b9857e26e827e5b596e225488b25b687ce1ab8d7537bcad637b536b1d58d954d9c0961b4505f229832d26ec57e5b596e65b8895222c80d25b687ce1ab899a38f8e423919dba29d8d0620a946e0c793625ba8bde316872a5bb80ca304905e312888226e53632a48e15418c1ba0e1505f2b68b025b7905b1b99901415c8fe40cca922ff41db0e881d707581da01348930348d820cc82c62249dd63714ebf39a8a653adcc222664eb33048e9f2ea8c49360c87e228833115fd6e65b8895222c946e0c78a9615f8eb209f8e9e5ba96da36087b21ff899a490819e39081866a18a7620c8be669d4d8351b828e3604eb303481320c9457f51b831e2a580d204c96e65b8895222c8eb23ad827e5b6857e49081861f5899a390852a0dd457f2a587fe15f874212b809e3aeca367674eb703481327424eb323e88a20b7874a1ff83bd3a7ca963854e8f1f58999392c8a60cd4e2f37e8e49361c2de0cd4d777968a76390899926ac86a1e545d31ee99010fec6aa3af432b196835268440db247837d034d36a0349242174946e0368d7625b8ec25b589aa26b80e223687b21fa96e25b696de25881861ab89bd069c8ea1fd89b5036d6e636180da4da946e03492425b996be3918d060fe96ea0ca96e225c895a232827e1de88de2e396d620580e21aa871e1ca886a2fa81a50fec32a0fe96e120ece8e5af432b5b9946e17480d238b832a5ba946e4da96be3918e8a37d969a20e8e5f3048abf2f0866e313432b51b936a0a4895a03485d20ca8a922af8e465af8e2f1ec8d8137dc2d21849d01361c0d277a924135dc5d24da88ca23596e629596e9272c6ae25789ca7964d5f1988c19355ce8a189419b056819934dce4634187290c1c7e20c14b472a484b5210c8ea26a45d303492424da85d21ec8b465b580e2234946e0f0899e26887ea5b696de061896621089bd2f6c6aa09f883d2eec86a0c64b4717480d21fd83c12b3c786) (ReplayFast.packedGroup 6 0x2a58b35224c89238050c74189c821399c75418c4ca1369c953abc8fa1a786a22a59cc93a5c186696458b2f0858936bc6624184d831ec892a36087ba1f39125360d13a1f091212fec69e1a8812a23e873d2bfc7f227c4a172858c663189195285d11a316911d283dabe6b784d26ac49f31a986a2360492b1a786a273c489b2549e8a4904897431887b23f9e1d1cdc49a14345eb23f881a1a88bb2162c2e622a45337438381146c69e79f446744086ae443445b45391361ab9179115c61e78b443f1f88e9510ec96a20f440b060818655443cb22f8589090c8f2148422b2bf8af227b422744791163169119087c41e17e42176169852316985507cd7da5f48c5a5f541a30f28dad04dc22e04d407300981a101ac06a07c80720be821e16c85ba0ae822666c998e7af843e1cd81e665a822a08598fa0909945089c06a01c821e16885b254e822611699726599952115995d089c992263867a226889601a807208785a217e841e146853254e82ba16e85b20be898605282260ef822a079840a662868a661440b1cd840a63a993e090c05e090440b132868a668422710e995101cc1f201a898e264892a21e8226119859e16985a23549ec665a867a17a85c6652995265580721cd83c63439d9a10280aa02b98e266499311cdc9f22848a0e66f8096767446708981f201a8896263898622689920ee8466024996a54e867a17e841e146814a100995e6568a2a1349979119c98626483ba65a898626483ba225898e226953a19e85fa107851a0529e9610ed95e1329959089c1f201a898e261899224a887a10d822616c85ba168808e0ee996610f953a19e843a116846610a96c21cd8d460b0803a003443f7b4843d089c43601a898e26189920ee8226659861a1858a16294d416318940d285c89621e8b7a2fe85c2143ca1e11ac092100422707c859e089443f66399aa1189eca63e4227263899265a9952659867a10f85ea65541f301a8896261889a264863e65f85fe17d841e168953608781f218583ba659421f261889a264887a7a9832d07cc98e07c865619193b907cc98e264932e192933d01ac06a0898eae089846a087806a49581f2261889a264887a16c83ba7ab83bd089c46a01a8986264850e0899905143c46a2618992089846a087806a650850e1a09945143ca52285993511ad8f6087c06a11a821e64c996a659850e1a2995d087c986264821e5a5822708983bd5a5c21e11a806a6489945087c46a01a821e3abd9421a2993d087c9862648eae66a83be08796953abc9862648eae08783bd3abceae5a5c98e264867a14c85ea167843a128814911ac06a7b6846a26189920ef82261a09941294c4d613d993924ecb4a16441f307c893a64d99861338526660493b13884d664f852666741f3641991e64584ca149991901ac1f2294806a264898e24e969619e8896226841e17e859e65d84a12fdc5ba2fd56972638986264887a19e9e1e5a58c5e318968d5a5c98e26196923199695294c1f26488069090c2420f1493b01a992224e4a17261889a264887a16c991124ec06a24e84362638986264887a0ef83ba19e9e1e66e843a1168a5217a997204a85c22858a9d66ec89a21e85b2649833124ec43624e8986226899224a887a11985b616c8c3a28a83ba10080860cc59a70d48c1965dc98626483be04983b9649ca1e649597326189920c883b9649c49e0218401124c4927b35923261889a264887a0ee9e9e76a9539644c3ba7a7833154ec896263889a2649ea101ac06a6498682648406b01a925711a99aa3abc68a66c446b1a1868266942430299912347406b54e8986226899221e81e60908eae01a92567a4889622685a211a52573ab898626499b263e8462029925666e8a0e0f183ba34782fa644cc9e03b5257261889a264887a16e9e913abc896261889a264887a0ee833216c85a2663846b17d997d07cc1f215e925665741f3644925665798f611a81f265c8b2e65d8896263898621e99662ff8bea3ab58f7644925665798f665a9edb1a0996563dc896263889a264867a13d850265684d665498e716785f9495c68a659446b26389864978c62495445b116846a661846263a446b11a8456639445b669998a11698f57b5cb6e27b5ed366c84566635eb353594da31694dd7a9c3be08a8331666d5ba1ab95ad65fc98e2649eb265f9eaa665dea6571597f7ac898e264956e5dc8443198974510ec43a669998610f999510ec43a65f8456666443b110843a6625ecf29480ba10c5ecb7a799697b1c98626483b97b0c0a603d4d5b0ce879d291cd5a2915ebf54e99697aec8c26075eb72d28b597acc9927ac956b195865219295697acc98e2649eb25d686465625eb32638992190864e56a553b26189920ef5537263899254d898e2649eb254e86625985eb32638992191864a5505eaf087833114cc896263889a264867a14c85f97aac666197958d7a9c65a5f65ea319e850217e5e9f261899209083bd105c0aa105599326289920568212)))) (q (q (q (ReplayFast.packedGroup 6 0x2fcd6e0538b59002c00a10c80be22a4a4729183c57bada521059a717b1c02e008813d76bcb4a163416b1738169716c65613c56bb1819dad1b8c7fa1b852230ec9621322c8d24884b6325587d6676481f2078c4d1fbddba74b83427b1462f25987de54e827e1aa9c5a0d841cf1fb81cd0cbc32e5ae8325105c2722098b4a0a78c8a2d84337254895625694fd05add9a3368416271858d02ddc026ed862e6fb40830cd832e02d808205a5ecb0d482d6196838d74ec9f628f871629a489322f896274e88927aa5b4b1ec85316a8cbae2e989ee14d9ee9695cb023ac407b01e9b4a69580766a85b4b019806e6d25e4b6e29b1e2099b75791cba2179593b73b99d926addba74b89a9251c97a2559369228c9723048c391e6d93a4fd41cf07389460eb892e24d87a622883950e2c7ca7bd879a38f83896d5c2de0ea839d015c05627d87761c486bd3a0c8023a05b4f0a49dd967ac29213c59170d486460e1556b4268f9f0b98bb23f048532148662191984d214d7ca19597f90e2c38a0e1885a7b240db76e9d2e036420b15882091e6cd027928dfa214879936bd56a3e749470eb894504bc7fe04b4c4f22d9915308c8b66d342a301b82a1244c7c624442f322f82f126fc7b626f49c3198835206e87ca36b8c2279143f32388b7667a437f06e837e0fc490f313863e06e87ca243885a21489c22479b557bdc7ca2a156672a384b548bd22e03896657bcc0e259b49cf2738b597bbc0de7bb4e9303a8e917bbc60e0c65eeb2a084b52a1ddba74b81ba0a0c38a0e1886a0a04a7f2a18a7e27b56d720696d57b9c55e0815ee30b9821d7b7c10e358445779d92a5044c11274244230b38455031c4220315edb15785620525ed703283311ceca961ce5ed306a998536dcdb639b40db06e80da21a8799791cd0274b8dfa38f9e461e5490f3128c4e2b6863e7928386243891e2668e2e0fc5ecf1f289562668e3e74b9dba7b14e8f2558e8d7b2c90e2665ec71d589ab06e89a97afddba38f99d9792cd0274b8dfa38f9e49779c57a77946fb1be8e511bdc6f67734c5719b8c5617f5eaf10a80c5359cada151433b0ce838d344cd663444e4b2208e497aac29220c5ea705d82517a8d7ce1969769354cd5220588de75e5e9f2b696957a5c05e28183c57a4c6ae4515e6f182861e4e75e5713b9be51b6ca361b65e2f0b5864e0e24253094826606a87b21e5556b195956968dc96e68d5e2b2e387dd77bc5222208d29773c1d22c28e51770c6e61ed871d0dfcdfe342837d76ac80e20486b71ad81c104bc89e2208a9604b5d971f3981d283cac628384de13a9c7537acdea18d5d8b78f836d751c1861ab8e6174cc5b21284907241836d743c11e0ac8325273c9ce3a65cf3259818e0db454f107854d659d9660e15cd716085c1732c35236b5caf060836d725d95e2c087ea24b89321e8889e312505b1ed9059716c756696ca9a1df4587336858568bc61e7764b431ff8b415bbc1ba1d596ee0db59bf33c8dfd66ec1862b3990566cc6e625d44431998441668c6ae66859ab32d8e11668c8ba2578829667c6ae72b599379d98d125dc1ba1d58975289ca261b3598f2e29ed51eacb0a1fa87a9662c7ea734596f0d4864606e996e3aa59872c287a925dc38a25d997d660c7be73a597f1ef87953aac7d21d59a2d1f7c8da3aa473f23a86f61f7873d65ec7ea5ca59771f4820d65cc83620a596b10784a1659dd32081595f2c087ea7529d8a212485f260885d5a5cbc2312485f1d581ba1ef96960df885e3878cf935acd6a163595b1d58f99655c65619397bd652c57a151412f04b8749640c75676e8d962179901651d9465f48656603594719186626184bcb27889e62f2905d4d4c49611a51bb4d480e646e44af1b486ce75e808a28684ad18ecb1231243d30f383d218e478b2ad84c51e0c7822418789650d942198865a5ef594360386665d4472f1cb9c5964fddc2080593b50286ae4f9446b28c846915bcb0215b4d7b2c281d21ea456f35e9e2a250875e2a1856d64dcd8a18d59331f398851d8c0ca1d859231f89921644c41e751556b19386465d64f9f55a8f9e56a56971d581ba0df89761e5416319182ce6699cd6058454f2c1866e153505f1a8881a22a4c5714285023154fc7220905d031c2e20314fc30f883da17e474704a96961d14f9f19199113e6c80a2578e1d1c0cfc23f1804d040cf9e3e6804d03fc7021c6400303f800204059232c29629647c66e2f082e6109591b192864252a49a70bb866a0e749471fb89a621f88861e989460e559172579d95644c642192958948fde6e48f59072599e55272c8b6272411b22d811963ec6527aa49bb7749dcd1bcc95a26e469b1a686f15b0c98e5b04137122813563dc8d677b58eb23b9e1535ec98e35e46c701b86c535dc8b22548d7510ec8da10e58e325b82551b2c8de1b256c320686a223f8baa22a569727889da2fe8a9d54ec8da25a8d4554dc8b623391714cbc4961004bfb1ff8bf91d1c69e1a888fa1d15257) (ReplayFast.packedGroup 6 0x1880566f18a1e143840269a809a16d87766c99bce1188b4d015c05e6d885b20fd99f60179b6274f9bbe1c480622809b260a89a6a015846316d9bce20989390a8dd3e6ef8a0211a9bce2098c9236e9da20a88b65053c3f667d805e6d88ac66f29bae627814e1439d3e6f19bbe16c871211c9b266ed83260c2934d053c05e6d885b210d805e6d88ac66f2989e02485b66f389fe0fd99f66c9805a1189bbe1b688221679bb26ed82722d2830a0a78cba331816a0539b8e2d7848675a493b6ed8c821b1c59e6ec4463016805e6d885b66f389fe6ed859e0c284166ec43f70179b622b180866499bc627d83f66f2989e16d9bce11884361209b8e6ed8a3e2f98a6639a9d9a7a69b0a084c212066446316d9bce6f2989e6499bc674f9bbe16785b26ec9b266ed8b4a01d8be635b870a6f0823308c9be50fdc05e6d899266f189f602192be1258a3228d9bce6ef837669a859e16c86c50ddc22e0dd405f13984da6eb84ee69a805e67d83e708b819d0dddec606440973098c320578191017c3e674484622b1809666b805e13684ee69a84e66eb8a067a58d1e36f9ef622a9bc1025cac61369d9e0fd80960dd830a6ed43c709c8939025c4e613684ee69a9d9e0fd80960179bae28183e60f18d0e3469da27449bba16e9bcd6eeccda0be85a26ec9d6220882c209a816a76b9b8e17285026ee5d632d29d610fdc4da13b9a6a1399bae281809601783f60f15d9f1189bb50fdcd1e32783f603b81e606743f70299b0a056c15a0fd5b7703e800202981e60669b0966bd9ae6dd5d136db84da6ed59af70884da6ef43770dd9b254cbc8222d746c76c99bb26ed882601b8c821b152bf021932d022c08a5a651b34af929a31892c5466d9ae29b4c3730d818a063919930dd1b2060931530bdd12060818a5414b5716c8d510a8cbe66ed41fb6f9819e0198a2a0a885b202880862d584ce6c99bbe67d81fa30b9bce2098c363875d6b2f99bc5744d2d606391f12d5c19e6f98b5630b9a8d2d5c19e0198a2a0a880a26f98b522d54c3730d9d1128aca2a69a84ca6984a2b13884ce6d842a36f9806606785b616c82a228a8b576a3859e69c85b26949a7669f80762098a0a30d8416205830a2f8868a670985664984b50a8c59e16c85b601984ce6f39bb26ed9b260a89bbe28add7a7548eb9019c19e6f99bae30d9a6e1359b6630b8a2a16c9b2a769859e6f49bd60199d9e2d59d79019dbea6ca80666f6881675a5da76fa9d120289bda2098e1e060818a53f5d6b2098a0a3208e1e0628b4d6f9dbca067989d6f2dbca13a84de6eb5bcb6f284ce6f9589f69b9a8a1349a6926ad50a0a095e275a93f631998b225b88f2488884a4b687b21fa989e5c6890706e8342060855e0818ca632a89aa14a890575ac28257883422359d6a68b86465fc5d6b75a9da50a0dda60a09d7e4b642835c69db24fd950a75a861e06083623398e8a0a05d6b0a49d690a0c2820c35db35849da731998b1761c1d639d5d6b58898a90a0c0e20a04df376c868d0a0cec261c40d737c8cfa0a040cf03580cd744c0a278e49a707289a5345c64e1818d1570ec9620a4864613c5b5b191860a75a83296d5c6e61d59ea673a438f0b58ba2199838d305cc161e456ef0a49e595b6cb7a63a562b2589ea91fbcb8e54e427b06187ee3298279588c27e78a5443259818666052f325f8962202834e2468c0e6d642b723c896e2128b7679f84ba0ad92ef1cb84b54bac3b2295411723f811526dc3b226d455b1569e41047c11e0cc52df0d081861ef96ed4b3c7ee33752bb04983314a9cac2663528b1a385162dc4bef2868bed1d2c8f61d240830b7808149cc7ce49042db0b682a631f5253185829203a881d2add442730416f05c8ab605b52134d8831d47ac64e19197550e3c9120e3458b26385893c3cf0e6d94f131379c393c3dbae1359a6d0f6c3da0f7854538bc96e2124db7202891a33c8e19364c96e5884aef41688c22558d9127ecaee58a462b18a9d8676b46c301689fa1c488261b08db629b4d4b25b8d49387c1be4a94dd32209cc109bcdee2c599e106fc26e06f92ea3c48f0e3188c664bc92ee2ea99e26858b6a2b692de14792ce1ee92ba230905a364ce2e266426f06f92ea25691e906fc26e4bc96da484896e65781bd09bc96e5b6921231792ee09b9d11352cd4a63840830ea88f20209b55352cc122ea863a2da8c390e6c8ee37440830208399321c2d2184831526cd442678426f25b837a0ed88f221287ea06fd2524b7417f191875625983422608d962498e1e3378d0a3648df20db8d3e6458a2218d905a019817e09b81be26c8c8635252534b3875647a89660d089824a2925273c8cde33c9d2e0ca8a2249c8862397892630392f15b6dda65b692ed7bec52a73c5da73178ece4bc56db25b8f123c396d9757cb7a5ad53db0bb839a75783a148bca0a76951bb46e922e03a80de4ae51bb46e93d97bdc76e1c386bd26dc8f226d5da72098c927698b6535bc8263249da62d748ab08f819d)) (q (ReplayFast.packedGroup 6 0x3af403b74e8e6a76681a1004c076014805601780867449b7e00e9b1e1349b660188a021a580121699b6a09c808e36c9ef62cb9b79023c0966c085066d7844a05a40131379a621349b6602b86aa7929b1e0c284de69884d26d9806236e8dc232f8ca20a7801202d819d00ec05e0219d12015807616885ba6e284d26d984de698808e0569b02029803a6da8b4a067808e0188a02079823e6de870e7bd8dba3709da232880f203d82fa188932e0b040b7079823e03c870e6de40af0188a0228140970f381560298c6d00ec06228086960f3803a09a8192086823e6c09b7a05580a63999ef5021c076014808616c85b670c9c0e0189b3e0c280961679bf9025ca02105408701d8062280805613784d216c808669d9a520c285b61679eea6a3408716c8062280850e16d849a1679bd66ca9bea6f4830a1054077014805613784d201d808667e99c21cd9a09021d9266f883e66a1407701799ee01780561349b6613783e66984053280869601584de2a984d201780521bf87121c280760f385b265399526d99a6267b80b602381920669ec66c0843612280ae28f84123498e2a0259b8a2d285a26da407701487121bf805613784d201780766c799e66cc9a526ca8496021935208b801e04f832e1679b463f180ba0b888fe6cb8be66c885fa11385ce58f4077014870a1c4805613784d201780766d98136698409b76684361228a3e173840d01dc0521c486fe01584de13485b601d9bea6839a8e12580860dd40771678076014870a1c486fe2808056137809a04d99c26a08496092801e0be9ee904dc19e02dc22e08f9a05026c0521c2871201584de1348ac669b99fa08c9bdd014c056134805e0149b6616d85b26fa9b2a11c9bd5014c0520158aa60f382121af809211a840216c859e274809a16f85aa055813616b8a3e02b80b66ff9c12173844e1d3841902dca021a580b601d83f61188db22f98c6e09c9bed02ddb2e6cc8b4a2f980b504dc22e02e813610c813e0b99a2102dca3e1138259026c21201486be16785b211a80b6680809a68340b708480521af85b211a80b611485ad02dc05208486be11a85b2167850a140847602d9c1a6ff85ca70440b701482121af846a16c859e1428a0202683f602d9bee36c8cda0f1450b6d1809a6cc447701482121af846a16c850616a80a601581561428502018859e28086960f385866ff9c1270d827211d8a3a7864587084859e16c8a0202683f602d9bee1618db11afc05608484de16c85b66949a8e11c9a75026cbe611899e66cb8b4a02645af6e69b2211c9ba916adb166bf9b1211ccbe6118421301584de0179a620849b5e16a85021429b726e184721db893911cca0211c86bd16ac0620f999ed11ccaa636c8e323304213017821267b84531148471084c05e01584de698822e6db84de698807e28f844e1d39d360669b01014ca0201584de017843616a80520188076084848a28f85ae69899ee6c7822e744819a6c09d3634c8e3629b8be616e9b8916bc2121228a3e10d8a0213784d212585b668085ae6839d362f99199084c43628084de1349b6667e85b612082126fa9b926f58be628f919a74d45ab01584d201786c22718a3e16a9b666e4848216d9bd61b199f916ac6c228f89c6017848a16a847e6e685b60269ba916ac05e01584d213786c216a8a3e12280a627184362809a627448826281def624ec8aa6de48273708ca203e830a6c785ba0269b8916aca3e209893a28f85a9209c9c66d9821216b85b66f586c70269be91b0c43601584de134805e20986c66d9821216b85b66f59bea2f986c216c9b291b1c8261b180561378a0616ac47e69985aa6c14a0701788261b1893b6c085066d7482710d874e01584de0179d362098e72327893a12280a603d81e6281847e287c19e6984a070679a6524ec43601584d20179b666e4806612081e67b099f9209c4362808a691ddc47e6e68be616d9ba9122c48a67c847e67b448b12284966d7474f28099b51b1c43611c805613784d201785ae08484966989b0216fc07e08b8199084db6669b9b0e021821116bd9ee67e99c267785ab024815911cca3e1c48a0266d81a1118c07648b414f39b8e222d6409b2f98a0211d8b5a76d8a71015c14e6ef8a0201586fe017809a6d843f701d8c91026c09a16c80766c9414f01586fe0179b6274f84366ed814e67d99261209bc66e389f628f8a6a39a85b61679d9a3369bce6ec8b4a1d3414f6ed805e6d8814e16d9bcd053c05e6d880a274f843601586fe2b1814e6e3847e1219bca6f1989e2f98a7216c8e726c98c9e016830a6dd414f0179b6274f843601586fe02a814e6c9805a0c280fa32686c60a8c27205a414f01785b26d840570179b620159d7a6ef4057053805e6d880561269bc611f9b8e28f83f667d80aa6ed843601887120a89bce16f85ae6c99bb20c2827203e816a32642a31c489f62f986c229b9b2639b85aa3889eb66ec409b16c85b66c99bce1188c91015c3f667d805e6d89d3e6ef8a02) (ReplayFast.packedGroup 6 0x4cc1e604c80161f482f6067832e0d0818603486560c282560d783b5095c7ea0959ad624b868a66181aa659435f41c906e056831d0cbc01651e87ea638430b29580150bdc7d23aa8dfe3428cb603481ba04c801623b865678b820a0e1814a0d094660a8cbb240c426b01e80165d0956209a973225a9cd24d088021fa970249697265c58eaa06e8dfe3429482034834219583850a7c8d263f426b01e9742005826a49680d2195896e3b097025208962096938223c884a5c587b21fa81861ab97266608a86377426b01e9742005880226d94824e080d2096c9620a49c59084c9be061948107dc1ba1f186e60b38d5632241e30b382f101ec07a03440a70969e2d01ec01625b8c3e04c81e201e8ec2657947251e80a647381f6584941e06e94763aa8dfe342991651a41f725b995e51e8ec251c91ce4c180e23b3930647383b65079dee06e863e73640a7005896e75f81f501ecece30f81320a78c3e04c81e201e826a08480a60058ec20c791fa556819e554840a1ab857612b9ac50a7c0a6078807a09a82120c7829e0679cc22f085760a89abe48f9b5a78042a3005896e23c884a1ec860a2fa96aa5a89e02308429f00581ef25b81ed029c0a6005426b08480163b0924602980163b0954e25b995e5bd96fa25892de5bc4213005896e07d407b005896e01e81f748881ef3749e51029c8da084407b1a286860c7801625b807a47e8ec26578342491924e23386e607b83863408dfa07d88da23c81be02991a107dc01621287b22f5924907bc0163b0924625b995e49386e647e898215481aa1539cc248e88822e497220b582123878d0a2028e1901ec68a154831e10d8c12005896e2618e5e7308b0609a888202681aa07b81f61489e520f6819e37b9ae26728c3a2cd9e7a124832216d9ad26aa807a6a69cbe291426b0058e5e1a1896e3b0995e73088822e4884a1ec826a5c295565a9827325981860d09d2a5c8426b09a954e55195521b9834e1d5990666f997d09ac3422a1838633799065bc96a2233825b0b58911078c01625b948265797263b39562078884a200971601d9259084c96e21285222e380ee79d9e2a0af8d460ed87fa5a641e3005888223688f234a97324e0863e0214133005821204c98ea3e58f922da403300c803e07883d9084c25a084971908cc89e2e9872503fc8b61ab87b61b980fd084c0165b6801663887b20c78ec22d182121fa88025c18b5208c425b5b68015092c60619f423f0a480e231399aa79c42335ca925e1ab88b677d422f0d083c9086dcd21f7953a027872d084d09242380be5cd41a30b79565064c3421bc84c20e0416b1f58531056d0562a485766a88ad22bc8b35055c4b264d414f2eb9a4904dcd220c4401700580d231e8136484947d04dc0d20058c6231e8133484948502fc9722388b765ad40170348b0602f8c663ac908a678908637b8c12314863e5a596b20058ece5b395620d482d614c94821ec831e014c5762ce401702f801604c8b8e014413300580be04c80d2319908642288a237b9cc104cc01602f80535cc8c66034401702f8baa3ac8ada04c83ee7889e164de88f65be9a165c38052005971d04ccb7641e90762da40fb18180f502fcece02f40f70b480f32468d2274040bf55796ca02f8baa34b98f22de863e4df947e0fb9e16669972e23d8cfa0a496fe29d8c4e5c440bf73096ca5578bc25ab865a5ce908241f8dee51f80ee5cb80f202f831d03cd37e18480a503bcb8e22840bf51f8bc25ab88a6220955e79d972e25880d213f827e3f1833204983bd02ec03601282f641740b737c8c8902bc68e1459ccd02ac6ae26f40172558015014c05251b87ce5c240a70d088be6d340a30b49eed026c042012835e5b5409703a8292272408f1f58131021c96267a407725992dd019cd225ae40630429e4e734405f2338911016c68e2c99241015c7ba5af405301487c269040535bf87ba5bc403b2558999005debe416401323b9dbd000c05e01580021349b6615e805e01580021378a1d000c01201584de13480026f69a7e70185b670987367078be616c9b361679bf209c8b4a27f801602f858d005c5ca1739c161409b9d000c056134805e0289d3e16c85b610d859e0059bd66fa9b2a6f489fe2d282720009bde00e9be2127848667e9b920c2805a0a880aa3268cba03e829e1bf88221b6403b09c8b4a27f84362f9803a67e84826e48a3e1738a661639d5639b403b2f98051000c0a274f84361cb9d7a3ae87320199be21bf882267e81e62f98b5e0c280023278ea5005ca361679d3e10d85b616c84de4af849a11f803a00588aa6709a766a19a8e6949a720189a65005dc2a7029bf670b80166ce9ba2018c5ce2f9830a09c862900edd3e11f849a28d92be167843616d85b22a9803a6cf9c326fe9a0a7039ba60c2805a27f82a202a8e7a32680ee03e87d22b2403b74f847e28d92be167843616d89f600e848a1dd9baa6e580531c58a722d2814d00ec9f610d8a3e00e9a0268399fe2f9809a))) (q (q (ReplayFast.packedGroup 4 0x582120ea93820eb925a25b93425c080e2234948206189661f4819e0d789be5c987ea662822367482226bc435f0058132052896e4d097021aa86ae1fb9731084c132005961204c814a005810a5cc938222f896e6919d4a210925a5c997025c580e225786ae084432f0eb8e81052c01675f96120cb814a0d7821b2dd821a12d435f00598e21fa87b223b835e0c78bd90d7c01623b82562d18a922d48bfe2ec969e5a996a278096aa2349d590cbc01663887ea1ec896e23b82564dc832e4db8f3e3ce93764c1818602f96b64de8b521ab88b6071414b00580d275f825618182d2052924a3bb8eea47392460bc80be387414b00580d21819d7e58498e22de801609584b62d18b2e052801e7b680de687426b0bb8bb21f9413304c826907acb52071413304c801623b825655395523fb8fea638896e5ad80be1ec88021fa8b5255691fa555895e1ab88b61d586e620a81c63808e0e76e9d1665f81ea770413300588ee04c906a419835d0c2c912371891615f413304c801623b830a3bb8eea0d7c96e757430b0c280150cbd1a20c2c8026384133005825604c42f74b385f1095c8ee4d087f62a38aae25a8b7d04cc01604c947225982561fa92de5bd42576388015) (ReplayFast.packedGroup 3 0x4c807a04683e604c838201e801649781a325b9221046c35e0dd8132233807a005811a09f82f623c83c65218966061944226f8dde0329dba0cc8eaa06842f704c807a0f9411b04c807a0bd811a0f383e70e093850f3c016042813201e83aa0348c5e559411b1f1835e0dd86e604c88ce01e83c6521973604681862f781c50bdc7c601e83c652183420bd835d0ddc0161aa87ee0dd43c70e081310ddc13201e83765cd838331780d10ddc6ae0d7c13201e80d2084cc5e26a414b0a48962233814a78c8bea2f7830e1769ea9052cdce3768a763258a5d04cc132052971604c814a)) (q (ReplayFast.packedGroup 2 0x52c11a04c807a005896e0f9813201e801623c884a0348c5e65e411b034835e1f183761b98132233811a038871e3768c9601e8016317861e521814a0c396225cd435f01e83c64979486046837604c88ce0058802734973625882925bb8e1232580d21089d7e55942f777080ca6d5411b) (ReplayFast.packedGroup 1 0x46c13201e80d23179486005813201e80d20468c5e5ca998a5cd814a187835e49781ce5599c3a5b4435f0a480e22079719)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(1,27952979976),(2,2273100658525699920039),(3,39131786),(4,33479277720),(5,114732),(6,7316170302288301060),(7,13766483845257),(12,8388060434480272),(14,24202298040397),(20,32005791913),(21,12391575387912729),(22,1750392833345876016),(23,2649291673991519153169),(24,30254906520),(25,10033602097852948),(26,114241),(28,42801802),(29,5439181568529),(30,130604),(32,7929840842391193),(33,5849485163033),(34,31862131337),(35,1750638916444369425),(37,960764735757178124825),(38,17209723291294),(40,9857678891561489),(41,558052327428276923146766),(42,850138490570293909512),(43,1173121189871107613),(45,674479279879324183569),(46,4439367833563511960),(47,33476150434),(48,24754742676520),(49,6978139837763719),(51,141381939357200257403511378953),(52,32812),(53,14642206966562318),(54,14538715573272081),(59,66967765),(60,2994733600485910),(61,2994733607303705),(62,2995146326817305),(63,2093335735418264137),(64,3283766948358286364),(65,7331702757995153),(66,59091616),(68,13833189533831),(69,8774262013637265),(70,37420),(71,7611458537465989),(75,33204556433),(76,61484),(77,10033596720490504),(81,66972831),(83,65392344),(84,34291150495),(85,14542913094055450),(86,17137232331929),(87,8811378329066123),(88,4261783715721736),(89,5984198490590290444),(90,896201024909645196305),(91,8812409392309419),(92,104107),(95,77428389071719610366249482599965),(100,3417148868537364),(102,19364911748),(103,73869),(104,59060881),(105,59085472),(111,14587878474256),(112,276136600307031751799606276),(113,1071499419523797518348),(117,6836922119429764),(118,1792762621682012202116),(120,1533938094002944537),(122,2261314412278063597580),(123,34284584088),(124,17488091840570),(125,2784589441151505),(126,12117486936109),(130,4902736169602916878),(132,34123061313),(133,8953903061182528),(134,65389269),(135,16929599869590),(136,1959108913209084483592),(137,17488091907648),(138,16662251275426),(139,7982875949593),(140,2301077301710274004130),(143,785430489233037210129),(144,34284585113),(145,5913549028156804164),(146,4087237056412185),(147,30654171797),(148,1578896606172082413016134),(149,65389257),(150,4474265143097881),(154,33468273311),(155,17555327115938),(156,2713670806944273),(158,1443936741721645576),(160,8947773850556481),(163,27022147729),(167,9856644067895313),(168,33476931241),(170,1968078748045682224273),(173,33479305881),(182,33462235795),(186,25543392915),(188,1533938094002418198),(189,108600033392184104621933082988286532),(191,11757088458445326),(192,9859949053882897),(193,27836125838),(194,1018473647945519507741355025),(195,19248976242696),(199,44062749),(201,21515020424),(202,38401764895),(203,33479278225),(205,55624285),(206,13479879285156878),(216,38125447180),(217,19670831480345),(220,9997659120350228),(223,1016014860589587770385),(224,33354284),(225,19662099985422),(226,1985002157303931406),(227,600553625773413312766478),(229,11016497343630),(230,34290913505),(231,13078217174158),(232,13078081645710),(242,7982875423769),(244,11056284949038618),(246,31990040206),(250,5911824443227778568),(252,65383095),(254,8777703224578117),(255,31328407749),(258,10861711467021),(260,20217226874374),(265,16930540704406),(270,30254925972),(271,15971963998916),(272,12524007226911),(277,10533429346320),(278,8951425934359621),(281,14594720696896),(283,33484820633),(286,16661983364258),(291,66974421),(292,31320526473),(297,17131724417160),(299,14595424346281),(301,65399016),(302,65383060),(303,30254932128),(304,147229),(305,61429386),(316,3241227008094740),(319,3241436388276756),(324,6696042070568479),(325,164639),(326,65383107),(327,33484826825),(328,34284613792),(330,213789),(331,17279518606498),(332,1750392832935080982),(333,8777776389260450),(334,65399961),(342,4902736166918562316),(345,8989158574228642),(346,23445697213460),(347,8986266843046050),(354,8986886527348377),(356,21043475932690),(372,11759152459979334),(373,812829860432145820680),(374,174873),(376,10915271776421398),(378,17140997254809),(379,25549431974),(380,9997656972077073),(393,7568867561991580686),(395,2254563516436635204108),(398,17557085608657),(422,14327059314675206),(429,72387552950988692995958288946182),(434,60140233),(435,30657319109),(436,28506688132),(437,30654171780),(439,31058927306),(440,30256763537),(445,54366865),(446,16386294096526),(448,3824198903642761244),(449,31595798214),(459,31327619716),(462,7614145052117161),(463,15489718126728),(464,27029230225),(465,8739563109429905),(466,8776879538801800),(472,9579994502144524),(474,19592573626376),(478,29584632341),(480,11688643994617868),(482,62215818),(484,33618519735),(485,11757088458443790),(486,4583130072620763672),(487,13449173917031486),(488,16383207118022),(489,14321487285390),(490,30253356174),(491,8388202041261710),(503,32808217236),(507,59091652),(517,16797136160916),(523,1660426737913969177),(524,11970670340647444),(525,215893),(526,1750392832129249814),(527,15147331848340),(528,30256763552),(529,16796599290004),(530,30256771280),(532,17482416422431),(533,10913279717174822),(535,1126911498020117294097),(540,7642263195390348310),(542,65367705),(548,2292091768809470489),(549,8953967872900150),(550,3418735993173004),(569,5984022775290934796),(577,1443935918967503377),(578,38150093332),(579,2356472131953054465553),(582,19527755381273),(584,130750),(585,7786519121491432474),(586,33474843331),(593,7444245754626742810),(605,1425851497592925201),(614,24202299093072),(617,24603868817),(618,17471690283073),(619,30256767136),(620,8988401584932002),(621,30253593233),(622,8741145934869076),(623,850138279326084241416),(624,1173118888356141088273),(627,1108916347364581606434),(636,34280152771),(638,16177048687817),(643,6204150617763885),(645,34156414561),(648,19662509981206),(649,31865278661),(650,5992634760847917),(651,32939020485),(657,2003119425784651268),(659,8742729321386152),(660,4584398359281828376),(661,65389216),(669,213845),(671,8530729728574626),(673,14536653850295825),(674,17143950561924),(678,170781),(680,211839),(683,65400009),(685,17554933384354),(686,8812546831262891),(687,66974903),(691,5137909820337460236),(697,65376951),(699,3876957477182025),(703,34279884433),(710,66974969),(720,16248987803793),(721,65398953),(725,32806906533),(728,24202295128593),(730,17556951106722),(732,19662509981209),(737,33614573781),(750,9857681042977288),(754,4584398230452530326),(763,8777846450663621),(764,11016496292491),(765,33484812437),(766,27028959889),(768,66974367),(773,64087735),(774,19662099985433),(775,8989294401258658),(778,30255693465),(779,17061789063693),(781,10464699625485),(785,7927568107846684),(786,34291182830),(787,23376050819604),(789,8989227817460374),(794,13080367521319),(796,54366879),(797,7081983121665035268),(799,17132664728724),(801,9859951067148820),(802,9856648229432337),(803,7498148007314492438),(805,221977),(812,217873),(813,221969),(820,130809),(822,199475),(824,1533796807164049945),(827,219933),(828,221981),(829,1659296984070367240),(833,215881),(834,221983),(836,4602273061315110050),(837,2995145783654937),(840,146201),(842,66972862),(843,66974398),(845,6362747906614921224),(846,19322528609300),(847,19528694905364),(848,220001),(849,16797136956100),(850,17556945863842),(851,19662509993503),(852,16797136145044),(854,10106658568592446),(855,24202297250321),(856,14868009003144),(857,12117488508015),(858,538959496175833338874884),(860,211767),(861,6677218756628),(862,27971654801),(863,88904187612444784336295495478289),(864,17138849727057),(865,14864923570824),(866,211771),(867,219981),(868,59064473),(869,7444245549811274778),(875,17479216169535),(877,558107830212641235939862),(881,7588219999861902358),(885,66974879),(888,213837),(889,217933),(890,10106306902643738),(891,17556680574114),(893,9859950664497689),(894,217935),(897,19593791303728),(898,4494186326662677666),(901,127720),(902,7786378383466204182),(903,28491950096),(905,7570346339377648666),(907,59093200),(910,24202299085329),(914,33193800328),(915,8777913827689634),(916,16383070511758),(917,181009),(918,5912985871642284561),(919,130743),(920,1588262417285523468),(925,1792762621681473227908),(927,66940575),(929,4494186877094560930),(930,215833),(931,24202298038801),(932,1750639125022396953),(933,1810451981315565955089),(935,34291184366),(936,215863),(938,11757019470249489),(939,27028968089),(940,66974446),(941,19735533105232),(944,115401),(945,8600684415003336),(946,17144231342281),(947,130719),(963,3176526772429676589),(964,1626381703966952278029),(998,7516303142908367898),(999,33468270233),(1008,33065617046),(1009,33193800340),(1035,25549431977),(1036,33484812457),(1045,33484788377),(1046,22967089928777),(1047,16934844335766),(1048,8315613968881189),(1073,8315629272586789),(1132,8952250554683408),(1134,3826100923738925065),(1146,8738247345995295),(1160,30256738961),(1168,47270111824),(1172,1533938095213525529),(1173,16386963628201),(1180,24202297252425),(1186,1173121396163755545),(1193,1182855642612630435746978),(1198,7611458537466001),(1207,3242401413741073),(1210,33479275153),(1211,17143953721988),(1212,4474266358397465),(1232,59095241),(1240,127657),(1241,28506688141),(1242,3811453721503374023194),(1270,7894380652082328),(1296,11686650724760081),(1356,7444104811786046486),(1357,17070935552585),(1358,32808217284),(1362,6505522369361611780),(1370,17133067337782),(1410,3811381663634458186262),(1411,33481125529),(1412,59063961),(1413,6128983214411520585),(1414,64083676),(1415,213819),(1417,14658763566228),(1418,11970669802961433),(1433,65398985),(1445,34291178679),(1446,31862131332),(1453,8777705787065506),(1454,9857680237408788),(1455,24202295917081),(1456,17556937978518),(1457,66952849),(1462,66974433),(1463,4602484650471949474),(1464,4602378543027544226),(1465,28325467697232),(1466,30255718603),(1467,6128138514196347417),(1480,19662508932634),(1592,65389264),(1593,16929596721814),(1595,127689),(1596,66974361),(1597,14595412521561),(1598,21239725623),(1600,1951464593711159725300250),(1601,19526673773585),(1604,6697630027819656),(1606,8949346196026908),(1607,34273579673),(1608,54367433),(1609,61164169),(1612,2346562595391236252237),(1614,19598094147609),(1615,9892308400478216),(1616,8952248126176799),(1617,17484837060127),(1618,16378096067214),(1621,4583551040603061791),(1622,7516303142908893722),(1626,12599330949256),(1627,1425851704161353233),(1628,14820604479842884),(1629,4902630614198654984),(1632,5984022706571452940),(1633,27971654798),(1634,59091663),(1635,16867739141282),(1636,8952244241743956),(1637,8947705116130871),(1638,3826100226458157086),(1639,3537512990064802872),(1640,11971017158466121),(1641,19662107328025),(1644,1425851703751355409),(1646,997784324694294672401),(1653,2994733600485896),(1654,24202299088921),(1656,66972910),(1668,19662106279450),(1669,66972879),(1670,6003093669052716058),(1673,3500503712831706249),(1675,1117615574777223197204),(1677,59064465),(1681,30256742033),(1683,19662099986966),(1685,66974415),(1686,5137346045346875404),(1704,17144362927266),(1715,19670830431773),(1744,55976405004),(1746,3768428022059512854),(1750,4261783722024991),(1806,2995146320525849),(1827,2630862100785962719770),(1829,66962127),(1834,65389239),(1835,9998689912501265),(1840,130806),(1841,7047339142091398),(1842,10071468409634321),(1843,19662508932637),(1844,59091664),(1845,32792193075),(1847,30253355662),(1848,130623),(1849,59093152),(1850,5984022775561750540),(1851,181021),(1852,19526677969434),(1853,9892103855810577),(1854,174877),(1855,8386961865790094),(1856,9857472864203286),(1857,13834129845393),(1858,13833189533832),(1859,22724817541),(1861,217929),(1862,65399015),(1863,850136516596331980808),(1864,6415121025106489),(1865,5174290599591316502),(1867,211743),(1868,12117354293896),(1871,51728549),(1872,6905773927204876),(1873,813190677333598021649),(1874,30256766624),(1875,9998695281210393),(1876,55939732),(1879,17140734330018),(1881,8811378329066116),(1883,33484295896),(1884,55675557),(1885,65398935),(1887,59063953),(1888,8738252460667415),(1889,1792762621681474276484),(1890,22071307678732),(1891,8952248132759136),(1892,11548799724179985),(1893,3826096035512752704),(1898,131468738035029541409318769670),(1899,21043877537298),(1902,211791),(1903,30255692952),(1904,5911824375046506504),(1905,8949356814462480),(1906,146193),(1907,54365329),(1908,15421656855129),(1909,8736602387934743),(1910,1587452352362197524),(1911,2649236786990756434454),(1912,5930895336989559830),(1913,34287505553),(1914,13078217174161),(1916,11972941305655381),(1918,9856648229431313),(1919,19536353966618),(1921,926951414715669128947729),(1922,10106306902647834),(1923,9857679023157780),(1924,1755508912484799240746),(1927,65384631),(1928,33484826777),(1929,65382933),(1930,59091604),(1931,19662508932622),(1933,3885168639929296392726),(1935,164637),(1937,5588936221332884502),(1940,15491466869912),(1941,4257601499295926797),(1943,65653461),(1944,171849),(1945,37722793996),(1946,33616415452),(1947,4041639283470139961),(1948,4902736442195976712),(1949,109209),(1951,65383108),(1952,3824198903642761292),(1953,4041147115374923806),(1954,24270330934284),(1955,55323175504),(1956,7894712553083461),(1959,34291150447),(1960,7471605118696991),(1963,6979101910438023),(1964,17488091840540),(1966,7472843820673088),(1969,13766481745545),(1970,19661703626254),(1971,1750498319345136657),(1972,27971654671),(1973,14863981684745),(1974,22565642769),(1975,7612422758410375),(1976,16929599869593),(1977,4902735617156455436),(1980,2346345296701549715977),(1982,28666368375322)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25529,get4 s25529 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25529 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc49dba44089460ae90590c4d1161f09e8e44341032fe90f9015c016078805604092ea3bf410304084863fe410326185ea427897a1a7837a0d481ba7b28d0a79f896e3ea809a4438c0620289622498756440405700581e20158ffa44084764438f563ea8292012802a0b080420cb8efe06587be06183826979a5243e899e4d0405700581e201598e21ec8f5604088023bf41031a79e7e443895e0b387560d481020df82bb3018c0e2b68e9e44741030b3885d02ec4c614f4057440801700582ba23b80ba0159e1e3d0405702e82ba261805611281e21a7802a012804200d85ea79f92ea04090b23bc89624b790a502ec1e2005805611282ba02e89860d4869e00a804a01080360c49e7e25b809a304857e06e825a7a0914e44888b60e3431326183525c88312301896e02643134ba825a1d5835225e8cfa3408f9a1408dfa1228eaa259831238740bb17188ee261835225e869e02e9e7e2ea8f6a3e1832a3038cfa6568f610c4c69e10e896a09f922213f8ee10aec056112831200581e23dc82ba1468cd2464451b1258c0e1d5835225e895e3e68cfa5c89cca42e8f1a2ec960e2fe9e22296912e2d480fd0aec31245140570c48016078851a01584864648c0e0ae83a63f38f1a0d3914625e875625999063378d9620284950aec056121919230382de25e8fce0d391461d589660ae8c7e45a827e2028d96337837201e457f4ba8f05153c1e625e875625999060618196337990a365451b3dc832e09684763cb8eda3d88f5a3da834e64186ae142ccea3799441121c3aa295444b0c4801607890123cc869e09692ea4008ffe3b98f8e25981860d3836e33a8de651086ae79f90090c4c3121128c623349029112c44a19183523188d821218cd2126448714c82c60b596c2225444b00583123cc8352191869e3609e7e3188f6a3e1853234b82d619b8f410c4cc62300849a3f98d820d39242390852a4539cf201e40570b796c1005c1e2015850a26480160b1885a0b484860c490ba114844a23d916a44b89627a4882d0c4c056078850a00582d212182c63188312246852a3908d824904313264849a2ea905e2388e7e42c40170c4848a0c481e2015850a125834e0788056142802a012804200d851a36096be0058e427be9e810c4c1e2015850a22f854e171845223d84860d383ca246829225880f22d48ce614a882e1858e8a39084b60c48a9241290421c39241121cfce31884863f9454f0788056142854e3f38c623f98baa3ac8d822b6924238f9dba2de851e3ed905a3eb454f0d383ca03c8b5218186162d19035142c47623b84520cb825a118850a143d12a03e90a1142c50e0b48606142450f42c8ef20e090a5142c34e00a804a010803603c8e1e7a099063488c89118c02a012804200d81021c08ee23ed8fae0b4860622f8c8a03886ae3359d16770425b1fd8929015c25a0158462261896e0268c121269c3a3f94463118849670e8fcd118cb7274b8e3e118848a36096bd118c352191846100ec7ba00e4057078825a1a7902a3049e7e263900a3e3809a246896e14a90124008e42015425b0be8c620968012404425b0be80123188fce0968495140c97a1a7912279f87563e69129127c7fe24a449b1a79e7e45e44971a79e7e45a448b1a7802a012804200d9e7e1c0448700a804a0108036040867234b448303a9a3111fc60603c44771a78b8254e444b2388bb241743932388b8221141e33ef910a11d8f661a781e24558c66256915e79f8d8245499da0a48e4214a8d3e43641e344284763d986a62068986112896e3b0912611f915e1878c5e4588c12253833e44e81e22008f0a038876a17c41e326186a625b881a304894e11d8f6638b89ae73488824548d2a0788392401447f3b0912625b84763d9869e00a804200d88ee2959e7e79483ae454913a0658f0a04e81861ab80e26734477442869e00a804211d9156261847e4588482401865612183b23ef8f0a317915e3b085ea79f912644e819645481861ab867a6ba448711d8d92455448311f916211d915626188f20b7905e12090aa2ec915e3179109120c47e11d91560ea88f20b789861718a562f2447f11d915623c847e0ea852111fc476455898611cc96e11c447744284764578c6263c916111dcc664424473304809911ac69e1fb44630b38d8214c44532ec844f26482ee417444b1a7827e0a4843a454443325c883d108da9a6ac84da6b7441b25c961a351869e27b441706381824b6440f25688c61ee899a7be8e41100c23a06743f70fd8bde2f89c9271784e26b643f70fd84022fa9c661389ae5100dc6e1389af90fddca62fa9c990fbddca79c43e71b986ae1d59dc279887950f3cde61df43c71b99de277043830d388d21ab81860a48e610aec2ba58942f725e87b61b9880a25786ae323953221c8de23728dfa0bd43772db8c150d7d62a5bb8a0a27341cf2ec81cd09ecbc231541cf23b9031052cb821f741331ef8279046c2de072839501ec1320e08016046807a3b09705) (ReplayFast.packedGroup 6 0x23b845212088ee11481be00a804a11d82c21a7804200d90b2096829206590a678190a100dc8ee11481be0b486062e8847625e802a0108036096819604e848a4508d7e44a448b0b486062e8897a20288be7408cca54c86e643441bf11d8ef206f8eda3b88f0618182d209682f23c0448729580cd120c25a118446711380ce120869e00a804200d825a0658efe44090fa3ea818612183aa3d5847604e80e211999cd121cefe44081861a7810a1199a7d120c432445444f033844e2958449113c3ae112c43200590e504ac12a742443300580ce4338cd210c443b09f9ed510ccc6243d42c70a496b903dc80273440cf00590ed015c95a753401700580ce0158c6611282c603d8ec20d390ba3dc860a1908eae2fe904a3c685621a38d9e14a990645140f703d84320898ec245a443318780f20b48ec242e40f723e88ea2378c6611290ba79b8f7203d91690b1c43a319844a3b084822f0898e3dc82c6237916a70e8e7e40442c7235861e0d3869e417844e0b1901203c864668b916a09f8431120cec23179191112cec23f3443b20686a223e858a3178c663b0919104fc3a60b7813d0a0c3a60b79d05005c0ce0158016078843a4608fde0d3828245c844a3c987ca2268186452444b1a78bfa1d08f824139c3a185902203c82d214090bd10ecec20334283237822727989ea27889da050413f19d9de9040c3a626940cf0158016078810204f80ce0a08fde089898625b8c12121809a0548f2e11a84610a0c43a3f782273178fe5033c0ce10e880226d9cd254d844a0a082263178f85089cc5e0899179112d14e317914910ec98675f8471089c966089428325995363e09172089c6ae20b40cf112822603384820a089660d3869e64192de33a8de6317944240a845a10e88da09f837e30a8f850dfc61e0388cf5033c02a01081960d386e625e869e1a480363b5914a3c991961d587b6259818664192de3038cde408854e76e8d9664083aa1e5880e204992e64a8ae22b7813a3e081ae28080ce63742270d38ac608987b20df914a3c9875625999b90dfc4822b1834e0df8079120cc5e45342272b1834e25b8e2e01e89ae23c83b60df8226452437f1d587b62599cf20638acd0a0cc5e3ca4227317828104fc1020158016078913204f8c5e44d413f3eb813e3c0834e44887561ef896664181864b78cea3ff8de61e18ac65848f5a3eb8e7e03b850d04fc80226d9cd23d6912a70e9d7e3ff41030158016040805600581e204f81e2015897a27989ea27889da3198c5e44b901246488ce1b983523979cc242e88822e482d65c88cfe371880a45a81432e3841904fd182408913228588c20d4914a00e8e3e74b8e5e5c890bd040c10246081333b38a15040cc663178ece464405700581e21a7802a27889da00d911a040903e0508efe04c822643e813e2a78a620399d9268f8dda3418c96391837e445805638e437f1a78466042843a0ea827e3d586220c3422704c8ece0058a163b0911504ccffa0d481423bf801644681e204c91162319ece4404133040903e0508efe0788faa44081320398ec243e4143040903e005911a00a89e2276803608991160688f561888ec243e8a9e0508a6212042270058a160058102078911a3b38ffa08990fa1b988c6304910200e8e3e74b9dba0ca85d27a7909d089cece40f911a1d187fe3d5848a18891021ee9c09040c01644681e21a7837e3bf82263d581a244588c61d090fa1f08a1644089565b99102304869e1d090fa1b99d2e76e85d22b6969604042270df8efe005822612744bf20083ae12f42273b39d7e089450339f8a15127c37e3bf80160788ffa1a7874243e911a127909e14091163978a15140c8027348faa4438892397911d127cffa0b383521b988d60be897a1a78b9a184865a0ca9dda1278cfe09f848a3719116202843a443449f1848b9a0b386e6235897a0ca8cfe6588dc5122c9960ee4487263896e3049612026437f00581e20df911e0898faa0d38c0e12190fa1b98faa0798ed225e869e1a4802a010910206587561ef8186259848a10e827e17c8cde76e990236587962b88ade203881264a81ae06d86b21ad448b44089661d5897a44384662029a1a51044871a786a2121437f0df844a445448723a87f61ce444b2638c1225b8ece026437f005911a07887ca23180562668e3e74b8e5e040d09e0ca8ece3fe40572568fa9005c0560059116040837e00581e23ac8ada3048baa2438c023fe43930d3895a5af81827a241030059102078837e11287ca00580560408392303897a1a787562558f566768e4279f910e3e6834e3ea444b005805644543933e191921f28fe60d396be390852a0e385f2453438f1a7827e0a4839245e437f0408056005869e4458f563bf8faa360849e79f90fa44382921198d75040c01601581023858faa07891163bf87ca00a804200d910206581862a48a8e40f90fa04f880603999d10c4ceb669342bb16e8fc5040c056078801604091161a79e7e443880a3ea834e)) (q (ReplayFast.packedGroup 6 0x14a805e1af807902ec252085807a5f3866a0bb8ec260793ca75f8e1e038818201786be1f48cea32c8202083858e06a855259583a273f841e0d68af202e425308598563b0981e4f29d7e387976a5f3807a0c08cce14a86be0174217094853608582533b38252085853714d8c5e06998d114dd8ce31898d5094cb060948e1e1ad8e5e14d86da63395f614f805e1f582e11b6c132319916a45995f25ff81627309b5a03780e237b85525a0925661f453714d94011adc25238793ca61495ba01787d673882e1094c3ba15e86fe3978252501916e63395f614f805e1ad82e1094ce5e04c857a0e38b06319916650095f25ff9cce0589cc25b18cfa34080ca37b805e62e852a37e8b3a25986da1be87fe05d987e1b982511bfd3ca61495ba0178e5e5b19ea261087ba0b846fb0d3836d1bcde3e0d840c703188411b7cc5e502413304c97ad1b6c7521d598ba1b4c7f235e46c70d0834e56746c3074817215246bf0d39cf11add1721f387ba620856e62f433b0d48c0e198833917ac362772820d0e7c9923e785ea04542eb0ba81d60e746a70ef8fc51a8c34e72b469306a8e7514dd40631993c904cc1325da438b31895f907dce8612d41a707d8c6206941f76158c5a61641a76168c66635415b0608361017d832017815a628405f01781f662a838a629983214d978e2e881a64fa82d2181832e38794fe638897e3b087ea61a98962348c8a1b98cca333953214a89162409cae5c3438b07d98aa3179831069d61257581a660c41f73b3805f575805e60c415b265815a07d41a701798a206981f731898a9069c05e056d8a23198cd2629405f056805e62988ee0de9dbd056c05e629914244f92ea53f8e1e06998aa14d978e7338d0232c98e23b087b21fa986a62581ba082815a59c41a701798a6450913e352405f31798aa0178e5e5e3405f0178e1e31998a21a481a24fa405f01793ea069869262941a701793ea181864e069838a62841a74fa81e60de9c9662581f661a83b6069405f01798a231998a6193838b3ac9a562b6838a625405f19382d653f9a4e63c98a62e69c963b0989601798691a4c37a0be8c5e62a8c6607b98a114dcc5e72a98a5098cafa1be407f098807e09744d714d96b5108d03a4148c62411415f0579c8210884d6718468b34489b1162c6a6162454301c85411a1cb46506467f525949252680fe5274673257847519bca12291458b1a8858a00540732c2801608a403f00f807118acc0e36545fb25e995917ccb7a74645c725086de14b458b1fc87a5134c4d216245ab23f814e14d9aa2788458b16a9c49132c4ca17144db1ab878104ec4da04e9b821389a89136db667959a6d120c482136419b25c8815024c09206644ef1988085136c58a13684ee3c444db6a584da6ab45c71719c4d134d0c670f84d271845d330383521989e0a0d945cf73c85cb73b8039171dca21369c7913ac4ea71845bf0d48dea0ca44cb16f9c6a1329c8516fc4d278445af1ab87ce35d45ab4189c7500ac02a73942e30b388ca06f41130b88111078c1e26b3433b1e887a62b681aa0ce879d168c29273d9d01163c182156458b1209c5271f84d66b245870618cee36388e6641457f762868d153ce0672b453f47a958619095a5137c53e1539c421379a9d153c4ee1369ab514fdaee71a84d67214523511861a52944cf1339d22148415f10884de13b9c3d003c15e003452318586024e8451b23d8baa3b241db0bb866a076424f54e824e1f7450f73e8c4d140c8d23418e8a2ee871d133c4ce4d29d224d644cf133962e184965d133c606748963d131c9ba77488b222f940d127c52a77f448b2568e39121d8ce0ea95f5031c6e20ed408319a8081008c6d200886cd013c0c6013448312084e213a84ce71144831209aa61329ab9120c4d21399a9111cc47260f447722d961511cc9aa62d446728a8f0d118c6ce28b8bed043c8d632140ff25780fd023c95602340c704380c5114c8be5bb438b06e8389113c8be58a444b1d789f9110c96e752443327c80150e3cafe005431325e9901096c65611041e3130990506fc95a0c4419710b85fd04ec4e613a9a61008c9d600884c504cd0ae42c8c6231997b65ec8b6a3ac8baa5e38ada2c0851e5e787ba2bb977d033c89e1d2404325b89ae38b88f20ed402b22099e1005c0420de802a00590ce03390e62618c5e11c90f5033c0164338c6600a404300590ce04c801603390e600a804204e8fa23d189921a9881a25b846a3048152437894e42589620a4833e34e8df504ecc5e43d413301080ce00590e623c83aa148801643d802a31790cd033c04200a8bce04c40430058ff500ac02a0058ff601080164334043033844a72a80160109095012c3420e1404311280ce00581e20b5864e638825a20090d643499b23bd40371998ba23569acd00ac43200590e6119844e0338016078802a01288ee11484860ea84760b081be00d8f4623b8452078802a010825a0658462300869e453845a0e38e9500dc3aa3d18476) (ReplayFast.packedGroup 6 0x1ec88ee25b8ec22588b7a4d8807a7b6800614393ae4e4934e0d3864a180854d143c9621ab858636a850e4e29346178c0e6051450f19482523cd96b50bcc23e63887ea47091a646a91b619d834e30385fa4d88d9e01e8252467423f63887ea00588ee25b8f5e757401b070832e72a80f20bc850e0a498e21ec8ec24d8807a006818e1ae9eda08f85ea0379631143c50e3b093621a9974a5dd8ce258d450f49a80fa4a142f372a82923b0850e0bc85e23398159178c2921a6450f5fc80fa5e643e30d3857d0b1c7d20399e7109dc50e0d840074d793f6470818625888224f9879a00788b61f480e626f93fe1fa8005092c97e22f880a09282d20b186062e886520f88cca3338e8a54c86962828d722a88a7679185e209d85dd1aed26649492251a6ce8a20d82c631397850bcd27e0bc92c5070c0f21a68c6207086ba2de8f6e3dc837607d893617446bb2de81c24fb869a1ae93b108aca8e14787fe2d08b3e2e98ad608a46bb192834e2588b464df82c216b93551a6c1c24ee94120d38b7a4fd869a2ec851e4f987ce226818e4e1469b4fd834e25893a619085cb2d193864d786da16bc18e1a641c30708c62070834a0bb845b2ec88be0a489622088b7a7878b460dd851e21f831e17c8fc212d8a8210f834e246882e14a845a39089ee26687b21c185ca16b85ce61e45cb59f8ce261c443f5fc85ae5f9434b01e88be258843e0d380fa20b979a1aa86ae17397860d297a910fc2925d686fe5fc41c307083470d18bb20a489622de8b46147831e10f8ce620d85ca0638c4e5f7966a0d3864a185869b155857d172d7ea61b8ce259d443f34f836206397e90d2ca8e23d843d0d1cb7a2d1831e0d1975258e864a24686161558e050d1c2c603e86523a2870259141c3603834e03e83ca5ef8b522ec85c9006c8be0a4897e258880a09282d20b186062e886520bc83e23328cce3258e1a1a58a0a1ae8d722a8852a1779e46178836a2428b4a02c8a4a0d283461e7801a0708ade1a6470336882511bfc2d20b186060f8883a33387726d045cb1478b4617246df5cf85565a446db18186024d7427729282751add9d60379ef11a9c2920b18d22056459316494111a0c342258836a3398e8a22f84f21a09e0d10ac2de10a45ff43890e6045442b19a85f617f859610a9d8519dc6521929261164d60270e980d09dcb4a22f897e258880a0d78b5a3028e9a1e78cda2aa859209d8e25056c15a01e45db49f9cce48745d71809c01174c66a4f645cb60394126238ce25a4456b15a8c4d15bc2d674942c722f82c50bcc2d218182f1133cc12312896e5b78b1279a43cf5fd80765fb40f339780f233484ce09083aa0ec83ce561927a5e5807672597a50f3ccd213380f209083aa23c8e2e1ec896215b83ce733827233e97ee14a86a201e43cf25895a65779c963b0834e061990657a95ce33a87561ab83cd15bc0f209083b20ea8cd2202921a2609cce0b59c963b09cc233f92e24b08b9222d9e35159c34273384c272b453f22d9d45133ccd23b3807a13385660d0853e5e588b217381be5e996c649e453f33480f23b3807a13385660d0853e2589cce13f8cfa74b827e14a8d9a73c9cae094856d170c47e1a9456f4b5967a11f9cc1094c556094456757795a60d388b217381be57a96c648644cf3b38cd201e97ba57f83427338cfa14a9cf262b447f22088a64ae41bf1f58186226411f0ac811d03cc2023978cd206f8ece4ce80f215493a21939cce74b8d9a1a3857613341bf3b38e5e3349d8214f8086561847e56940f33978cd203c8ece4ce940e20884c64e89dd619381be4fc8f7a3e087ba1f393fa15b93e103ccece334882213180f22f0856634a863e02195a6685891a57a85ca57745676029c3a57f40f33b38cd2159853e021958618180f1159c5665ee40f333482d217080f220e9a162c090ea43b87b25b845c333482d203c883a5fd87ba5fb456734595fd0f8c96274085da11443d765c8ce500fc3de0f5831e00f84810b0c2c24e7430312d8a7a2a0856630787910b0c6024d540470f8802601183d60b085c1094c6021a3421709f8d6102ec21602e82033b381ed02ec0ba0858252080940625b8ec27949882220888622b95f663586560b39a4e74b8d9a0c0855215d868e18596850c0d8d657d865660085d2160830219d8616175467757d82ce6938cfe3a2831a03a85d708796850c0d8026358c0e57d86560b39a4e33e961e0d0863612c8cfe3a897b219e86067918c6a00d420302e86de09480ba0c08202601453773c84c2733420357e82022dc430331780b9094c0ba08582520c098010fbc2d21818652175430375f8e1e3b0834e0c0835b15780790c0ce1e5019882038805e1f49e727729905094c0ba1b7821602e8c5e6019d7e3878ec262180e201e855e01781471af87d20fb40bb08593ca61580ba07b8e5e5da8676375814624c894a22088a64d09a460e8884a6078e1e06a805e1ec80e20c0818664f40bb4f2985a02e97ce56e8366080ccfa))) (q (q (ReplayFast.packedGroup 6 0x15a4007001814e01a804a04181a2258880a03c897e0248ec201087ea05f82c630382ca6418cde3399d2e362805a36588360f4863257a915a61d875a11d8c4e07883862d2829a0a281b235a42cb05f804a053810606880421fa87b200195de626890601e42c705f804a053810606880421fa80060f395a505fc04a053810606880421fa8ec203c800601a92c23c78f224a492e24b5921a303817d03cc006053806a012810623c81a203c981258192fe11c864601d99066328cde1fa9d2e212838624b9ed1053c04a5848107012830600181060ed834a003844246f93f201d93f9041c10625f83060128006258880a05391be4ed93f20d38c0e6418cde365805a1d482c64fe414f258829222f814e0d7834e303864a246882e337869636283d20b2435f0128ec200192925f881c25fb41070c1804a00180f260494164bf84720e081050c1c04a75f834a0c1800601a88020038f763df93b63b08e2e30393e221f93f205f9dce4fe417f258880a016817e33786bd0d2c306001901e405933a56980fa0b2d2f21928c0e0d3891a3378d8a18d8ab20f286322d28ce620d8aa225888be20b8a0a25f8b5a0d78e9a2e78cda1e79dae29082ca36d430700180f2604941670e96050b6c8b61ed83e50b1c1de1ea424b194864a5d542370498d85041cec2624405b25e9369012c05a3188049024c64a19595a501ac3420d395a5012c06a02483be00192f601695fe195980a5ce8c0e0d0897e258880a1a881823378cea74b8d8a3658de60129cca18d875206a98c612c8306661800262287b213698ad024c00601a95fe602973a0168c0e195834225f8006258880a08d80923379d2e2a88d96693804a1d4886e06a99861e7878e631409300186be62b406b001806a4bd805a041980a1928962202824a19a92f66028c0e0d382ee0dd917e460897e5ce86a20608cde3628aa2365863618c875212c858217d85ee2e48bc61e7847a2b682c60e8850602442c724d894a4a98c39024dac21328092152424b157973901ac006041806a602834e0dd917e460810215e866a50385d20f2893624f894a2d48c3a2b5847a05b842e15041070168c6200197ba25881064bd824a57f85665ce424b016800660297ba0418c0e0d380064bd865225f8962208880a5ce86a2060855e1538cde1808d965a3857662b819e1d598c631c988a12b86ae6b1410700197ba602810657f9cce08fccfa14a98ae1af9739041c05a001980a30397ba053940e25f8962202973a0d3917e460810608dc7f262b98c672386bd053c0fa092405b03c800663698120d3814e03c8006604834e63688b25d0847206385ce22698ca1f38059053d2fe06f98b5016c6f6624400708f800600fc8fe0538b7a385936200f400708f887a016800603c882219e8dae0b69362385831e2a38a821b3834a0e5855631897525e097921af818e1ab8cea7059aea7278cb208d82c649d439731896390d2c3427338cfa74b852a3669cf20948c6259d42db00180f236b867a01693620b6834a0ef85d67a1434b4d8831e7a18602155857a722405b03c800608f88fe2de8e164d885f27878a8e36b805a00fd8e225b87ea2c88b2e586801600f84d5016d3620c79e1e01683420d29cf2337852a74b8e4273397be49c97850d2d79a0d1967d016d3620c79e1e58095d25629542180855657887ce016434773382f314582510b6cc62560423f00180f200483ba08f82da0bc86560d18c624d893562ec8aae4f78f6e3dc88222de85f20dd84b60c793ee11e8a8215586ae1b39bda7059c2213d80010d1c23e0bc86560b680120ee867a3189c024d882c10bcc2da08f834200485922de8b4612d8a8e4fd93e61f3889a063831d0b6c0120bc823e70e829200485920d28bb22ab843d08fc0120b6823e00482f331883450b6c0124cf82da1648b7a75d84590b6d5aa4cf80fa562423f3189335003c2921a0400703c800e00141c30618275055c6ae6b4400f003961225881c23188e162a3853a2e993620c79eda23f9e1e2de82da08f81565d4963a5e080e60519791055ca8223f814e180904a108964616a8e8611e852e01c834e30386a224b8ac20558cdd0b6c652192975108fd3620c781827b6857e1a3834e36996465f78cb20b197e9070c00e4d8831e0608e162a39eda23f9e1e584896200682f2070860259282da59b41c300388fe7878e162a393620c7818225896127b6801a0bc81e6070823d0bcd75a5e182db0d387da226423f258857e016834e1f697e5070ce162a0853a2e98b7a23f814e0b7863e19090f643c85aa3a1847a14b807224b89362b0819e0e884fa6af401b5a497be603864218083e1003c96207093620c788fe7879612258800e19d8c6249d801a48c92d20d3860216b41c34d8831e23f9e1e003923649f92961808556190834e105857d003c53a22382de23f89920e98bf2072857a0b68c7e361858a0e59a2616c893625283de0038465006c5fe4a3400703c81c20cb801a72a82f208f98e21fa8016) (ReplayFast.packedGroup 6 0x4b1804a4b6410b01e8182157811a00480ba25880063b0810a0d386a23398cea3a28cb2379815a0a4861e1a9837e0c3854e1ad9786032863e15d99126d4415b3b0811a00480ba25880064f989aa1e687d2510877e08193fe1d481aa1ea410b046801202e80064ee8292187815a348810908fd612487423758495f9042c10a4ee42330b7866a0ba411b79d846a25a9342018811a236896a21287b2662806212f800608c860a187939a46993962e3818618b42330188ece2369ce625a884a01884be4d0800608d823e2e38d463b18a1a100807a063823108fc0724b64237236896a2129ce60018b8e78a8d460af872e100807a06082336b98bde6b642270e98235077c96211441db1f88449064cc6600140132f38011053caf62ba8b0200589ed050cbae08c410b77e97e5020d3ba191933d01ccc5e001404703195d1001c006004804602080ba23c9ce60208006004804601c805e5ec80ba26584860ec8272387408301180720049cd21ec8ec2662810a79d8b8e78a953a09f82be5a6807a05680ee157818214a8d9e05080821a386064fc862e4fe41435e5862e5e9410b0119cd22008ec201c801249e92d64b092922599e7678a91be09f88d2019c06634f4083190824a6044073001801201c804602e80820de81a2387805e01087ea01d98bd020c006004807201180ba45b917202095f501cc04625a934201c866a0428016046c96a2368b8e78a8ec60af82ae2778b8625281d9042c1de2c287ea1eb407301c80460429e760ed407303d804701c8012001895a04680466008e1e017834e1f599060698cde14a9d2e390899a2168a223b395f5011de76011411b0119e7604680120018c6239798d5046c04679d857a0118012001917245b805e04c811a57d8c6273398d674b8b0673096c638f8dee62f8b3a00e87fe2309881046c13e069409f1d5811901cc012011800679d98cd011c0120118a520278c62004807257f980a08f8b71027c072011800600480ba636960660482ce19182e2064827e75498921f398b501cc0460048a52004804601e8072318981262d834e232895a1af85ce14a98ca3908c7267687ce62440730048046636980a192834e01e80720f092f6060855e02797ba19a819e69e409f004860615f896662b40730048046636800602e980a303864a0d3917e01e857a07298ae1af8cde362863612c809e5ee837619a85d2152894a7978071027c64a18182d200fcba23038d723628aa2179863600f879d024c26e2ca8431011c0923b39ce27308bb62ef88822638c12001801202e89720269e5e0118006004809e02e40473de8045027c972256809e1de84f1027d01a0504093004917e460800602e9cc2011cdee03b403f10184b23594013027804600f8011011c09e01188e2787814e024895a79f869e12e827e33484fe31882a9053c092123814e3189025053de7e1a780bd024de7605383ba4d88cd2024994219e9c01053de7e1a7900e02f4047001809e2de93620c7814e2ec9e1e21e851e011805e22b86c62599cf2337852a74b8e42089826a2668c6264c426b57c94022dc97fd089cb7a69580160c0414f4d8831e053805e334838a0d09cf23379d2e7338131053d5f25eb9682193834502bc64e02b411b1ed82fd024c0920b0409f001814e04698e20898b7612e9e7e02792ed089d612387805e061896e4d098e22de93627b6819e46e801e6718b2e12d417f1fa81de5ba9985046c14e001811a318817e0899e765ff9e763858a922a3968261f972e7b685e20174227125822609a83f242d80bd09ad7fe50081320d38269089c17e19482260b1860612e827e4d8807a7b681821bc868d089c6525ff94020d386064d8972e7b6854e06cc966017417f1258e1e3c580bd046c14e001817e79d811a1239e7e1a781b1046c48e046980d05fce1e300805e634980625981861be852a3908e3a63b9885053c32e053800605f822631882c779d9e7e1a78f6e02f4227001814e318817e23882260fc936202484ba79f809e2dd897215e807a74f84b65ad8a8e0f7969a134417f05f81320b18c620e794010b1cc625ff834e05f813209ac64a303916645a82fa0bb8bb219a85d209a85f624d9682160859a185863258785a61678d9e715868e1178e8672c417f318817e45a9166045940105fcc620b486061948ba25ff834e303936201e96820948d9a35c8d8a2a89e4618d879e10184b22b681ca652414f0cb8006300849a053817e79d81b312e827e2dd88e22569e1e06c834e34f8ce63a282aa19082c617293f50b1c8ca5ae42ab2dd897223890c25ad41b32dd897223890f25ad417f126805e45d980605f8116502417f05f97b62ec895a2de851e01e98861af87ce64e417f0d3895a19086064d8807a16b9689053d8d26039e76046d8b225984ba09f8d3e14a8d9e3398e8a3378d7279f809e2dd88e25049e1e5ef96ba1908606215868e0c384462a29691041c2de0e982a903cc7ce3a44093181861658e406b0e98119012c962)) (q (ReplayFast.packedGroup 6 0x138012019800e02e8b8e00990b602040270138066733864e33f8e8a3a88025013c1920138c122af804601c900e013801a0be801256095a203e80ba2e380833049cc279788822ef8bb6106404f064804e01cc01a0be804600180123198c5e01c82ee19a85d224d833e252815246291920dd80ae02e83ca2d4961a020810902bc3762e39e5e58689ee020cbc606540733b3806701e80063178c6600688d618782fa011801276397be0b4980e03e864202e89722e389aa25986be0198cde09f8d723549cd61774027304801a00188d618782fa0048b9a0b48df65ae85de02e827e16089727978b8e754819a586869e1b580261a2404f0118072580401b0648006317801a39780fe006804e02080464be80ae049857210784aa12880460d082e60018a966239e7663480b211f827e06a40b310798e502bc0060119692186834202b98d225899461b7800615f811201e40af0118822664401b013808201180fe0d080b202b801a49d9e765eb9cc211f812e5e4827e0129781006c08279d801a0119cc206c84fe09f85c102bc08279d8342011800602b927642e90b65eb88ba15e8b0673096c637b97925e89de62ce8a5a1ec87fe5e086e61ab871a5ab9efa37340af7338cfa14a80ae01e8342011855673c967502cc0fe0d089820208046001918646397be763995618282d673380ae33e8cfe14a8ea2179999220288ba2588dc613f836e29280b20a2829a1b78436104807a349817a31d40ff011801a0209e7657c800622e96020139216404900e568834e15e8b0673096c637b9de657695e62ce8a5a1ec87fe57286ae1b9871a3739efa557404f03f8e5e011804e157973d013c0460209992258800622e980e013994603f834200681e60ef807a1a8854e339861a2f888365a4883215d827e6fa8fc61699ee103fc04e01180fe0d680ae04086465d441030209e760d0801a01181e60ef800602b813222e89627309792061990615f8ce62f8883677c8fc503fc04e006804607983be001867a14497bd013c01a01181e60ef808200195a2580804e56082e6647953e18685626f58c1209e404f0d3801a0118082001860a1909e7657c8962056955d006c0063178192020807a3b38046462919203f92fa006806a0d581ca0e982de2fc8226743887e013401b01180fe4be918a4648106634896200181021b7801a044c18e26a40ff011919246282de001818215780fe19a999260389621a88ce633a8d0632c8122044988e0469692109902e22085960479ede761412319a82de0ac82a610a82320759d8622783227ab411b39689a9044c2de0449d0a03281221a481fd03fc04600197be1829992258980e0d3864205640830018c5e064804602094124df93360d08e5e4e785364fb40830018c5e06480463b39411011c006317811a004804625b80fe48880ba003807a25b80fe1b8811a0048006011922202e896222e83420de9e5222088860819cc208089aa1e680824f98be22f79cf20638cde339857e74b8d061548556693935e21a872208780ca1679969081c006011896e03f92220d0837a07b8206733823733e852a73c89a9081c1ee4e94203080811a0048006011896e03f922202e896222e834226a879a0f59cf1080c11a004804625b80fe488800e02e40ff0018c5e03f40d717e80d506cc96206c41eb1fa804103fc0fe07a8e5e011837a01087b20468e1e3b09c967308b9201e8342080926e14d92c9080c96200188ba20283420809cf206387563378cea74b8de6733877e1ab9265080c98249a92b673382d677741eb04680fe387896200188ba20280460d0837a4a58ec270e80424b191c21fa88f24b992da1b9804a1ab827e07a8d6203289be105807907ac9820de800677185da15b927d03fc0fe39780fe01183420de811a0018ec201087b21fa89aa64180763378ce663097fa61e885274b8d0622e9c3a1ab853e69393fe09f886a23c824635840ff01183420de811a03f80421ec807a157890602b8ec207b9cc21fa88f2229974e5e2979e5de814610e853d02bc00618280ad03fc0460de80421ec807a24180fe1fa97a903fc55e011811a00185666d68962601404701c80fe2008e2e2209cc2011410b663847a30e4047042834e046801203f9a360ec80ba75f896e001933e011829206ac04a26a410b03f880238b888273080fe75f95a903fc10a08088f258480fe47f834e0468e1e2588e2e1ec8ec27259206483920a01e86ae1d59cf20639a5903fc10a06a834e304896e2618202584809a23c8e2e03f8bc20b983763f084cd03fc11a08096123b09c9601e855e001892218f81ea258854e1828bea55c957a55d8be203f41eb1578006017957e259860a15341ab042820258488f2046800656788ba3fc8e2e1ec8c1225b89860268ec27259cc2564959a37b959610286ae07a8c39056c55e153410b042823e042811a08d896223c80063b0961238b89aa56a95d21fa81861ab95ee14286f9042c11a00480ba042929647082920d38ec2) (ReplayFast.packedGroup 6 0x12c0061b8982648893d260e82920019d7e012834257040c725b806206d922203180f602e40c725b81b61b89222018800607980c660a93d60a4800675f95c60d08049031dd7e258880a25b86e2488800601e818e03193aa4ef834e30386ae04c810a4f141e700193c275f822e56c41b7018800600492b24a781b6387998a4a89cd21ec8b8e01e818e18b41b73b0826e001929e259880a1ab81e6584827a07a83424a8828a06d8079079c0064a78ec209b91ae0a2807a077c34e02741b7303818e04cc7b60168dde73a40c70a4800675f827609c84ee5f0409f1ab82920779cfa0dc406302780c650e950654b801247c94da25b922252f93260d48c0e2dc8cfa018810a54785fa54440c7027801275f91f1027c0c679d80c60278061031c012031896e4888131031c09e06d896e0318802794887e0ac81e653294ae53794d250883660d48c0e25f8b960b38cfa17e8f9a53387520ce41e763d8c5e26a94c250f952253d8b7226082ce2028cfa33f8a766688bd237186e6042951506dc01204c409f0049d7e04c4013079801202781b660e94da58495c201d81ea61241b70278012001952e06d951e584943a5418ec266294f25448eaa37f8d0a73294bd06dc006584943a19588f238b87b254180d750e88f20798ec207a94f254486e606e8a8625d82da38082d60328c4e08594a5027c012079809e035983e537961257181af01d81ea61340d70049e7600488f238b87b2739961202781e6034819e03581b201381ae3b081b601d83426418cde3398cea3628d0620d8de607981ea60698425f288521ab8e5a19c8c0e18d87825948be212c857628341b7563829a303834e1af880a07a8cde01695b506bc1e65f195b21a881ea33780da60b40d753294ae5348c4630386620d481ea53380fe03540c30d081e1027c00600481e63b08c5e26a94f6584943e53081ea65b9515004c0c200498665f58c0e4f4983a536834e6418cde3398cea33c883632c809e609838208d8225027d4da25f93d202782261fd9cd1027c186259880a077892601686aa1d9984a73787621cf401303080124f5930e4ea8c0e0d393c23b093be1f4930e06189663d28f5207999063378ce633a9dba20d8de6083822666293c673a831202781b606b805a2b78ae21ac9da9083cec24ef896e4f0930e2598f4e3d5880a1ab867201687822d48bde4f18ac630e87ea06785c66bc8a1a6bd4013084896e03081e6034819e06282227349e2a2e380b21ec827e0af953a1aa872e0fd8552004820e18b8ec26629819083cec253140130048cae0834223034818a079819e089880a25782220a481c20d88cde3398e8a20d844e0778be274088663b097c260a8c0e0d38d96016876660687ea6b54223034818a079819e2358ec253180e21f486ae02a94ce1fa8221084c0c253297c60d38ec260580e2084823773487b207980d20139e2a2e3827e54e83621aa8269084c22606c82920f28be233d420f0389975030c21200194be4c9952e1928ec253c800654187d20388fda3f481e6520855e30b820e32a8cae32c8de229d8d06369868e18580c25479e2a2e3827e54e86aa00440c3234895e31386ae19c82860a5877e1c7872a1d686ea1bb954a030421308480060ab42131878212001807a157818a3178ec208d817a1f4820e32b8e8a140830e040827e78a9521093cb8609342cb26082d62e69d260ca42c71b988ce26082d62e6830a18942b30ab930d08bc2b208b40db0368c422a142c323483ed0accbe209240b718182d219080b508dc00608d42af317932904dc2d204d406f72d9b1a72e9c727189ade01b866d01cc0721399a990aac18a02a42a722f83ed04dc8be0a481360d8414b09f829205298590a7d0fe0018fb10a6d5ba00194310a2d28200191d509ed20200191c509cd5ae001942509bd29a00191dd09ac012339425b09199965dc42470968245092c2ce0d089620a48d3a740424763e956d08fc2927999d0108cd5c208c93d108dcc5e53d42330ea823102ac95e02a423323c8d85089c0ba53441ff07f87ce1ee9819087d82a3169825080c2023f242074f386125db42030019111065c19611c8c5e31898ad00bc02e7314193064800605641ff60887b661141d737b99e106ac6ae4a6419760f98363169839064d2ae4ac8c5a4aa417b4ca80e253d415b7ac81530548c66318952d054d526317952904cd1f631791d904bd1e25328562515412347293020389451047c8b60bd411b60d98521ab9821044c11264694c21949489044d4ae537865e523410b1b481d22c28e5224b887e794410750a94261ab9431040d50a1ab94f503ec0fa52b866253740ff47681ba53340fb195864653040b316d8b55020d99a56c401303888d23418e8a004407313884e9019c076610404f0018182063929d011c0766124027009922a03a9299009c0e2037964d006d2b20379661004c3ea0a7400f0a481c1001c1920038e5e013834200680060118c5e01e980e08d8b71003c04600682fa)))) (q (q (q (ReplayFast.packedGroup 6 0x3f3800644540735db8006528406f78884b62a08141019d0ca4338115018c8c6615405f16d85b212d9d7664984a5015c4661e28139011c46e0ae84b500cc8fe3928bf60c9402b2c286c21b4402719182f2353402319185561859289007c8b27ae401b765805d004c01201740170ca95bd004c34e015400f003801a00180d1003c01a008818e0049c96001800e3048ec25b6801e60997d6615984a22d80aa0d380ca027823200581a200180464ab401700680063d380164f4400f0088012725801a0018bce3048ec2007800e089961206880260a6400f00680123048ec2007800e008818e2599c9600180320de834207b88f20688e2e1ec802a0db8cde33a9d2e379804201d81aa73a40435f2832a5d940333b0818e2599c96001803258481a256d958e020827a6608a9a1a840333b39331009c006019400f2f38022006800600482fa3048ec207b801e39f9d7e089800e4a081de4a6400f001800e5f0975e0d382d218485a1005c012725801635240230049c96005801a001829e60b8d4a3048ec260e97c60079816233834e01786e620280222d48b8a2db814e5a597620f282ca4f0961256c40230049c96005829e304896e30e961a2b58ab5006c012008837a006824207b401b008837a004806200680220049c963b0837a0ed98f2010819e00a802673088a679d89a21ec898625b8c12026807a2488b0600c863e30e80a62d48b8a16d85ba28b833218f888e0218b361208a5a293849205c852619f8436253833e6849d2e366860a01c806d029d51e03591f101cc0721a3408715d84f60578522180860a51740332c18b2a00c81d500ace5e004402703f94da476948e53194ce03182c5008c02625b89ae200802673988760048c12261896e00a8aba22089ae067807a0048c1225b863a2c7802230e402700480260eb80630ec81ed009c01225b8c12009839a3ac8b7a012cb0e30e402701e801a004802647183b650e80420629e760a688ba1ec8f8a3e38c1225b9c963b0942e04181c62d48c3a2c481d5009cece004401f2368b8e093401b0068a560068012541896e090884226b94ca52d9316538801e50a81620388802478401f0079d7e478401f006896e21094e200482424c5801e532401b00683b20eb81ee004401b00496da00694ca4788012541807a52d855e6d68e5e525402316d8481006c01a47894ca50a83aa4c5801f0048e7e01e94b6525855e02d401b3b094e1004c01263888020128006007801a571983e06b92b1006c04a001801e60f80120cb92b206196124f5896672a8b7a086814a5f6977261681c20d382d222f8e6260a801a747401f00498e2295802608e896e4888ec2007804a0019caa086867a09180d200880620639aea020834273c8cde74b9ace306938d018c0064f080860174027004804a0078ec2009800672a821a385867a09180c206780d20ff804e6ba80821ab834209b81e25d7402729583b6001929e56c82b606c800672a97c65d880d21a884c26b3401f004804a3b0832e584800672a821a034804e036801e46b8e1e0a281de09b401f0cb804e584832e72a80da06c800623b93620078026018981e5da80a659540630a4827601840db001929e4f0805e60597620388135006c0ca0fe8019019c0663874087001976256c866602140c3001829a387805e0309769007d3be4f091ae1f493ca22d86ae007934a03989be4f187ea674936668e40a723482d22e8897e00180a23328cce14a817e64198422459609018c00609b975e0618135012c01223b804a0cb92ea76f40232899d7200884dd012c012638804a1fa806247d94de54580a64ca9612037943d029c01201894de47d804a08680a5018c01263887ea005896e23b80623b79d5d018c01263887ea005896e23b80623e99d5d018c06200498e21fa80161ec896e01288ee048812e584821a0368fba75740db01e818a036943219581ba2a18ca604240db25786ae22d80aa66081c60398dde2d480da1a1412f04898e21fa931a086936201e931e4c08c3622d80e602a412363887ea3b087b24c494e6584942619581ba2a18ca601e810b0629ee5018c0123b0804a018826e23498e21fa91e625f9caa08693624748e1e4728ba20b4880a1ab80ea0f1406300498e21fa8ec2012806253194ce23480e2086807a0aa94d1018c012012806203888d263887ea72a821a4d8807a7b6818a0fb949e02a9499018c0123b09caa086936252494ea0189eda0a940df1ef81ba09580dd03dca2e0ff84b5037d4f63aa8dfe3428cb678b820a52a81ce51840c71f487be53940a70be94c2548825653d817a02994aa0b4860602d8c8a1588cce5188a762d18b5219c40a754881020be88ee2ec81ce1189462007861668a40630be80de048404b004804a63887b223b94ca478950a4c582b6584805e50a8ec21fa94e253e88b606e80da329820a51582a241594962e480a5012c0123b094e247894ca72a936252d949604b80b5004c0c6018800600492ae25b804a03d9855) (ReplayFast.packedGroup 6 0x476801279d94d200794220d4802a5378e5e248948e18f94ca0b5816900ac01a003801e0ef800a508801279d94d225488b247694ae3e98faa0348c5a27094da5338b7a4d898ee00c805e011806e0678b2e7b18055007c00a0049e7653488b200691da0348ece5378c5a536936263b944e53294c60628e8e1f58e561564013002801a47694ae4c380123b39422397948e0ca9d2e38f8b625324013002800e056801a002930e47693625138012523808e5324013002930e00494c9006c00a52b801a79d94d200796c6533802a5088352397948e19682d614c87ba532402b007813e006401f002801a79d94d252b800e00794220d480fa056887a63b948e53194ca0b587ce14c401f002801a3e98faa0038116056401b00294ae4c388ca532801a30496c6533803a38f9d2e00794220ca8abe523401f3b3801b002800e056800a53289564c38fa63ea8b7a4d8944e004948e03c8086531401300293625138b7a2328ae60fc94c612d94d21f380ea29692721ab8d35002c0d2256800a004958e0d0801a0a281820db852a390801e4ea9e765f381be5f1401f2d897c5006c00a004958e0d080d20069e765f388b200780120069e765f3800a5638342034800e5f697c60639cf22268cde1f39d2e5f09ace23e974678781f1007d6c65f285ce5f1401b00493aa232800a00383ba563834203497c6173806a5f24013002895a034834e004801a79d801e63c804e031836e337852a74b8e4200a832a01880a500ad5b206f8299007c01a004834e030401b002800e00483be0d3895a034801e2638c12013819e0db990e337852a74b8e4200680d60ca8cd200a897203b816e07e80922c59696426402b13180ba3a391ae08b92ad007c0120d3800a25680d2003804e0db8cde14a9d2e390801a019801e06581923a38b6223193d1007cae60fc80a9006d5b24808b624cc40130d380d20049e7600698f200a801e17388c622c9855007c0d200a86be3379d2e002834e0049e7600696c60078e5e010402b034800a0d3801279d801a5b1801e63c895a60e982e23180d633e9d2e38f899a1f098161279cc22298129007d5b20a695b622c85cd006c01279d834e034800e0068196069818e22c889a17387ce01f86f6087401b0d380120069e7600280d22de853a385887a63b825a007802a1af85ce3379d2e0ca804255a909e1fc806d00aca822eb8ba644090fe60f9762393852e3a1847a303803616f892e2b684b22b0401b79d800a03495b2571829a0638c5a22695c21f398ee09c40130d3800a034801a5b1802a33480123379d2e035804a73899a5012d3d210393c5004c01a0e38c12002800e0ee834e25680d21af836e0da90fe4f0817609f80127548b8e03b819a0248dee18e808a099402b56c933202695b5006c00a00383ba0d380d2006819600a93d623285ce01a807d006c0da002895a0348b7a0128cde14a9d2e39080662b983f2007899a006809660f927260a40970d98095036c00a00383ba0d380d256c933223285ce01a95b500acc5a00a93d1019c32a0968065035c32a029ce5e5d8409b23285cd019d9a64e3404b1af80a64f0400b034800e0029e7601297ce22c80660a281825f18e8e06f8e422478de205986ae5f098ee0264067012800a003806604f81f1012c00a0d3804a3b380c1018ce8e06f8061031de7625680d2013836e14a8e4202a84563be8efe4a788b222685ce1ec92a26858b020768bb637b8a7e2cc40ab256801e02a899a3a387ce4a640c379d895a034800e013836e14a8e4203098ee064819606f81a5030c95a007899a00680aa3a3927246c40ab4a7848a605407f6138c5a612404b002813e00282820d39e76034800e0128196069818e22687ce087404b0e98049002c00a003807e026cece07c407f00293aa432895a0348b7a4d8807e590974618382d25f1818e03c823e5f097ce23d851e1b29d6e2e98419002c95a034834e026800a030804e0db852a39099da3b380a9030cece026800a232834e25680d260f86be173852a6138e4267687ce1bd982902ad2b21f5983d002c09a034800e30f8c5a002802a4ab83921f5819500acc5a232834e25680d260e86be173852a6128e4267687ce1bd9825002c09a30f88ca0d3895a034800e029852a39099da002802a2d885ce1f392a231c91b100ac95a676929e12287ca6058c7260b400b4d88b7a034800e00a85ce072858a00281fe4418085002c57a0728992002402b4d88b7a26481ca15e858a43f808660587c260b800b77386d22c2826200a887e227888a05c854619a8009029c34e25686be0da9e26004409b0268ece4f5409b25680d231693d22de809646b86a214a8e4212296664ef40973d38f56256809614a8e4202193be230809a26640971af93c101fd3625908b7a0fc8ae612d97c65f397c229687ce025406b15e898a77387f21b481d2222892e250825e01f9d65012c06a2528936072858a15e8b7a045804601283d9026c7ce4f0408715e8229020c0b20154077)) (q (ReplayFast.packedGroup 5 0x69e8b7a13d866a00080726a280b62b58ad238294ed005c00e0028006535887a0544013003800a00194d60808076004800e002800654a94d6005801b3179525005c006003800a4c8801601c952a51f94d608080762de9362021945a53b855603a82c1005c006003800a53585d224d81520dd800e002820201d8b7a07d40130458151001c00a003800603497d20069e76614896200492aa1a88cde74b801e6188c122af8ece005976d007c00e0028006034801a79d80124aa819e60d985225897d21a88cea32c8ce620d8cde060880a0d3897e3038d9601687526119922608811a1f48672163965a4d8857612b9d426174013001800a003801a79d9852258880a5f4834e034983606386be3378cea74b8de60079846004805a0a08c0630395be618832a2af976d007d7d25b186d2618875225f8629004d84660d811a004401b001800e002820201d93ce0068c122c68abe3b39cc2617820656f8dee09280ee614401b002800e00197d20d380d2618897e303801a00792aa0f0818260d819e25986be6428cde365805a1d49922611401f006800a00380065f49862303897e4f3834e034820201d857a1bd984660d89661af87563378ce63658e8a202886221398522e3897275480b2021827e617810e74783165db80ca188996a596401b001800a0039822006800e00280064f398224aa80e203481820f097d20d39836067809e05199c2614855200b8972020401b001800a00398624f397d2034801a56f836633e852a1af9835006c57a003800a00193ce5f4834e034820201d81ca60d86be0278cde614801a5db865e0b4803e08180be617401b001800a00393ce5f4834e034809e6148972080807617482ee19a894a02b401307f9ce9002c00a0018c66004801a00794be5228b7a63c9362146848e4c2944a52d833603c94b1007c00a00180120069ce2304807a319801e79d98f25478fde3f594a63759cc22c1943a37b835200982d614c945e1ec8051007c00a00180120069ce23048c660078fde3f594a64c982d21818dd67308b0650e8dee0d4928a03b85525479b4a2ce401f3348011006ce5e004c07a0028c62001800e0548fe23f994c22de9362518801204494aa09486020098da236a943e3a28d42006932a79d98ee045952253d8d5e47d401b23282d2028831a47d80ca03a94f61478a8e1ff80cd004c00a318800600381524d8946221e83f22b9932a54894f6542810218580ea49c87ce1408e45002c00a52b801a) (ReplayFast.packedGroup 3 0x54094ba51f94d608080764c8801250d83ba19180220b3945a3349526187928a154855e47b96c60a39cc254394ee2e48dee04780ee54640133b38003001800e00294d60548006003800a0049e76546800252e94d654a864a540936221e945a63b807219e860253b80f66674013001800a003800250d952a52e947e5359322008945a4d88019000c00e0028006535950251f801247b819e062800200580720548006003800a79d951a54094d64d8945a63b860253b80f605540170058003001800e002950251f801247b818a535855e06794ba54a864a08080764c883c20549a6e))) (ReplayFast.packedGroup 2 0xe0028006535947e52e8002304801663c952600494361918abe730807222088a62e482d6182832a6d68cfe154855e1558ea247b945a17981264ae840674c40170008006003800a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2644:=zu 51 0 [49,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  intro h16 h64 h78 h87 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u93 := (R u126 (R u94 (R u90 (zu 29 1 [28,25,61] (by decide)) 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 (zu 29 1 [31,25,61] (by decide)) 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 (zu 29 1 [25,21,61] (by decide)) 90) 94) 126)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25529 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z932 u86 86),(zp true [11,41,47] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u120 Z2095 120),(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z167,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),Z167,Z167⟩,⟨(R u87 Z1179 87),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R Z375 u16 16),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1418,(zp true [14,47,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 41 0 (by decide))⟩,⟨⟨Z568,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z568,Z568⟩,⟨Z1841,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z1841,Z1841⟩,⟨(R u120 Z2821 120),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(zp true [7,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [19,35] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z994,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u86 86),Z994,Z994⟩,⟨Z2204,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z2204,Z2204⟩,⟨(R u64 Z3220 64),(zp false [17,20,30] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z191,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z191,Z191⟩,⟨(R u87 Z1196 87),(zp true [14,19,62] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z396,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z396,Z396⟩,⟨Z1573,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1573,Z1573⟩,⟨bk49.2.1.1.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 47 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1886,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),Z1886,Z1886⟩,⟨(R (R u120 Z2892 120) u128 128),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1018,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),Z1018,Z1018⟩,⟨bk107.2.1.1.1.1,(zp true [35,41,59] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3324,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z261,(zp true [47,59] [32] 0 1 (by decide)),Z261,Z261⟩,⟨Z1254,(zp true [14,26,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,20] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 27 3 (by decide))⟩,⟨⟨Z460,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z460,Z460⟩,⟨(R u64 Z1632 64),(zp true [19,41,47] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u120 Z2665 120),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 53 4 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1966,(zp true [26,35,47] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u90 Z2988 90),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [26,62] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1068 u23 23),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨bk43.2.1.2.2.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨Z328,(zp true [7,11,62] [] 0 0 (by decide)),Z328,Z328⟩,⟨(R (R u90 Z1357 90) u92 92),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [7,35,59] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1755,(R (R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u93 93) u102 102),Z1755,Z1755⟩,⟨Z2731,(zp false [5,23,30] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 62 0 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z2054,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),Z2054,Z2054⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z959 u23 23),(zp true [11,47,62] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z176,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z176,Z176⟩,⟨(R u87 Z1183 87),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z380,(zp true [7,14,41] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1423,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),Z1423,Z1423⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 41 5 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1853,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2869 120),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(zp true [7,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [19,62] [16] 1 0 (by decide)),Z35,Z35⟩,⟨Z999,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3261 u128 128),(zp false [17,23,53] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [38,41] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1201,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1201,Z1201⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z400,(R (zp true [7,21,41] [] 0 0 (by decide)) u86 86),Z400,Z400⟩,⟨Z1579,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1579,Z1579⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(m.conC 10 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,19,41] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1890,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),Z1890,Z1890⟩,⟨Z2946,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩,(R (zp true [11,31] [32] 0 0 (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1025,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨bk107.1.2.2.1.1,(zp true [35,59,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3328,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zp true [47,62] [32] 0 1 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1279 u26 26),(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 28 5 (by decide))⟩,⟨⟨Z472,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z472,Z472⟩,⟨Z1678,(zp true [19,47,62] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨(R u120 Z2672 120),(zp false [5,17,20] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(m.conC 3 (by decide))⟩,⟨⟨Z753,(zp true [11,26,35] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z2017,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z2017,Z2017⟩,⟨Z2999,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩,(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86)⟩⟩,⟨⟨⟨Z150,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z150,Z150⟩,⟨Z1099,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1099,Z1099⟩,⟨bk43.2.1.1.2.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u87 Z336 87),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1364,(zp true [14,35,62] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk113.1.1.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1779 u102 102),(R (R (zp true [21,28,62] [] 0 0 (by decide)) u86 86) u93 93),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(R (zp true [31] [16,32] 0 1 (by decide)) u96 96)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z2062,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u96 96),Z2062,Z2062⟩,⟨(R u64 Z3053 64),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩,(R (zp true [13,59] [16] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [14,59] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u87 Z968 87),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2155,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z2155,Z2155⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z182,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z182,Z182⟩,⟨(R u87 Z1187 87),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 18 0 (by decide))⟩,⟨⟨Z386,(R (zp true [7,19,21] [] 0 0 (by decide)) u86 86),Z386,Z386⟩,⟨Z1433,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1433,Z1433⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 42 3 (by decide))⟩,⟨⟨Z602,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨Z1861,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1861,Z1861⟩,⟨(R u120 Z2878 120),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(zp true [7,59] [32] 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1003,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨bk43.1.2.2.1.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u64 Z3274 64),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [38,62] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1218,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1218,Z1218⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 24 2 (by decide))⟩,⟨⟨Z404,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z404,Z404⟩,⟨Z1588,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1588,Z1588⟩,⟨Z2648,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩,(zb 48 4 (by decide))⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1036 u92 92),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3359,(zp false [23,30,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨Z2479,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2479,Z2479⟩,(zb 31 2 (by decide))⟩,⟨⟨(R Z484 u26 26),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,17,33] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 57 3 (by decide))⟩,⟨⟨Z776,(zp true [11,26,59] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z2043,(zp true [26,38,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93)⟩⟩,⟨⟨⟨Z159,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z159,Z159⟩,⟨Z1107,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1107,Z1107⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z348,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z348,Z348⟩,⟨Z1384,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1384,Z1384⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 37 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,38,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1784,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u86 86) u96 96),Z1784,Z1784⟩,⟨Z2804,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z2804,Z2804⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u120 Z2081 120),(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u64 Z3065 64),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z986,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z2178,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u96 96) u102 102),Z2178,Z2178⟩,⟨(R u126 (R u94 Z3203 94) 126),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3203 94) 126),(R u126 (R u94 Z3203 94) 126)⟩⟩,⟨⟨Z187,(zp true [35,59] [32] 0 1 (by decide)),Z187,Z187⟩,⟨(R u87 Z1191 87),(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z392,(zp true [7,19,47] [] 0 0 (by decide)),Z392,Z392⟩,⟨(R Z1489 u30 30),(zp true [19,26,35] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 44 2 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1876,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z1876,Z1876⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1008,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),Z1008,Z1008⟩,⟨(R u43 Z2225 43),(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3318,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3318,Z3318⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [41,59] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1233 87),(zp true [14,26,35] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 26 0 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,26,41] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1617,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1617,Z1617⟩,⟨(R Z2653 u56 56),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 51 4 (by decide))⟩,⟨⟨(R Z696 u30 30),(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1956,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1956,Z1956⟩,⟨(R u126 Z2983 126),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [26,41] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1042,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),Z1042,Z1042⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3395,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z305,(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),Z305,Z305⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R Z2485 u128 128),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 33 0 (by decide))⟩,⟨⟨(R u90 Z499 90),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1743,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z1743,Z1743⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨Z821,(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),Z821,Z821⟩,⟨Z2049,(zp true [26,41,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102)⟩⟩,⟨⟨⟨Z163,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),Z163,Z163⟩,⟨(R u87 Z1175 87),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,27] [46] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 13 5 (by decide))⟩,⟨⟨Z357,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z357,Z357⟩,⟨(R Z1408 u92 92),(zp true [14,41,47] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2522,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,(zb 38 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,41,62] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1807,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),Z1807,Z1807⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [5,33,39] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,(zp true [7,26] [32] 0 1 (by decide))⟩,⟨⟨(R Z907 u26 26),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u120 Z2085 120),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u93 93) u102 102),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z936,(zp true [11,41,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R Z2097 u102 102),(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3105,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z172,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z172,Z172⟩,⟨(R u87 Z1180 87),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨bk45.1.2.2.2.1,(zp false [5,6] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨(R Z377 u16 16),(zp true [7,14,35] [] 0 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1419,(zp true [14,59,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 41 1 (by decide))⟩,⟨⟨Z573,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z573,Z573⟩,⟨Z1847,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1847,Z1847⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [19,47] [16] 1 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z995,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z2205,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z2205,Z2205⟩,⟨Z3237,(zp false [17,20,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z192,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z192,Z192⟩,⟨(R u87 Z1197 87),(R (R (zp true [14,21,28] [] 0 0 (by decide)) u86 86) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨bk109.1.2.1.1.2,(zp false [6,30] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 20 3 (by decide))⟩,⟨⟨Z397,(R (zp true [7,21,35] [] 0 0 (by decide)) u86 86),Z397,Z397⟩,⟨Z1575,(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),Z1575,Z1575⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 47 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(zp true [11,19,26] [] 0 0 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1887,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1887,Z1887⟩,⟨bk49.2.2.2.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1019,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),Z1019,Z1019⟩,⟨bk107.1.2.2.2.1.1,(zp true [35,41,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3325,(zp false [20,30,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z262,(zp true [47,62] [16] 0 0 (by decide)),Z262,Z262⟩,⟨(R Z1275 u26 26),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,23] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 27 5 (by decide))⟩,⟨⟨Z463,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u93 93) u102 102),Z463,Z463⟩,⟨(R u64 Z1634 64),(zp true [19,41,59] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2666 120),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 54 0 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1967,(zp true [26,35,62] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u126 Z2989 126),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩,(zp true [11,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [26,62] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨bk43.2.1.2.2.2.2,(zp true [38,47,59] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 9 5 (by decide))⟩,⟨⟨Z331,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z331,Z331⟩,⟨Z1360,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1360,Z1360⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,5,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 34 5 (by decide))⟩,⟨⟨Z512,(zp true [7,35,62] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1756,(R (R (zp true [21,28,38] [] 0 0 (by decide)) u86 86) u93 93),Z1756,Z1756⟩,⟨Z2734,(zp false [5,23,33] [] 0 0 (by decide)),Z2734,Z2734⟩,(m.conC 6 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z2056,(R (R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96) u102 102),Z2056,Z2056⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zp true [14,59] [16] 0 0 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z960,(zp true [11,59,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z178,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z178,Z178⟩,⟨(R u87 Z1184 87),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨Z381,(zp true [7,14,47] [] 0 0 (by decide)),Z381,Z381⟩,⟨Z1430,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1430,Z1430⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 42 0 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1856,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),Z1856,Z1856⟩,⟨(R u120 Z2870 120),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩,(zp true [7,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [21,31] [16] 0 0 (by decide)) u86 86) u96 96),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1000,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1000,Z1000⟩,⟨bk43.2.1.1.1.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3263,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [38,47] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1212,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1212,Z1212⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z401,(R (zp true [7,21,47] [] 0 0 (by decide)) u86 86),Z401,Z401⟩,⟨Z1582,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1582,Z1582⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 47 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,19,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨bk45.1.1.2.2.1,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2949,(zp false [9,23,39] [] 0 0 (by decide)),Z2949,Z2949⟩,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1027,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1027,Z1027⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3339,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [59,62] [32] 0 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1283 90),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u93 93) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2435,(zp false [18,23] [46] 0 1 (by decide)),Z2435,Z2435⟩,(m.conC 5 (by decide))⟩,⟨⟨Z474,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z474,Z474⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,59,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u120 Z2673 120),(zp false [5,17,23] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(m.conC 9 (by decide))⟩,⟨⟨Z772,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z772,Z772⟩,⟨Z2018,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z2018,Z2018⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩,(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86)⟩⟩,⟨⟨⟨Z152,(R (R (zp true [28,37] [32] 0 1 (by decide)) u93 93) u102 102),Z152,Z152⟩,⟨Z1101,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1101,Z1101⟩,⟨bk43.2.2.1.1.1,(zp true [41,59,62] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 11 3 (by decide))⟩,⟨⟨(R u87 Z340 87),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1365,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1365,Z1365⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,5,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1780 u102 102),(R (R (zp true [21,31,35] [] 0 0 (by decide)) u86 86) u96 96),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(zp true [59] [16,32] 0 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z2064,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u96 96),Z2064,Z2064⟩,⟨Z3056,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z3056,Z3056⟩,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [14,62] [16] 1 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z970,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z2175,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z2175,Z2175⟩,⟨(R u126 (R u94 Z3191 94) 126),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨Z184,(zp true [35,38] [32] 0 1 (by decide)),Z184,Z184⟩,⟨(R u87 Z1188 87),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z2312 45),(zp false [5,30] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 18 1 (by decide))⟩,⟨⟨Z387,(zp true [7,19,26] [] 0 0 (by decide)),Z387,Z387⟩,⟨(R Z1435 u26 26),(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk113.1.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 42 5 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1862,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z1862,Z1862⟩,⟨(R u120 Z2879 120),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩,(zp true [7,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [21,37] [16] 1 0 (by decide)) u86 86) u102 102),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1004,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z1004,Z1004⟩,⟨bk43.2.1.1.1.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨(R u64 Z3283 64),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [41,47] [16] 1 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1222 u23 23),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 24 3 (by decide))⟩,⟨⟨Z405,(zp true [7,26,35] [] 0 0 (by decide)),Z405,Z405⟩,⟨Z1591,(zp true [19,35,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2650 u56 56),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 48 5 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u86 86) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1944,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1944,Z1944⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1039 u92 92),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3392,(zp false [23,51,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(zp true [7,11,26] [] 0 0 (by decide)),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R Z2482 u128 128),(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 31 3 (by decide))⟩,⟨⟨(R u90 Z488 90),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 57 4 (by decide))⟩,⟨⟨Z808,(zp true [11,26,62] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z2044,(zp true [26,38,59] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96)⟩⟩,⟨⟨⟨Z160,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),Z160,Z160⟩,⟨Z1108,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨bk107.2.1.2.1.1,(zp false [3,17] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 13 2 (by decide))⟩,⟨⟨Z353,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z353,Z353⟩,⟨Z1385,(zp true [14,38,47] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 37 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,38,62] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,(zp true [7,14] [32] 0 1 (by decide))⟩,⟨⟨Z883,(zp true [11,35,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z2082,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),Z2082,Z2082⟩,⟨Z3067,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [19,26] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z989,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z2201,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102),Z2201,Z2201⟩,⟨(R u126 (R u94 Z3204 94) 126),(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3204 94) 126),(R u126 (R u94 Z3204 94) 126)⟩⟩,⟨⟨Z188,(zp true [35,62] [32] 0 1 (by decide)),Z188,Z188⟩,⟨(R u87 Z1192 87),(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk109.1.2.2.1.2,(zp false [6,17] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 19 2 (by decide))⟩,⟨⟨Z393,(zp true [7,19,62] [] 0 0 (by decide)),Z393,Z393⟩,⟨(R Z1490 u30 30),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 44 5 (by decide))⟩,⟨⟨(R Z616 u92 92),(zp true [11,14,47] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1879,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1879,Z1879⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,(zp true [11,19] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1009,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86) u102 102),Z1009,Z1009⟩,⟨bk107.1.2.2.2.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3319,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z247,(zp true [41,62] [16] 1 0 (by decide)),Z247,Z247⟩,⟨(R u120 (R u87 Z1234 87) 120),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 26 2 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [7,26,47] [] 0 0 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R u87 Z1618 87),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2654 u56 56),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 51 5 (by decide))⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1962,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1962,Z1962⟩,⟨(R u126 Z2984 126),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩,(zp true [11,59] [16] 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [26,47] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1063 u23 23),(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93) u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3399,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z307,(zp true [7,11,38] [] 0 0 (by decide)),Z307,Z307⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R Z2486 u128 128),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 33 1 (by decide))⟩,⟨⟨Z500,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z500,Z500⟩,⟨Z1744,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),Z1744,Z1744⟩,⟨bk113.2.2.1.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z2050,(zp true [26,41,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102)⟩⟩,⟨⟨⟨Z164,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z164,Z164⟩,⟨(R u87 Z1176 87),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 14 0 (by decide))⟩,⟨⟨Z359,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z359,Z359⟩,⟨(R Z1409 u92 92),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 38 2 (by decide))⟩,⟨⟨Z559,(zp true [7,47,59] [] 0 0 (by decide)),Z559,Z559⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2818 120),(zp false [5,39,51] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨(R Z908 u26 26),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u120 Z2092 120),(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R Z957 u23 23),(zp true [11,41,62] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk45.2.2.2.2.2.1,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z173,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z173,Z173⟩,⟨(R u87 Z1181 87),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,14,37] [] 0 0 (by decide)) u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1420,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),Z1420,Z1420⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 41 2 (by decide))⟩,⟨⟨Z579,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z579,Z579⟩,⟨Z1849,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),Z1849,Z1849⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,(zp true [7,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [19,47] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z997,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z997,Z997⟩,⟨Z2206,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z2206,Z2206⟩,⟨(R Z3258 u128 128),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z193,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z193,Z193⟩,⟨(R u87 Z1198 87),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u86 86) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 20 4 (by decide))⟩,⟨⟨Z398,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z398,Z398⟩,⟨Z1576,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1576,Z1576⟩,⟨bk49.2.1.1.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 47 3 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1888,(R (R (zp true [26,28,37] [] 0 0 (by decide)) u93 93) u102 102),Z1888,Z1888⟩,⟨bk49.2.2.2.1.1,(zp false [9,17,33] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (zp true [11,31] [16] 0 0 (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1021,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1021,Z1021⟩,⟨bk107.1.2.2.1.2.1,(zp true [35,47,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3326,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z263,(zp true [47,62] [16] 1 0 (by decide)),Z263,Z263⟩,⟨(R Z1276 u26 26),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 28 0 (by decide))⟩,⟨⟨Z466,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z466,Z466⟩,⟨(R u64 Z1643 64),(zp true [19,41,62] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2669,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩,(zb 54 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1969,(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),Z1969,Z1969⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R (zp true [28,31] [16] 1 0 (by decide)) u93 93) u96 96),Z141,Z141⟩,⟨Z1096,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),Z1096,Z1096⟩,⟨bk43.2.1.2.2.1.2,(zp true [38,59,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u87 Z334 87),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1361,(zp true [14,35,47] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 35 0 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1771,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u86 86) u93 93),Z1771,Z1771⟩,⟨(R (R Z2755 u56 56) u62 62),(zp false [5,23,53] [] 0 0 (by decide)),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,(zb 62 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z2058,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),Z2058,Z2058⟩,⟨Z3047,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [14,59] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z962 u23 23),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z179,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z179,Z179⟩,⟨(R u87 Z1185 87),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨Z382,(zp true [7,14,59] [] 0 0 (by decide)),Z382,Z382⟩,⟨Z1431,(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),Z1431,Z1431⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 42 1 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1858,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u86 86) u102 102),Z1858,Z1858⟩,⟨(R u120 Z2872 120),(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(zp true [7,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [21,31] [16] 1 0 (by decide)) u86 86) u96 96),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1001,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3270 64),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [38,59] [32] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1213,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1213,Z1213⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 24 0 (by decide))⟩,⟨⟨Z402,(R (zp true [7,21,59] [] 0 0 (by decide)) u86 86),Z402,Z402⟩,⟨Z1584,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1584,Z1584⟩,⟨Z2628,(zp false [5,9,33] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 48 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,19,59] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R (R Z2968 u26 26) u62 62),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1028,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3351,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1284 90),(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2457 u16 16),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 31 0 (by decide))⟩,⟨⟨Z477,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z477,Z477⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2674,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩,(zb 57 0 (by decide))⟩,⟨⟨Z773,(zp true [11,26,38] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z2020,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z2020,Z2020⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z156,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),Z156,Z156⟩,⟨Z1102,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1102,Z1102⟩,⟨bk107.2.1.2.1.2.2,(zp true [47,59,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u87 Z343 87),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1371,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1371,Z1371⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,5,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 35 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1781,(R (R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u96 96) u102 102),Z1781,Z1781⟩,⟨Z2787,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩,(zp true [7,11] [32] 0 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,35,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z2067,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),Z2067,Z2067⟩,⟨Z3061,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3061,Z3061⟩,(R (zp true [13,59] [32] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [14,62] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u87 Z979 87),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2176,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z2176,Z2176⟩,⟨(R u126 (R u94 Z3193 94) 126),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨Z185,(zp true [35,41] [32] 0 1 (by decide)),Z185,Z185⟩,⟨(R u87 Z1189 87),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,33] [40] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨Z390,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z390,Z390⟩,⟨(R Z1437 u26 26),(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 44 0 (by decide))⟩,⟨⟨Z613,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨Z1863,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1863,Z1863⟩,⟨(R u120 Z2882 120),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(zp true [7,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1006,(R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86) u93 93),Z1006,Z1006⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(zp false [17,30,53] [] 0 0 (by decide)),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [41,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 24 4 (by decide))⟩,⟨⟨Z406,(R (zp true [7,26,37] [] 0 0 (by decide)) u102 102),Z406,Z406⟩,⟨(R u87 Z1615 87),(zp true [19,35,47] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2651 u56 56),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 51 0 (by decide))⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u86 86) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1950,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1950,Z1950⟩,⟨(R u126 Z2973 126),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩,(zp true [11,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [26,38] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1040 u92 92),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z2241 107),(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3393,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z300,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z300,Z300⟩,⟨(R u90 Z1341 90),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2483,(zp false [23,30] [46] 0 1 (by decide)),Z2483,Z2483⟩,(zb 31 4 (by decide))⟩,⟨⟨Z489,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z489,Z489⟩,⟨Z1731,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1731,Z1731⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 57 5 (by decide))⟩,⟨⟨Z810,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z810,Z810⟩,⟨Z2046,(zp true [26,38,62] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96)⟩⟩,⟨⟨⟨Z161,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),Z161,Z161⟩,⟨Z1111,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,23] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 13 3 (by decide))⟩,⟨⟨Z354,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z354,Z354⟩,⟨Z1397,(zp true [14,38,59] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk113.1.1.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 37 4 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,41,47] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u96 96),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u120 Z2815 120),(zp false [5,30,33] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (zp true [7,21] [16] 1 0 (by decide)) u86 86)⟩,⟨⟨(R Z904 u26 26),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u120 Z2083 120),(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u102 102),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u64 Z3070 64),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z990,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z2202,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),Z2202,Z2202⟩,⟨(R (R u126 Z3205 126) u128 128),(zp false [17,20,23] [] 0 0 (by decide)),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z189,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z189,Z189⟩,⟨(R u87 Z1194 87),(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z394,(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),Z394,Z394⟩,⟨Z1492,(zp true [19,26,47] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z617 u92 92),(zp true [11,14,59] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1884,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z1884,Z1884⟩,⟨(R (R u120 Z2890 120) u128 128),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1015,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u86 86),Z1015,Z1015⟩,⟨bk107.1.2.2.2.2.2,(zp true [35,38,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3320,(zp false [20,23,30] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z255,(zp true [41,62] [32] 0 1 (by decide)),Z255,Z255⟩,⟨(R u120 (R u87 Z1237 87) 120),(zp true [14,26,38] [] 0 0 (by decide)),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 27 0 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,26,59] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R Z1621 u93 93) u96 96),(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u120 Z2659 120),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 53 0 (by decide))⟩,⟨⟨Z724,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z724,Z724⟩,⟨Z1964,(zp true [26,35,38] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩,(zp true [11,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1064 u23 23),(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨bk43.2.1.2.2.1.1,(zp true [38,41,47] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3412,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z309,(zp true [7,11,41] [] 0 0 (by decide)),Z309,Z309⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨bk49.1.1.1.1.2.2,(zp false [30,57] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 33 3 (by decide))⟩,⟨⟨(R u90 Z501 90),(zp true [7,35,41] [] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1749,(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u93 93) u96 96),Z1749,Z1749⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z2051,(zp true [26,47,59] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z165,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z165,Z165⟩,⟨(R u87 Z1177 87),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨Z365,(R (zp true [7,14,21] [] 0 0 (by decide)) u86 86),Z365,Z365⟩,⟨(R Z1410 u92 92),(zp true [14,41,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 38 3 (by decide))⟩,⟨⟨Z565,(zp true [7,47,62] [] 0 0 (by decide)),Z565,Z565⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2819 120),(zp false [5,51,57] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96)⟩,⟨⟨(R u90 Z923 90),(zp true [11,38,59] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2093,(R (zp true [28,38,62] [] 0 0 (by decide)) u93 93),Z2093,Z2093⟩,⟨(R Z3102 u92 92),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [14,47] [16] 1 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z958 u23 23),(zp true [11,47,59] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z175,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z175,Z175⟩,⟨(R u87 Z1182 87),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨(R Z379 u16 16),(zp true [7,14,38] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1421,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1421,Z1421⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 41 3 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1850,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),Z1850,Z1850⟩,⟨(R u120 Z2867 120),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(zp true [7,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [19,59] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z998,Z998⟩,⟨bk43.1.2.2.2.2.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z3260 u128 128),(zp false [17,23,30] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z194,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z194,Z194⟩,⟨(R u87 Z1199 87),(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z2328 109),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 23 0 (by decide))⟩,⟨⟨Z399,(R (zp true [7,21,38] [] 0 0 (by decide)) u86 86),Z399,Z399⟩,⟨Z1578,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1578,Z1578⟩,⟨bk113.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 47 4 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [11,19,35] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1889,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Z1889,Z1889⟩,⟨Z2942,(zp false [9,17,39] [] 0 0 (by decide)),Z2942,Z2942⟩,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1022,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1022,Z1022⟩,⟨bk107.1.2.2.1.2.2,(zp true [35,47,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3327,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z267,(zp true [47,62] [32] 0 0 (by decide)),Z267,Z267⟩,⟨(R Z1278 u26 26),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 28 1 (by decide))⟩,⟨⟨Z470,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),Z470,Z470⟩,⟨(R (R Z1646 u16 16) u30 30),(zp true [19,47,59] [] 0 0 (by decide)),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u120 Z2671 120),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 54 2 (by decide))⟩,⟨⟨Z750,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z750,Z750⟩,⟨Z2012,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z2012,Z2012⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z146,(R (R (zp true [28,31] [32] 0 1 (by decide)) u93 93) u96 96),Z146,Z146⟩,⟨Z1098,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1098,Z1098⟩,⟨bk43.2.1.1.2.2.2,(zp true [41,47,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨Z335,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z335,Z335⟩,⟨Z1362,(zp true [14,35,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u49 Z2505 49),(zp false [3,5,33] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 35 1 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,37,41] [] 0 0 (by decide)) u102 102),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1778 u102 102),(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u93 93),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(zb 63 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z2060,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),Z2060,Z2060⟩,⟨Z3052,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [14,59] [32] 0 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u87 Z967 87),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z181,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z181,Z181⟩,⟨(R u87 Z1186 87),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨bk45.1.2.1.2.1,(zp false [5,23] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z384,(zp true [7,14,62] [] 0 0 (by decide)),Z384,Z384⟩,⟨Z1432,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1432,Z1432⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 42 2 (by decide))⟩,⟨⟨(R Z591 u16 16),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1859,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1859,Z1859⟩,⟨(R u120 Z2876 120),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u120 Z2876 120),(R u120 Z2876 120)⟩,(zp true [7,59] [16] 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [21,31] [32] 0 0 (by decide)) u86 86) u96 96),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1002,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u64 Z3271 64),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [38,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1215,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1215,Z1215⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 24 1 (by decide))⟩,⟨⟨Z403,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),Z403,Z403⟩,⟨Z1585,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1585,Z1585⟩,⟨Z2644,(zp false [5,9,39] [] 0 0 (by decide)),Z2644,Z2644⟩,(zb 48 1 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(zp true [11,19,62] [] 0 0 (by decide)),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2970 u26 26),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1031,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3357,(zp false [23,30,33] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(zp true [7,11,19] [] 0 0 (by decide)),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨Z2476,(zp false [20,23] [46] 0 1 (by decide)),Z2476,Z2476⟩,(zb 31 1 (by decide))⟩,⟨⟨(R Z483 u26 26),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2678,(zp false [5,17,30] [] 0 0 (by decide)),Z2678,Z2678⟩,(zb 57 1 (by decide))⟩,⟨⟨Z775,(zp true [11,26,47] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z2021,(zp true [26,38,41] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z158,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z158,Z158⟩,⟨Z1105,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1105,Z1105⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,5] [40] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u87 Z346 87),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1383,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1383,Z1383⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 37 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,38,41] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1782 u102 102),(R (R (zp true [21,31,38] [] 0 0 (by decide)) u86 86) u96 96),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2801,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2801,Z2801⟩,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,35,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z2080,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),Z2080,Z2080⟩,⟨(R u64 Z3063 64),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u87 Z980 87),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2177,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),Z2177,Z2177⟩,⟨(R u126 (R u94 Z3202 94) 126),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨Z186,(zp true [35,47] [32] 0 1 (by decide)),Z186,Z186⟩,⟨(R u87 Z1190 87),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨bk109.1.2.2.2.1,(zp false [5,53] [40] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨Z391,(zp true [7,19,41] [] 0 0 (by decide)),Z391,Z391⟩,⟨Z1477,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1477,Z1477⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 44 1 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1875,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1875,Z1875⟩,⟨(R u120 Z2885 120),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [21,38] [16] 1 0 (by decide)) u86 86),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1007,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u86 86) u96 96),Z1007,Z1007⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3317,(zp false [17,51,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [41,59] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1227 u56 56),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 24 5 (by decide))⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [7,26,38] [] 0 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R u87 Z1616 87),(zp true [19,35,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2652,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩,(zb 51 1 (by decide))⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1955,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1955,Z1955⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩,(zp true [11,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [26,41] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1041 u92 92),(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93) u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2242,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Z2242,Z2242⟩,⟨Z3394,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z3394,Z3394⟩⟩,⟨⟨Z304,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z304,Z304⟩,⟨(R u90 Z1342 90),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2484 u128 128),(zp false [23,51] [46] 0 1 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u90 Z495 90),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1742,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z1742,Z1742⟩,⟨bk49.2.2.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z812,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z812,Z812⟩,⟨Z2047,(zp true [26,41,47] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z162,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z162,Z162⟩,⟨Z1114,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 13 4 (by decide))⟩,⟨⟨Z356,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z356,Z356⟩,⟨(R Z1407 u92 92),(zp true [14,38,62] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2521 113),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 38 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,41,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u96 96),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u120 Z2816 120),(zp false [5,30,53] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(R (zp true [7,21] [32] 0 1 (by decide)) u86 86)⟩,⟨⟨(R Z905 u26 26),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2084,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u93 93) u102 102),Z2084,Z2084⟩,⟨(R Z3099 u128 128),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z991,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z2203,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102),Z2203,Z2203⟩,⟨Z3211,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z190,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z190,Z190⟩,⟨(R u87 Z1195 87),(zp true [14,19,47] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z395,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z395,Z395⟩,⟨Z1572,(zp true [19,26,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 47 0 (by decide))⟩,⟨⟨Z618,(zp true [11,14,62] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1885,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z1885,Z1885⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1016,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),Z1016,Z1016⟩,⟨bk107.1.2.2.2.1.2,(zp true [35,41,47] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3322,(zp false [20,23,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z256,(zp true [47,59] [16] 1 0 (by decide)),Z256,Z256⟩,⟨(R u120 Z1246 120),(zp true [14,26,41] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,18] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 27 1 (by decide))⟩,⟨⟨Z459,(zp true [7,26,62] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1630,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1630,Z1630⟩,⟨(R u120 Z2660 120),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 53 3 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1965,(zp true [26,35,41] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u90 Z2987 90),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩,(zp true [11,59] [32] 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1065 u23 23),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨bk43.2.1.2.1.1,(zp true [38,41,59] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z318,(zp true [7,11,59] [] 0 0 (by decide)),Z318,Z318⟩,⟨(R u90 Z1353 90),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk49.1.1.1.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨(R u90 Z505 90),(zp true [7,35,47] [] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1754,(R (R (zp true [21,28,35] [] 0 0 (by decide)) u86 86) u93 93),Z1754,Z1754⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(m.conC 7 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z2053,(zp true [26,47,62] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z166,(R (R (zp true [31,37] [16] 1 0 (by decide)) u96 96) u102 102),Z166,Z166⟩,⟨(R u87 Z1178 87),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨bk107.2.2.1.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z374 u16 16),(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1411 u92 92),(zp true [14,47,59] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 38 5 (by decide))⟩,⟨⟨Z567,(zp true [7,59,62] [] 0 0 (by decide)),Z567,Z567⟩,⟨Z1837,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1837,Z1837⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96)⟩,⟨⟨(R u90 Z924 90),(zp true [11,38,62] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u120 Z2094 120),(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩,(zp true [14,35] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
