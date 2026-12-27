import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s38623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7315497005) (lf 7822347340931912024140) (lf 57349)) (node (lf 1946378259) (lf 3440973) (lf 7010501419716539875348) (lf 1946378259)) (node (lf 63225878470707) (lf 954842291477118992) (lf 63225878470707) (lf 63225878470707)) (node (lf 130305886822541) (lf 6715398556030482104350) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 40134926082057) (lf 2007269) (lf 130856044986478) (lf 40134926082057)) (node (lf 88255274378863047984037892) (lf 3342721) (lf 936845490254381104) (lf 88255274378863047984037892)) (node (lf 12282306713) (lf 7600977371862391160848) (lf 12282306713) (lf 12282306713)) (node (lf 1008921229187940496) (lf 8264925063722461151272) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 43432789811215) (lf 211114689036352) (lf 738678308946083848) (lf 43432789811215)) (node (lf 90067113590792198824411146) (lf 123156241842204) (lf 7010555472807673069606) (lf 90067113590792198824411146)) (node (lf 140200686117039) (lf 7084369463003828371480) (lf 140200686117039) (lf 140200686117039)) (node (lf 1007643) (lf 7527172396562072010796) (lf 1007643) (lf 1007643))) (node (node (lf 7674638256168252833928) (lf 3375401) (lf 7674584201973245181964) (lf 7674638256168252833928)) (node (lf 97318524510375) (lf 1008906383028650038) (lf 9003074071839315427408) (lf 97318524510375)) (node (lf 1646665) (lf 1144009971319816220) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 9371873829932193398836) (lf 1925283) (lf 1925283)))) (node (node (node (lf 1204359) (lf 140203773485231) (lf 1098994316682887176) (lf 1204359)) (node (lf 10551960965571011592206) (lf 3359063) (lf 8781442893991406600212) (lf 10551960965571011592206)) (node (lf 1482805) (lf 6641584550441164013584) (lf 1482805) (lf 1482805)) (node (lf 114912858300559) (lf 9371756724247253647390) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 6198790635083801870468) (lf 16577880247) (lf 950357389318963242) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 1144003925214478352) (lf 936856485370658884) (lf 88859811084653856798556166)) (node (lf 11585104751532957909018) (lf 927825091356753944) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8117540287063797563540) (lf 9371783751342576058408) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 113811198713999) (lf 3326217) (lf 7674593206973476683784) (lf 113811198713999)) (node (lf 59926672416811) (lf 954870333990141982) (lf 8707800042780114944038) (lf 59926672416811)) (node (lf 9371810785588483047582) (lf 8265006119719660945432) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810525) (lf 6863008546213539004462) (lf 1810525) (lf 1810525))) (node (node (lf 83418980840614172431630340) (lf 3440943) (lf 7674638245168773726220) (lf 83418980840614172431630340)) (node (lf 105015105872015) (lf 918839888039215168) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455598217) (lf 1008906378532012060) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 9371846809433940754486) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 2483200005) (lf 909417) (lf 950352989393338382) (lf 2483200005)) (node (lf 8191210140627843072142) (lf 3309923) (lf 747687708834709540) (lf 8191210140627843072142)) (node (lf 134702322573461) (lf 7084333429808762830864) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465229) (lf 7379562407478526738462) (lf 5436465229) (lf 5436465229))) (node (node (lf 13624270987) (lf 8255266875) (lf 1062965522348212272) (lf 13624270987)) (node (lf 57727112241161) (lf 927848735823216664) (lf 8707610890496253411364) (lf 57727112241161)) (node (lf 1532085) (lf 6346436649659320827928) (lf 1532085) (lf 1532085)) (node (lf 1777815) (lf 6641611587432091074604) (lf 1777815) (lf 1777815))) (node (node (lf 44533509398543) (lf 3178773) (lf 8560226073697495678984) (lf 44533509398543)) (node (lf 15906218155) (lf 837764099630121004) (lf 8707908131370195288106) (lf 15906218155)) (node (lf 614467) (lf 783713199668314140) (lf 614467) (lf 614467)) (node (lf 778271) (lf 7822338317239982850094) (lf 778271) (lf 778271))) (node (node (lf 3691192343) (lf 3408183) (lf 738678309348737038) (lf 3691192343)) (node (lf 3288719401) (lf 1144024269602144328) (lf 3288719401) (lf 3288719401)) (node (lf 13893214411) (lf 927851479636181020) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 8265042167208377647162) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 2617368583) (lf 13577299093589848621104) (lf 116009618112550) (lf 2617368583)) (node (lf 303139) (lf 3277173) (lf 936839992696242214) (lf 303139)) (node (lf 11437512784544503578646) (lf 9371765723749927010320) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223377) (lf 9371900839435329765406) (lf 6510223377) (lf 6510223377))) (node (node (lf 81000834017453136196747268) (lf 2089087) (lf 5239505895649074839560) (lf 81000834017453136196747268)) (node (lf 97318121808009) (lf 95668450738204) (lf 7674647265562168016932) (lf 97318121808009)) (node (lf 69823350956063) (lf 7084333434206809341976) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 9371756731943835041836) (lf 14564368585) (lf 14564368585))) (node (node (lf 114909770817679) (lf 3408159) (lf 738678309214519308) (lf 114909770817679)) (node (lf 26941189349391) (lf 1008913530592428078) (lf 8560226095687728234544) (lf 26941189349391)) (node (lf 8412670172896167502018) (lf 1144006672784883740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827459) (lf 9371783757939645825076) (lf 827459) (lf 827459))) (node (node (lf 1261056275853262868) (lf 3547567) (lf 8781505941087655018510) (lf 1261056275853262868)) (node (lf 97318524493969) (lf 6715299469142098378768) (lf 97318524493969) (lf 97318524493969)) (node (lf 100344827885064449117683724) (lf 6641584558137745408030) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 7822338327135587500096) (lf 7449976939) (lf 7449976939))))) (node (node (node (node (lf 90119) (lf 130307900154029) (lf 9371954907919625748556) (lf 90119)) (node (lf 10671579275) (lf 3359055) (lf 6567788569145960087572) (lf 10671579275)) (node (lf 92487031319405306755432466) (lf 6346391609265000529936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8707800064226900869260) (lf 7527055295275178770462) (lf 8707800064226900869260) (lf 8707800064226900869260))) (node (node (lf 84122371432583) (lf 16443416757) (lf 1004396186398179364) (lf 84122371432583)) (node (lf 125906229436549) (lf 734173610343907344) (lf 1098975076840013872) (lf 125906229436549)) (node (lf 1482921) (lf 9371873810140984098832) (lf 1482921) (lf 1482921)) (node (lf 1728707) (lf 7084360464600666636328) (lf 1728707) (lf 1728707))) (node (node (lf 43433863667727) (lf 3219847) (lf 801728703729385480) (lf 43433863667727)) (node (lf 90068884532267569981440010) (lf 774708756708950046) (lf 8707655927592038826022) (lf 90068884532267569981440010)) (node (lf 140200551866551) (lf 8264961083723387158552) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 8265060173910305767468) (lf 1810635) (lf 1810635))) (node (node (lf 10403094675) (lf 3162411) (lf 6494001588452941152268) (lf 10403094675)) (node (lf 105015240155303) (lf 864793393975787578) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259970569) (lf 900818886352863260) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 7084387493895012302902) (lf 1876069) (lf 1876069)))) (node (node (node (lf 1597579) (lf 131407143362735) (lf 1004392886252634124) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 3391835) (lf 8707664924895688933396) (lf 86441664369572064459407374)) (node (lf 64324987297813) (lf 7822176171160722800656) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532717255) (lf 7527091324072197799966) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 7379454317793767399556) (lf 16577896681) (lf 1044951123436044330) (lf 7379454317793767399556)) (node (lf 127005875364007) (lf 774708756306296856) (lf 1071971071261786192) (lf 127005875364007)) (node (lf 12819325083) (lf 6346391613663047041048) (lf 12819325083) (lf 12819325083)) (node (lf 778329) (lf 7822284270745919422504) (lf 778329) (lf 778329))) (node (node (lf 6420178585566483398790) (lf 3293453) (lf 7010555456314998652936) (lf 6420178585566483398790)) (node (lf 26941055082509) (lf 774711505823563816) (lf 7010555475006696325162) (lf 26941055082509)) (node (lf 175926223028272) (lf 9371846792941266337816) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 9371765740242601426990) (lf 6241820749) (lf 6241820749))) (node (node (lf 117108257235077) (lf 3162419) (lf 7674647252368028483596) (lf 117108257235077)) (node (lf 7010555477762724118670) (lf 954868685058244672) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035209) (lf 918836583665713180) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 8265069186607118663734) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 10000343173) (lf 909361) (lf 122606285127700) (lf 10000343173)) (node (lf 106113677910161) (lf 3244397) (lf 855774099891798052) (lf 106113677910161)) (node (lf 12148056213) (lf 6715425569931664982032) (lf 12148056213) (lf 12148056213)) (node (lf 44535523123217) (lf 8265006123018195828766) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 1155085) (lf 2056379) (lf 1062965522482430002) (lf 1155085)) (node (lf 57727649128457) (lf 954870333587488792) (lf 8560054952304818077732) (lf 57727649128457)) (node (lf 1482925) (lf 8264898033328603856920) (lf 1482925) (lf 1482925)) (node (lf 2023623) (lf 7379481350381815316524) (lf 2023623) (lf 2023623))) (node (node (lf 44533509398537) (lf 3408153) (lf 8707908112678497615880) (lf 44533509398537)) (node (lf 130304007577765) (lf 927848737165393964) (lf 7674647272159237783600) (lf 130304007577765)) (node (lf 1613893) (lf 900806791724777500) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 9371900848231422787630) (lf 1826975) (lf 1826975))) (node (node (lf 10671562903) (lf 3359035) (lf 801728704132038670) (lf 10671562903)) (node (lf 26941055115281) (lf 1008918479804039244) (lf 26941055115281) (lf 26941055115281)) (node (lf 13893197963) (lf 927853678659469340) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 9371864826031473524794) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 13355786375) (lf 16577880243) (lf 116010289201200) (lf 13355786375)) (node (lf 1351843) (lf 3449251) (lf 792727003643379754) (lf 1351843)) (node (lf 12282388631) (lf 9371783738148436525072) (lf 12282388631) (lf 12282388631)) (node (lf 123709085573321) (lf 6715389554328785485864) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 95117487743109) (lf 140204578889919) (lf 6493884492663606050824) (lf 95117487743109)) (node (lf 128104447385737) (lf 102265520603164) (lf 8707718976887310499876) (lf 128104447385737)) (node (lf 34638576082975) (lf 8264925054926368129048) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843417) (lf 9371765739143089799212) (lf 1843417) (lf 1843417))) (node (node (lf 114908697043081) (lf 3522847) (lf 801728703997820940) (lf 114908697043081)) (node (lf 61026184060967) (lf 878307492533633076) (lf 9003056039848619868208) (lf 61026184060967)) (node (lf 8412670172895966150788) (lf 954857684640038940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 7822284277342989189172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268893333) (lf 3260741) (lf 792721505279934484) (lf 10268893333)) (node (lf 106114751733905) (lf 8264825971336519286800) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912724082885) (lf 9371702681051725103134) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 8265069192104676802624) (lf 16040960235) (lf 16040960235))))) (node (node (node (node (lf 548883) (lf 15906480301) (lf 950340894362599432) (lf 548883)) (node (lf 837756402512576650) (lf 3490127) (lf 7674611227969055965204) (lf 837756402512576650)) (node (lf 102816619585683) (lf 6862900443329807499280) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523139655) (lf 9371729702649489375262) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 110512261111943) (lf 2023543) (lf 1004417077119418404) (lf 110512261111943)) (node (lf 8412526037914533249156) (lf 810737552788455440) (lf 1062947379332612146) (lf 8412526037914533249156)) (node (lf 1384601) (lf 711652306021744664) (lf 1384601) (lf 1384601)) (node (lf 64327135043605) (lf 9371756729744811786280) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 87420906365067) (lf 3318163) (lf 6125057697579801018376) (lf 87420906365067)) (node (lf 6862972516324592599178) (lf 837759151492251678) (lf 7674647266661679644710) (lf 6862972516324592599178)) (node (lf 105015642808479) (lf 7527109335172172431384) (lf 105015642808479) (lf 105015642808479)) (node (lf 2056415) (lf 9371900847131911159852) (lf 2056415) (lf 2056415))) (node (node (lf 7748434236364146507923) (lf 3309867) (lf 6567806579146423091212) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 927848738104918074) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135754527523827993837576) (lf 1008905279020367900) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047258149) (lf 9371783759039157452854) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 1089541) (lf 1076488969238724782) (lf 950357387305697292) (lf 1089541)) (node (lf 105014166282383) (lf 3375457) (lf 9002866873271107174420) (lf 105014166282383)) (node (lf 1482931) (lf 6641602564839673528336) (lf 1482931) (lf 1482931)) (node (lf 8781650092566125297862) (lf 9371765731446508404766) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 2885804043) (lf 2007273) (lf 1098994318964588586) (lf 2885804043)) (node (lf 8486322021408760414342) (lf 878301993096364056) (lf 1071986464424575084) (lf 8486322021408760414342)) (node (lf 16845856947) (lf 6862900447727854010392) (lf 16845856947) (lf 16845856947)) (node (lf 680007) (lf 7822320299542938452008) (lf 680007) (lf 680007))) (node (node (lf 7600842271574581174406) (lf 3293455) (lf 8781442887394336833544) (lf 7600842271574581174406)) (node (lf 11068532859376786292772) (lf 864783498371137576) (lf 8707655929791062081578) (lf 11068532859376786292772)) (node (lf 12953575601) (lf 9371864807339775852568) (lf 12953575601) (lf 12953575601)) (node (lf 15101305037) (lf 8264979110216524578862) (lf 15101305037) (lf 15101305037))) (node (node (lf 954862087250813074) (lf 3309875) (lf 8707718963693170966540) (lf 954862087250813074)) (node (lf 8781505959783715618958) (lf 1008911876090257472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262138234951729288) (lf 1144016568389681180) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 9371954895824997842998) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 11074117765) (lf 7315726385) (lf 950356288330924052) (lf 11074117765)) (node (lf 123708011454617) (lf 3375473) (lf 1062939682751217700) (lf 123708011454617)) (node (lf 16443154581) (lf 7527082309176361648144) (lf 16443154581) (lf 16443154581)) (node (lf 5436448841) (lf 9371846796239801221150) (lf 5436448841) (lf 5436448841))) (node (node (lf 15944059559941) (lf 16846315707) (lf 1071979319612260414) (lf 15944059559941)) (node (lf 11342766245) (lf 1008913529116033048) (lf 7010555471708161441828) (lf 11342766245)) (node (lf 35738356244527) (lf 6715389545532692463640) (lf 35738356244527) (lf 35738356244527)) (node (lf 1777753) (lf 8264925065921484406828) (lf 1777753) (lf 1777753))) (node (node (lf 79724190736521) (lf 3522841) (lf 720657313635139596) (lf 79724190736521)) (node (lf 11611185293) (lf 878300895061114926) (lf 9002812845468741419056) (lf 11611185293)) (node (lf 97926681115941660810297348) (lf 1008893184392282140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 7822239241346715402292) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 12282159251) (lf 3506491) (lf 6494001589552452780046) (lf 12282159251)) (node (lf 3288702993) (lf 1144027568137027662) (lf 3288702993) (lf 3288702993)) (node (lf 42336231399437) (lf 954876376337989660) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 9371900854828492554298) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 13356032135) (lf 64329148440629) (lf 116011228725310) (lf 13356032135)) (node (lf 1351717) (lf 3359103) (lf 936842191719497770) (lf 1351717)) (node (lf 12282290327) (lf 7822284257551779889168) (lf 12282290327) (lf 12282290327)) (node (lf 114912724066449) (lf 7527046293573482151976) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 918813498284261508) (lf 1148555360443547838) (lf 6493893499862860808200) (lf 918813498284261508)) (node (lf 15637749897) (lf 109962102112284) (lf 8781587017975575740452) (lf 15637749897)) (node (lf 69823216672815) (lf 7084360455804573614104) (lf 69823216672815) (lf 69823216672815)) (node (lf 1777817) (lf 8264979109117012951084) (lf 1777817) (lf 1777817))) (node (node (lf 97317584773257) (lf 3309861) (lf 1044923083876270092) (lf 97317584773257)) (node (lf 34637770743823) (lf 1008913530995081268) (lf 7674728338052042227762) (lf 34637770743823)) (node (lf 4899528711) (lf 819750793317302300) (lf 4899528711) (lf 4899528711)) (node (lf 1876163) (lf 7822320306140008218676) (lf 1876163) (lf 1876163))) (node (node (lf 10805780629) (lf 3408201) (lf 936836693356052500) (lf 10805780629)) (node (lf 864788446912512144) (lf 783705503086903312) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 112713566560397) (lf 7084324430306089467934) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 9371954901322555981888) (lf 16846282987) (lf 16846282987))))) (node (node (node (node (lf 1204357) (lf 8523735087) (lf 950373879711924232) (lf 1204357)) (node (lf 1279072873654468620) (lf 3424597) (lf 7231916391796985692180) (lf 1279072873654468620)) (node (lf 8929061901273753084066) (lf 7822131135164449013776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929465358) (lf 7379508364282998194206) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 92919001391241) (lf 2089207) (lf 950352991003951142) (lf 92919001391241)) (node (lf 30239724199943) (lf 864780748316999696) (lf 1044939577892864062) (lf 30239724199943)) (node (lf 67624193450035) (lf 837753097467166744) (lf 67624193450035) (lf 67624193450035)) (node (lf 102762974726246480931749908) (lf 9371765736944066543656) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 96216999387271) (lf 3547567) (lf 8560027915313891016712) (lf 96216999387271)) (node (lf 8633913991695749628042) (lf 900827138461597726) (lf 8560145025396877279270) (lf 8633913991695749628042)) (node (lf 7084410014100092207262) (lf 7379562404179991855128) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2056395) (lf 7084360467899201519662) (lf 2056395) (lf 2056395))) (node (node (lf 46731190542357) (lf 3457325) (lf 8707628891700623392780) (lf 46731190542357)) (node (lf 131403384971431) (lf 1144016568389681187) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147973) (lf 900819985864507420) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 7822284278442500816950) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 4630585349) (lf 7449976937) (lf 1062972117002059788) (lf 4630585349)) (node (lf 105014031999119) (lf 3514795) (lf 9002947938064399990804) (lf 105014031999119)) (node (lf 12148170917) (lf 9371720687753653223440) (lf 12148170917) (lf 12148170917)) (node (lf 8781650092016033906830) (lf 7600896314765679738910) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 11476770955) (lf 2056315) (lf 950373882396278832) (lf 11476770955)) (node (lf 22542605918217) (lf 864774695835664408) (lf 6494001601647080685604) (lf 22542605918217)) (node (lf 105015911211163) (lf 7600770210677578252312) (lf 105015911211163) (lf 105015911211163)) (node (lf 974871) (lf 8265069178910537269288) (lf 974871) (lf 974871))) (node (node (lf 26939175854093) (lf 3457297) (lf 8560145008904202862600) (lf 26939175854093)) (node (lf 130304007577771) (lf 1144006675268616232) (lf 8707664936990316838954) (lf 130304007577771)) (node (lf 1581217) (lf 8265096191712208519192) (lf 1581217) (lf 1581217)) (node (lf 1810637) (lf 7600923345159537033262) (lf 1810637) (lf 1810637))) (node (node (lf 1237015) (lf 3424565) (lf 720657313769357326) (lf 1237015)) (node (lf 26941189365777) (lf 1144019866924638272) (lf 26941189365777) (lf 26941189365777)) (node (lf 5302231115) (lf 954868679756480540) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 7822284280641524072506) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 13221798021) (lf 860241) (lf 950367283447365652) (lf 13221798021)) (node (lf 1008911880453079192) (lf 3482023) (lf 792724804620124198) (lf 1008911880453079192)) (node (lf 65425170161715) (lf 9371756716550672252944) (lf 65425170161715) (lf 65425170161715)) (node (lf 5436448785) (lf 7822347315643144585246) (lf 5436448785) (lf 5436448785))) (node (node (lf 24740957888517) (lf 2007277) (lf 1098994321514725456) (lf 24740957888517)) (node (lf 11342766217) (lf 107212987154460) (lf 8707655926492527198244) (lf 11342766217)) (node (lf 35738356211743) (lf 8264916047727113371672) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288969) (lf 7379508371979579588652) (lf 6510288969) (lf 6510288969))) (node (node (lf 88520417992841) (lf 3473693) (lf 7010429357724455305228) (lf 88520417992841)) (node (lf 8707655931444491223180) (lf 900827139535339566) (lf 8781505959779352690736) (lf 8707655931444491223180)) (node (lf 112713432342661) (lf 837761893560287260) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714698912) (lf 7379535397975390371892) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 6715326495144419672198) (lf 3440961) (lf 7010555459613533536270) (lf 6715326495144419672198)) (node (lf 4362477585) (lf 1144037463741677664) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162573) (lf 1144030862041055260) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 7822320312737077985344) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 13745036271621) (lf 13724904574675183108148) (lf 122609506451536) (lf 13745036271621)) (node (lf 29140078338053) (lf 3473791) (lf 1098971778305130538) (lf 29140078338053)) (node (lf 9076653868811560468630) (lf 7600959357463881646096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8265082710607389065360) (lf 6641611585233067819048) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 1171471) (lf 1040481) (lf 7231790284410349322248) (lf 1171471)) (node (lf 58827026571307) (lf 113260637044764) (lf 6494019617145101828134) (lf 58827026571307)) (node (lf 106115691372719) (lf 7822230218754297856024) (lf 106115691372719) (lf 106115691372719)) (node (lf 761883) (lf 7600923344060025405484) (lf 761883) (lf 761883))) (node (node (lf 6493974569610265067656) (lf 3227943) (lf 6272631652368769122316) (lf 6493974569610265067656)) (node (lf 61026049777679) (lf 864791194952532022) (lf 9003074055346641010738) (lf 61026049777679)) (node (lf 15503843527) (lf 918829986595848220) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 8265060178308352278580) (lf 1892547) (lf 1892547))) (node (node (lf 14563942553) (lf 3539273) (lf 1098966279941685268) (lf 14563942553)) (node (lf 30240126951443) (lf 864770297587531792) (lf 30240126951443) (lf 30240126951443)) (node (lf 130306960662733) (lf 7822194193255813709854) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 8265069196502723313736) (lf 15772246187) (lf 15772246187)))))) (node (node (node (node (node (lf 90117) (lf 13429720636300764741676) (lf 8265069198701746569292) (lf 90117)) (node (lf 3959660571) (lf 3457357) (lf 7674584206371291693076) (lf 3959660571)) (node (lf 92484965266054652776169490) (lf 1008885487810871312) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306960629901) (lf 6862972508620426952734) (lf 130306960629901) (lf 130306960629901))) (node (node (lf 79790579942186610048679940) (lf 2007253) (lf 134154579869812) (lf 79790579942186610048679940)) (node (lf 88255274414891845003001860) (lf 878285499884830736) (lf 1044931881311469616) (lf 88255274414891845003001860)) (node (lf 1499305) (lf 8265060158517142978576) (lf 1499305) (lf 1499305)) (node (lf 696403) (lf 9371729708147047514152) (lf 696403) (lf 696403))) (node (node (lf 43433863553039) (lf 3162371) (lf 747685508200841224) (lf 43433863553039)) (node (lf 90068884532267570048622626) (lf 123158389325852) (lf 7231916401692590342182) (lf 90068884532267570048622626)) (node (lf 140200686117023) (lf 7379517368183718068248) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 7822320301741961707564) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 3422724115) (lf 3424553) (lf 8560027917512914272268) (lf 3422724115)) (node (lf 105015240155307) (lf 1008913531129298998) (lf 105015240155307) (lf 105015240155307)) (node (lf 40136939708425) (lf 819754091852234780) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 8265096207105371308084) (lf 1990851) (lf 1990851)))) (node (node (node (lf 1597575) (lf 131407411798191) (lf 950340894631034892) (lf 1597575)) (node (lf 10551960982613777399830) (lf 3424599) (lf 9002803822876323872788) (lf 10551960982613777399830)) (node (lf 29140480991253) (lf 6862945479326081286160) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967751) (lf 6863008537417445982238) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 7379382255801213173892) (lf 17114783975) (lf 950363986388828202) (lf 7379382255801213173892)) (node (lf 88859811120682653817520134) (lf 1144021517400522768) (lf 1062957274937262148) (lf 88859811120682653817520134)) (node (lf 11585104751532957843482) (lf 954846689523630104) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9003002018649834406036) (lf 7379562412976084877352) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 96217938911371) (lf 3178765) (lf 8560036922513145774088) (lf 96217938911371)) (node (lf 24741897609229) (lf 1008895937332641822) (lf 8781587019075087368230) (lf 24741897609229)) (node (lf 9371806279240076607646) (lf 9371810764144247308312) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510321749) (lf 7084369475098456277038) (lf 6510321749) (lf 6510321749))) (node (node (lf 83418980840616371454885892) (lf 3457327) (lf 8560081960708442816524) (lf 83418980840616371454885892)) (node (lf 131404458746023) (lf 918841539252813888) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 1144014369366392860) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 7822338321638029361206) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 4630683653) (lf 7449944145) (lf 950356287928270862) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 3342691) (lf 765702107344224292) (lf 8191210140077751713934)) (node (lf 1482917) (lf 7822203192758487072784) (lf 1482917) (lf 1482917)) (node (lf 44535523155985) (lf 7527136360068471586846) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 11476885643) (lf 2089211) (lf 1071972721602969648) (lf 11476885643)) (node (lf 26940786647049) (lf 954846689523687448) (lf 6494019616045590200356) (lf 26940786647049)) (node (lf 1532077) (lf 6715371531134182948888) (lf 1532077) (lf 1532077)) (node (lf 1728711) (lf 6715398563727063498796) (lf 1728711) (lf 1728711))) (node (node (lf 26939175837705) (lf 3277077) (lf 8707800026287440527368) (lf 26939175837705)) (node (lf 130303739125901) (lf 878304193461829676) (lf 9003056036550084984874) (lf 130303739125901)) (node (lf 1614019) (lf 810734797835190300) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 8265060175009817395246) (lf 1843423) (lf 1843423))) (node (node (lf 3691241495) (lf 3424567) (lf 747685508603494414) (lf 3691241495)) (node (lf 35737416622097) (lf 927853686511222860) (lf 35737416622097) (lf 35737416622097)) (node (lf 15772262603) (lf 954873077803057180) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 9371846811632964010042) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 9597689991) (lf 1990771) (lf 122606687879206) (lf 9597689991)) (node (lf 319523) (lf 3309941) (lf 1062940782262845478) (lf 319523)) (node (lf 11437512784544503480342) (lf 7084387473004291375120) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 114912858317001) (lf 9371954882630858309662) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 95117487743115) (lf 8523800639) (lf 720652915320127496) (lf 95117487743115)) (node (lf 128104984289445) (lf 107214061027356) (lf 8560090981101837107236) (lf 128104984289445)) (node (lf 34638576148527) (lf 7379481339386699038744) (lf 34638576148527) (lf 34638576148527)) (node (lf 1777877) (lf 7084369473998944649260) (lf 1777877) (lf 1777877))) (node (node (lf 114910844559503) (lf 3440927) (lf 747685508469276684) (lf 114910844559503)) (node (lf 61026184060971) (lf 1144009973803499566) (lf 9002947953457562779696) (lf 61026184060971)) (node (lf 7822338331541218279556) (lf 783720896249823260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 7379562419573154644020) (lf 876647) (lf 876647))) (node (node (lf 10330573011789929414664) (lf 3178821) (lf 738678309751390228) (lf 10330573011789929414664)) (node (lf 106114751783057) (lf 6862873421732043227152) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114947084) (lf 6715371534432717832222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 8265060184905422045248) (lf 7315742763) (lf 7315742763))))) (node (node (node (node (lf 155655) (lf 15906676941) (lf 9371900865823608832078) (lf 155655)) (node (lf 12550660251) (lf 3408207) (lf 8560036929110215540756) (lf 12550660251)) (node (lf 102816619602099) (lf 6420178585559972954128) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898132620) (lf 7600842271570151194654) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 92918464454791) (lf 16443547861) (lf 950356289404665892) (lf 92918464454791)) (node (lf 6641602578041397330052) (lf 878288798419763216) (lf 855781796473192498) (lf 6641602578041397330052)) (node (lf 1482905) (lf 8265096187314162008080) (lf 1482905) (lf 1482905)) (node (lf 1990867) (lf 7527082322370501181480) (lf 1990867) (lf 1990867))) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 936836692550746120) (lf 81604190059559036492267526)) (node (lf 102816082665643) (lf 878296495940796446) (lf 8781442903887011250214) (lf 102816082665643)) (node (lf 105015911243935) (lf 9371765728147973521432) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056413) (lf 9371864818334892130348) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 3195179) (lf 7010510422517748121612) (lf 12013707411)) (node (lf 97318524477583) (lf 878307492936286266) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874249) (lf 918833285130780700) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 7527109351664846848054) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 1335443) (lf 140203773255855) (lf 950352989259120652) (lf 1335443)) (node (lf 88521357615247) (lf 3440987) (lf 7674701299961603538964) (lf 88521357615247)) (node (lf 1387137825643986964) (lf 8264898028930557345808) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 113813078204559) (lf 7600878300367170224158) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 1138699) (lf 2023669) (lf 1062965521945559082) (lf 1138699)) (node (lf 6715398561535624495238) (lf 878296495538143256) (lf 1098992669026058320) (lf 6715398561535624495238)) (node (lf 16845889723) (lf 6420178589958019465240) (lf 16845889723) (lf 16845889723)) (node (lf 729159) (lf 8265006128515753967656) (lf 729159) (lf 729159))) (node (node (lf 7600770206283894702214) (lf 3326221) (lf 7674638242969750470664) (lf 7600770206283894702214)) (node (lf 59926672416805) (lf 878296496611885096) (lf 7231916403891613597738) (lf 59926672416805)) (node (lf 1581247) (lf 7600977376260437671960) (lf 1581247) (lf 1581247)) (node (lf 6241820701) (lf 7084387489496965791790) (lf 6241820701) (lf 6241820701))) (node (node (lf 117110136316053) (lf 3195187) (lf 8707664920497642422284) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 954870336271843392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769540) (lf 927843783054671900) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 9371873831031705026614) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 11074084997) (lf 7449747505) (lf 950349691261059092) (lf 11074084997)) (node (lf 123705863954577) (lf 3309933) (lf 882795697656070180) (lf 123705863954577)) (node (lf 16443154597) (lf 6862999522521609830416) (lf 16443154597) (lf 16443154597)) (node (lf 6510223439) (lf 9371810767442782191646) (lf 6510223439) (lf 6510223439))) (node (node (lf 15944059559947) (lf 17114816755) (lf 1062965523287736382) (lf 15944059559947)) (node (lf 10920940892388331929636) (lf 1008889885857439768) (lf 8707628904894762926116) (lf 10920940892388331929636)) (node (lf 105565599989932) (lf 9371702677753190219800) (lf 105565599989932) (lf 105565599989932)) (node (lf 1630359) (lf 7527055302971760164908) (lf 1630359) (lf 1630359))) (node (node (lf 10035389090457605750796) (lf 3424537) (lf 720654015100207116) (lf 10035389090457605750796)) (node (lf 11879686285) (lf 1008913530458210348) (lf 8560090987698906873904) (lf 11879686285)) (node (lf 46734412161093) (lf 918821190502694940) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 9371954891426951331886) (lf 1843297) (lf 1843297))) (node (node (lf 10268893319) (lf 3391803) (lf 855771899660582926) (lf 10268893319)) (node (lf 3288703017) (lf 1144026468625399884) (lf 3288703017) (lf 3288703017)) (node (lf 8634004080183119200394) (lf 954875276826345500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 8265069188806141919290) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 11208351879) (lf 16846315699) (lf 122607358967856) (lf 11208351879)) (node (lf 1368227) (lf 3187075) (lf 801734202898137130) (lf 1368227)) (node (lf 16577388723) (lf 7379562399781945344016) (lf 16577388723) (lf 16577388723)) (node (lf 114912858284177) (lf 6862963506918730334248) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 112709673787525) (lf 140204578824383) (lf 7674476113383164837896) (lf 112709673787525)) (node (lf 11879653513) (lf 107214866432028) (lf 9002866882067200196644) (lf 11879653513)) (node (lf 69823216705583) (lf 9371729699350954491928) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272217) (lf 7084387488397454164012) (lf 15101272217) (lf 15101272217))) (node (node (lf 97317584773261) (lf 3178789) (lf 855771899526365196) (lf 97317584773261)) (node (lf 34637770743847) (lf 927840490224205876) (lf 8781713125362212110384) (lf 34637770743847)) (node (lf 1630279) (lf 1008900880973791260) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 8265006135112823734324) (lf 1892581) (lf 1892581))) (node (node (lf 10805780631) (lf 3293509) (lf 801728704534691860) (lf 10805780631)) (node (lf 7084346957107568115856) (lf 9371630615761105649680) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306155323595) (lf 6420241643651337650206) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 9371873836529263165504) (lf 16846266603) (lf 16846266603))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1067481769849749676) (lf 116009215262728) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 3539279) (lf 8707628896098669903892) (lf 1279038238836817932)) (node (lf 133603213631667) (lf 7084261372214724771856) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028331806735) (lf 6715425577628246376478) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 84122371432581) (lf 8523800631) (lf 1062965521542905892) (lf 84122371432581)) (node (lf 8412526040113556504708) (lf 878300893047848976) (lf 1071954578587369522) (lf 8412526040113556504708)) (node (lf 864791196094234776) (lf 783709901133414424) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 102762974726248130400632900) (lf 6863008542915004121128) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 96216999387275) (lf 3326211) (lf 6272631650169745866760) (lf 96216999387275)) (node (lf 8633913991695816810658) (lf 878304192522305566) (lf 8560090982201348735014) (lf 8633913991695816810658)) (node (lf 140200551833775) (lf 7822257240352062128152) (lf 140200551833775) (lf 140200551833775)) (node (lf 1728715) (lf 9371954890327439704108) (lf 1728715) (lf 1728715))) (node (node (lf 1220629) (lf 3326251) (lf 7010528436916257636364) (lf 1220629)) (node (lf 131403519221903) (lf 954870335869190202) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135754527527676485877768) (lf 1144013269854748700) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852630117) (lf 7379562420672666271798) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 872488965) (lf 1144045712696787118) (lf 1004407179904008204) (lf 872488965)) (node (lf 87421577519247) (lf 3408225) (lf 8560226080294565445652) (lf 87421577519247)) (node (lf 12148170917) (lf 6715389541134645952528) (lf 12148170917) (lf 12148170917)) (node (lf 8191291231262545068174) (lf 7084387480700872769566) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 5033517067) (lf 2007257) (lf 950363986791481392) (lf 5033517067)) (node (lf 8486322024707295297670) (lf 878304192119652376) (lf 1099008062188847212) (lf 8486322024707295297670)) (node (lf 12550758555) (lf 7084261376612771282968) (lf 12550758555) (lf 12550758555)) (node (lf 974931) (lf 9371846801737359360040) (lf 974931) (lf 974931))) (node (node (lf 7600842271574514024582) (lf 3375377) (lf 7674647250169005228040) (lf 7600842271574514024582)) (node (lf 11068532859376786292748) (lf 878307491728326696) (lf 8781442906086034505770) (lf 11068532859376786292748)) (node (lf 12953575585) (lf 7822347312344609701912) (lf 12953575585) (lf 12953575585)) (node (lf 1843421) (lf 9371783754641110941742) (lf 1843421) (lf 1843421))) (node (node (lf 7822230218758660702340) (lf 3326259) (lf 8707908114877520871436) (lf 7822230218758660702340)) (node (lf 1450033) (lf 1008913531800387648) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769480) (lf 900825483422728220) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 7379562422871689527354) (lf 1892455) (lf 1892455)))) (node (node (node (lf 13221601413) (lf 893009) (lf 792714904653398036) (lf 13221601413)) (node (lf 123708011454609) (lf 3408241) (lf 1071946882005975076) (lf 123708011454609)) (node (lf 134702322458773) (lf 7600869285471334072336) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388905489) (lf 7822338308443889827870) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 24740957921293) (lf 16846250171) (lf 950373883738456132) (lf 24740957921293)) (node (lf 11879653543) (lf 1144003925751349272) (lf 7231916400593078714404) (lf 11879653543)) (node (lf 35738356244511) (lf 6862963498122637312024) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288981) (lf 9371729710346070769708) (lf 6510288981) (lf 6510288981))) (node (node (lf 88520417992845) (lf 3375389) (lf 6272559594774731063308) (lf 88520417992845)) (node (lf 15906218149) (lf 878304193596047406) (lf 7674701315354766327856) (lf 15906218149)) (node (lf 97926681115943859833552900) (lf 1144001175226662940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 8264961099116549947444) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10671546503) (lf 3350935) (lf 7010510423617259749390) (lf 10671546503)) (node (lf 35737416572945) (lf 1008922877850550356) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928551710733) (lf 1008919572671741980) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257865) (lf 9371954898024021098554) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 7305658333200028598407) (lf 64328208916533) (lf 122608298491966) (lf 7305658333200028598407)) (node (lf 29140078370853) (lf 3383707) (lf 1044928582776586282) (lf 29140078370853)) (node (lf 16577388711) (lf 8265006115321614434320) (lf 16577388711) (lf 16577388711)) (node (lf 123709085556881) (lf 7822194198753371848744) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 918828891648401546) (lf 1148555359906676926) (lf 7674485120582419595272) (lf 918828891648401546)) (node (lf 8560081976655523119240) (lf 109964249595932) (lf 9002947946860493013028) (lf 8560081976655523119240)) (node (lf 69823216672799) (lf 7379508360984463310872) (lf 69823216672799) (lf 69823216672799)) (node (lf 778333) (lf 9371783753541599313964) (lf 778333) (lf 778333))) (node (node (lf 114909770817673) (lf 3326245) (lf 1062937482385784844) (lf 114909770817673)) (node (lf 61026049810447) (lf 1144021519816441908) (lf 8707800049377184710706) (lf 61026049810447)) (node (lf 13893181639) (lf 837765192095219740) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 8265042163909842763828) (lf 1876131) (lf 1876131))) (node (node (lf 10268876937) (lf 3424585) (lf 1044923084413141012) (lf 10268876937)) (node (lf 864788446778294416) (lf 810727101253779472) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130305886871693) (lf 7379472335485979164702) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 7600977402648716738632) (lf 16040943819) (lf 16040943819))))) (node (node (node (node (lf 1335429) (lf 7449731119) (lf 1004417075240370184) (lf 1335429)) (node (lf 10478164980977407000588) (lf 3473749) (lf 7674638249566820237332) (lf 10478164980977407000588)) (node (lf 8929043885775664726162) (lf 8264852992934283558928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 7600869293167915466782) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 110511187435657) (lf 2023655) (lf 950356289538883622) (lf 110511187435657)) (node (lf 56628540203047) (lf 878307490117713936) (lf 1062953976402378814) (lf 56628540203047)) (node (lf 67623924949035) (lf 864774695634042904) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510330671253) (lf 7084387486198430908456) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 113809185431687) (lf 3211529) (lf 8707601867903835865096) (lf 113809185431687)) (node (lf 1417261) (lf 918841536971112478) (lf 8707718977986822127654) (lf 1417261)) (node (lf 9371810785588751548590) (lf 7527136356769936703512) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1663131) (lf 7822230230848925761582) (lf 1663131) (lf 1663131))) (node (node (lf 46732801155093) (lf 3506477) (lf 9002776796880513089548) (lf 46732801155093)) (node (lf 105015105904783) (lf 1144021520219095098) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107132035271) (lf 918834384642424860) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 8265006136212335362102) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 1409392645) (lf 909421) (lf 950340894765252622) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 3162467) (lf 8707908119275567382548) (lf 8191075032088930599054)) (node (lf 12148170901) (lf 6641611572038928285712) (lf 12148170901) (lf 12148170901)) (node (lf 1712209) (lf 7822257243650597011486) (lf 1712209) (lf 1712209))) (node (node (lf 13624254603) (lf 8523833451) (lf 1004417077924724784) (lf 13624254603)) (node (lf 57727112241189) (lf 878307490654584856) (lf 6567788577942053109796) (lf 57727112241189)) (node (lf 138001528610987) (lf 7822131139562495524888) (lf 138001528610987) (lf 138001528610987)) (node (lf 103367511432038938879508502) (lf 8265096200508301541416) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 44531361898509) (lf 3522833) (lf 8707718961494147710984) (lf 44531361898509)) (node (lf 11611234469) (lf 1144021519011135528) (lf 8707718980185845383210) (lf 11611234469)) (node (lf 12953460897) (lf 9371900836136794882072) (lf 12953460897) (lf 12953460897)) (node (lf 794719) (lf 7822284274044454305838) (lf 794719) (lf 794719))) (node (node (lf 1677910035) (lf 3506485) (lf 6493920524759159963662) (lf 1677910035)) (node (lf 3288719405) (lf 1144021520621748288) (lf 3288719405) (lf 3288719405)) (node (lf 5167996939) (lf 1008911876090232860) (lf 5167996939) (lf 5167996939)) (node (lf 6912794663) (lf 8265006138411358617658) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 7231862348606289805445) (lf 860209) (lf 1062965520469164052) (lf 7231862348606289805445)) (node (lf 1008911880453079184) (lf 3539313) (lf 801732003874881574) (lf 1008911880453079184)) (node (lf 65425170161703) (lf 7084369458605781860368) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510223433) (lf 8265069173412979130398) (lf 6510223433) (lf 6510223433))) (node (node (lf 42333143932933) (lf 2007261) (lf 1062977069569114216) (lf 42333143932933)) (node (lf 15637749927) (lf 107213658325020) (lf 8781442902787499622436) (lf 15637749927)) (node (lf 69823350956087) (lf 9371720692151699734552) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288921) (lf 7527082324569524437036) (lf 6510288921) (lf 6510288921))) (node (node (lf 97316511015049) (lf 3490077) (lf 7674512144379207122956) (lf 97316511015049)) (node (lf 1433647) (lf 918841538044854318) (lf 9002866888664269963312) (lf 1433647)) (node (lf 125908377215173) (lf 864783491727163420) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976446263456) (lf 7527109350565335220276) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1253401) (lf 3473729) (lf 7674638246268285353998) (lf 1253401)) (node (lf 97318524526761) (lf 684626310076760080) (lf 97318524526761) (lf 97318524526761)) (node (lf 59928551661581) (lf 1144037459110920220) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 8265042170506912530496) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 22541666230281) (lf 2007283) (lf 127557510103144) (lf 22541666230281)) (node (lf 55528894341157) (lf 3506559) (lf 801737501433020464) (lf 55528894341157)) (node (lf 1499317) (lf 7822320286348798918672) (lf 1499317) (lf 1499317)) (node (lf 941365585509941392) (lf 6715398561528040243240) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 43431850270731) (lf 1040449) (lf 7674512142180183867400) (lf 43431850270731)) (node (lf 32438613270539) (lf 113262784528412) (lf 6567806593440074252326) (lf 32438613270539)) (node (lf 106115691372703) (lf 8264952076524132401176) (lf 106115691372703) (lf 106115691372703)) (node (lf 680011) (lf 7822284272944942678060) (lf 680011) (lf 680011))) (node (node (lf 7674566190327676371080) (lf 3260711) (lf 6493992581253686394892) (lf 7674566190327676371080)) (node (lf 91277957943850287122169894) (lf 878307492667850806) (lf 8707908142365311565886) (lf 91277957943850287122169894)) (node (lf 13893165191) (lf 927837185984806940) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 9371864822732938641460) (lf 1892515) (lf 1892515))) (node (node (lf 7969714099905612644488) (lf 3244363) (lf 6272631656766815633428) (lf 7969714099905612644488)) (node (lf 63225610018867) (lf 900799095143366672) (lf 63225610018867) (lf 63225610018867)) (node (lf 130306155323533) (lf 8264916051025648255006) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 8265096218100487585864) (lf 9224444023324234301610) (lf 9224444023324234301610)))))) (node (node (node (node (node (lf 155653) (lf 15906726093) (lf 8265096220299510841420) (lf 155653)) (node (lf 3959676955) (lf 3490125) (lf 8707601874500905631764) (lf 3959676955)) (node (lf 92487031319406406334308386) (lf 1143993478645252112) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898132676) (lf 7084333437505344225310) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 79791760605864921497911300) (lf 2007221) (lf 134155385176180) (lf 79791760605864921497911300)) (node (lf 88255274414894044026257412) (lf 89619861569552) (lf 1062946279820984368) (lf 88255274414894044026257412)) (node (lf 1499289) (lf 9371864802941729341456) (lf 1499289) (lf 1499289)) (node (lf 679955) (lf 6715425583125804515368) (lf 679955) (lf 679955))) (node (node (lf 25840603750407) (lf 3187075) (lf 765699906710355976) (lf 25840603750407)) (node (lf 90068884478223274941366282) (lf 139648916504604) (lf 7674638259462424887334) (lf 90068884478223274941366282)) (node (lf 105015911309487) (lf 7527091320773662916632) (lf 105015911309487) (lf 105015911309487)) (node (lf 1827037) (lf 8265042159511796252716) (lf 1827037) (lf 1827037))) (node (node (lf 82814444134824463330082835) (lf 3457321) (lf 8707601870102859120652) (lf 82814444134824463330082835)) (node (lf 97318524510351) (lf 1144014371850010678) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874309) (lf 837768490630152220) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 9371900851529957670964) (lf 1597603) (lf 1597603)))) (node (node (node (lf 1204363) (lf 140203773452495) (lf 116009215295500) (lf 1204363)) (node (lf 10551960982613777399822) (lf 3539287) (lf 7010564470111323176980) (lf 10551960982613777399822)) (node (lf 64324987412517) (lf 7084306408210998558736) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858267791) (lf 7084369466302363254814) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 7379454313395251101828) (lf 17114783927) (lf 950367284923760682) (lf 7379454313395251101828)) (node (lf 88859811120685952352403462) (lf 107212584484888) (lf 1071964474192019524) (lf 88859811120685952352403462)) (node (lf 12819325107) (lf 1008889885857382424) (lf 12819325107) (lf 12819325107)) (node (lf 9002984002601856041108) (lf 7527136365566029725736) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 96217938911367) (lf 3195149) (lf 7674611221371986198536) (lf 96217938911367)) (node (lf 59926403964965) (lf 1008913529518686238) (lf 9002947947960004640806) (lf 59926403964965)) (node (lf 1581121) (lf 7600959361861928157208) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 7822239238048180518958) (lf 6510321741) (lf 6510321741))) (node (node (lf 83418980840616371656237060) (lf 3506479) (lf 8707655913298387664908) (lf 83418980840616371656237060)) (node (lf 131403384938639) (lf 927847087293972544) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 864793387331960860) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 8265060179407863906358) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 4630814725) (lf 7449944113) (lf 950373880114577422) (lf 4630814725)) (node (lf 88521357598865) (lf 3342697) (lf 792723705108496420) (lf 88521357598865)) (node (lf 1482901) (lf 8264925050528321617936) (lf 1482901) (lf 1482901)) (node (lf 53331750412361) (lf 7600923336363444011038) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 13624500363) (lf 2056435) (lf 1098994319367241776) (lf 13624500363)) (node (lf 57727649128485) (lf 954852741401444376) (lf 6567806592340562624548) (lf 57727649128485)) (node (lf 1581237) (lf 7084306412609045069848) (lf 1581237) (lf 1581237)) (node (lf 2023635) (lf 6862972516317008347180) (lf 2023635) (lf 2023635))) (node (node (lf 44531361882121) (lf 3293461) (lf 8781587002582412951560) (lf 44531361882121)) (node (lf 11879686309) (lf 864785697394393132) (lf 9003074050948594499626) (lf 11879686309)) (node (lf 1630403) (lf 819741997224149020) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 8265069182209072152622) (lf 1827023) (lf 1827023))) (node (node (lf 3691175943) (lf 3473719) (lf 765699907113009166) (lf 3691175943)) (node (lf 4362477615) (lf 954875282128011340) (lf 4362477615) (lf 4362477615)) (node (lf 13758980235) (lf 1008916274136809500) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 7822338323837052616762) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 10134560903) (lf 7852679219) (lf 116009886548010) (lf 10134560903)) (node (lf 352291) (lf 3342709) (lf 1071947981517602854) (lf 352291)) (node (lf 12819292339) (lf 7822257235954015617040) (lf 12819292339) (lf 12819292339)) (node (lf 123709085573325) (lf 6420241649148895789096) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 112709673787531) (lf 8523735103) (lf 6051162634893771505672) (lf 112709673787531)) (node (lf 11342749833) (lf 100066497314844) (lf 8707664933691781955620) (lf 11342749833)) (node (lf 34638576148511) (lf 7527055291976643887128) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564368537) (lf 7600878308063751618604) (lf 14564368537) (lf 14564368537))) (node (node (lf 88520417976457) (lf 3473695) (lf 765699906978791436) (lf 88520417976457)) (node (lf 34637904994343) (lf 1144021519413788718) (lf 8707908134668730171440) (lf 34637904994343)) (node (lf 8412634141899923931268) (lf 810742494416699420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 7527136372163099492404) (lf 942187) (lf 942187))) (node (node (lf 1261056275853262856) (lf 3195205) (lf 747685509006147604) (lf 1261056275853262856)) (node (lf 97318390276241) (lf 7084234350616960499728) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344827939107644646129676) (lf 7084306415907579953182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960491) (lf 9371864829330008408128) (lf 7449960491) (lf 7449960491))))) (node (node (node (node (lf 155659) (lf 15906676909) (lf 9371954909019137376334) (lf 155659)) (node (lf 12550627475) (lf 3440975) (lf 8707610881700160389140) (lf 12550627475)) (node (lf 102816485367955) (lf 6641539514444890226704) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707854107422429315212) (lf 7822203200455068467230) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 110510650499207) (lf 16443547829) (lf 950357388916310052) (lf 110510650499207)) (node (lf 8412526040113757855906) (lf 756694357259911184) (lf 936846589766008882) (lf 8412526040113757855906)) (node (lf 1581225) (lf 9371900831738748370960) (lf 1581225) (lf 1581225)) (node (lf 1728659) (lf 7822230227550390878248) (lf 1728659) (lf 1728659))) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 1044923083607834632) (lf 81605370723237347941498886)) (node (lf 129204361732267) (lf 878297595452440606) (lf 9002803832771928522790) (lf 129204361732267)) (node (lf 140200551866543) (lf 7084387477402337886232) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810587) (lf 9371873825534146887724) (lf 1810587) (lf 1810587))) (node (node (lf 12013723795) (lf 3244331) (lf 7674593209172499939340) (lf 12013723795)) (node (lf 131403519221927) (lf 900827140340645946) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485877828) (lf 927840484519739420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 7822257256844736544822) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 1597587) (lf 1144045712696983758) (lf 1004396184787566604) (lf 1597587)) (node (lf 105014166282395) (lf 3490139) (lf 8707718968091217477652) (lf 105014166282395)) (node (lf 1387172460461703188) (lf 9371702673355143708688) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 131405532717199) (lf 7822239229252087496734) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 1006739467) (lf 2023657) (lf 1062972119015325738) (lf 1006739467)) (node (lf 8486322024707362447522) (lf 810737553325326360) (lf 1062977066146562152) (lf 8486322024707362447522)) (node (lf 12550824107) (lf 6641539518842936737816) (lf 12550824107) (lf 12550824107)) (node (lf 974937) (lf 9371810772940340330536) (lf 974937) (lf 974937))) (node (node (lf 7600842263877932630150) (lf 3162383) (lf 8560081958509419560968) (lf 7600842263877932630150)) (node (lf 59926672416781) (lf 837761900606865448) (lf 7674638261661448142890) (lf 59926672416781)) (node (lf 12953575601) (lf 7822338305145354944536) (lf 12953575601) (lf 12953575601)) (node (lf 6241755165) (lf 7527109347266800336942) (lf 6241755165) (lf 6241755165))) (node (node (lf 810731505810817156) (lf 3227955) (lf 7231979437793722482700) (lf 810731505810817156)) (node (lf 8781442908838841073806) (lf 1008911876090232867) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7969930299079227113608) (lf 954865381221548060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 8265096208204882935862) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 13221568645) (lf 893033) (lf 950350790772703252) (lf 13221568645)) (node (lf 123708011454623) (lf 3342701) (lf 936838893184614436) (lf 123708011454623)) (node (lf 12148056213) (lf 7084360451406527102992) (lf 12148056213) (lf 12148056213)) (node (lf 53331750412305) (lf 7822320294045380313118) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 42332338626571) (lf 17114816747) (lf 1062972120357503038) (lf 42332338626571)) (node (lf 10920940892388331929608) (lf 1008895936929988632) (lf 9002776810074652622884) (lf 10920940892388331929608)) (node (lf 1564735) (lf 6420241640352802766872) (lf 1564735) (lf 1564735)) (node (lf 2023575) (lf 7600842279266732589100) (lf 2023575) (lf 2023575))) (node (node (lf 10035389090457605750792) (lf 3473689) (lf 6493893502061884063756) (lf 10035389090457605750792)) (node (lf 15906250925) (lf 1144008874291871788) (lf 8707664940288851722288) (lf 15906250925)) (node (lf 55530505183301) (lf 927828389891653660) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 6863008549512073887796) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12282175639) (lf 3440955) (lf 1062937482520002574) (lf 12282175639)) (node (lf 35737416605713) (lf 954876383787122766) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 1008918473160097820) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 9371873833230728282170) (lf 1908841) (lf 1908841)))) (node (node (node (lf 13355835527) (lf 9224480056519836713138) (lf 116010423418930) (lf 13355835527)) (node (lf 1400995) (lf 3219847) (lf 855777398426681386) (lf 1400995)) (node (lf 12819292327) (lf 7527136352371890192400) (lf 12819292327) (lf 12819292327)) (node (lf 123709085573265) (lf 7084324435803647606824) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 112711552868493) (lf 140204310388927) (lf 8559919828922833928200) (lf 112711552868493)) (node (lf 15637815465) (lf 105564055535644) (lf 8560226089090658467876) (lf 15637815465)) (node (lf 69823216705567) (lf 6715425574329711493144) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777865) (lf 7379535393577343860780) (lf 1777865) (lf 1777865))) (node (node (lf 114909770817677) (lf 3227941) (lf 882793497290637324) (lf 114909770817677)) (node (lf 25841409253391) (lf 927848737702264884) (lf 9003074054247129382960) (lf 25841409253391)) (node (lf 5302198343) (lf 1144008871808172060) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 9371810779537410097204) (lf 1925349) (lf 1925349))) (node (node (lf 10268893321) (lf 3342661) (lf 855771900063236116) (lf 10268893321)) (node (lf 864788446912544936) (lf 711647907975233552) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912724082829) (lf 6641602572536254922782) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 8265096213702441074752) (lf 15906726091) (lf 15906726091))))) (node (node (node (node (lf 1106053) (lf 1957999) (lf 950349690455752712) (lf 1106053)) (node (lf 10478164980977407000588) (lf 3375445) (lf 6567833605142233874452) (lf 10478164980977407000588)) (node (lf 133603213598867) (lf 7379409277394614468624) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465414) (lf 6862999530218191224862) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 92918464454789) (lf 7986798647) (lf 1062972118612672548) (lf 92918464454789)) (node (lf 1368103) (lf 819744752043212816) (lf 1098976176351641650) (lf 1368103)) (node (lf 1531963) (lf 810731499300290584) (lf 1531963) (lf 1531963)) (node (lf 102762089264516544363790356) (lf 7084369471799921393704) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 113809185431691) (lf 3350935) (lf 6493992579054663139336) (lf 113809185431691)) (node (lf 8633859947400709554314) (lf 864780749256523806) (lf 8707664934791293583398) (lf 8633859947400709554314)) (node (lf 140200551833759) (lf 8264979098121896673304) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056403) (lf 6715425586424339398702) (lf 2056403) (lf 2056403))) (node (node (lf 46731190509587) (lf 3375405) (lf 7231889365801174908940) (lf 46731190509587)) (node (lf 105015105904807) (lf 1008908582051905594) (lf 105015105904807) (lf 105015105904807)) (node (lf 99135754527527676485861384) (lf 837769590141796380) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693637) (lf 7527136373262611120182) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 1409359877) (lf 1144045712428351662) (lf 1044951121422778380) (lf 1409359877)) (node (lf 105014032031895) (lf 3440993) (lf 8707800032884510294036) (lf 105014032031895)) (node (lf 12148170901) (lf 6862963493724590800912) (lf 12148170901) (lf 12148170901)) (node (lf 8781650092566125297806) (lf 7379535385880762466334) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 9597722763) (lf 1908953) (lf 1004407182319927344) (lf 9597722763)) (node (lf 1384489) (lf 864774695634100248) (lf 1099009161700474990) (lf 1384489)) (node (lf 16845856939) (lf 7379409281792660979736) (lf 16845856939) (lf 16845856939)) (node (lf 974919) (lf 7822338313941447966760) (lf 974919) (lf 974919))) (node (node (lf 1187857) (lf 3408145) (lf 8560090965708674318344) (lf 1187857)) (node (lf 11068532859376786243596) (lf 1008898686447255592) (lf 9002803834970951778346) (lf 11068532859376786243596)) (node (lf 106115691323553) (lf 8265069170114444247064) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 7379562416274619760686) (lf 14832804045) (lf 14832804045))) (node (node (lf 954862087049461892) (lf 3375413) (lf 8781695091172493295628) (lf 954862087049461892)) (node (lf 26941189365801) (lf 1144019866924613667) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560262142083443753096) (lf 918839882200645660) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 7527136375461634375738) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 11074183301) (lf 892977) (lf 1004399483859370004) (lf 11074183301)) (node (lf 864779649745617040) (lf 3441009) (lf 1098968479770247204) (lf 864779649745617040)) (node (lf 1499191) (lf 7822230214356251344912) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 8265060166213724373022) (lf 6510223437) (lf 6510223437))) (node (node (lf 42333143965709) (lf 2056437) (lf 1062965523690389572) (lf 42333143965709)) (node (lf 97318121824393) (lf 1144021517937393688) (lf 7674638258362913259556) (lf 97318121824393)) (node (lf 69823350956091) (lf 7084324427007554584600) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385289) (lf 6715425585324827770924) (lf 5973385289) (lf 5973385289))) (node (node (lf 97316511015053) (lf 3391773) (lf 6493920523659648335884) (lf 97316511015053)) (node (lf 130303739076749) (lf 864786796906020910) (lf 8560145030894435418160) (lf 130303739076749)) (node (lf 117111747322053) (lf 774711497837576220) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 9371765743541136310324) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 12282224791) (lf 3375425) (lf 6494019603950962294798) (lf 12282224791)) (node (lf 4362477609) (lf 1144030866671910996) (lf 4362477609) (lf 4362477609)) (node (lf 59928820162629) (lf 1144027563506122780) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 7527172407557188288576) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 1122313) (lf 1675403390463279156) (lf 116011631378500) (lf 1122313)) (node (lf 24741763391493) (lf 3408255) (lf 1062942981286101034) (lf 24741763391493)) (node (lf 100617327796375) (lf 9371810759746200797200) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085524113) (lf 8264916056523206393896) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 918828891447050372) (lf 1148553160883421374) (lf 720657313366704136) (lf 918828891447050372)) (node (lf 1400875) (lf 112161125400604) (lf 8707908128071660404772) (lf 1400875)) (node (lf 69823216607263) (lf 7527082313574408159256) (lf 69823216607263) (lf 69823216607263)) (node (lf 761931) (lf 7379562415175108132908) (lf 761931) (lf 761931))) (node (node (lf 114910844559497) (lf 3162407) (lf 1098966279404814348) (lf 114910844559497)) (node (lf 34637770711055) (lf 837769597188259894) (lf 9002947954557074407474) (lf 34637770711055)) (node (lf 15503794375) (lf 864786790262095900) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 9371846808334429126708) (lf 1925351) (lf 1925351))) (node (node (lf 14563877013) (lf 3457353) (lf 1062937482922655764) (lf 14563877013)) (node (lf 1466419) (lf 819734300642738192) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 7527046288075924013086) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 7822338331533634011208) (lf 16040943787) (lf 16040943787))))) (node (node (node (node (lf 1597573) (lf 69826438094895) (lf 1044951121154342920) (lf 1597573)) (node (lf 1279072873654419468) (lf 3490133) (lf 8560081965106489327636) (lf 1279072873654419468)) (node (lf 8929061900174174208146) (lf 9371657637358869921808) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644899552838074382) (lf 7822230222052832739358) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 110512261177481) (lf 2023607) (lf 950357389050527782) (lf 110512261177481)) (node (lf 88858040197222780681601030) (lf 918841536031588368) (lf 1071961175657136190) (lf 88858040197222780681601030)) (node (lf 11584834533905444192282) (lf 900803493189877784) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 134704470204565) (lf 7527109343968265453608) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 96217938927759) (lf 3227913) (lf 6494001586253917896712) (lf 96217938927759)) (node (lf 26941055131685) (lf 927848736225869854) (lf 7674728331454972461094) (lf 26941055131685)) (node (lf 9371810785588751548574) (lf 7600923333064909127704) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056347) (lf 8264952088618760306734) (lf 2056347) (lf 2056347))) (node (node (lf 46731190509573) (lf 3359023) (lf 6567833600744187363340) (lf 46731190509573)) (node (lf 131404458746027) (lf 900825489529700416) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912455614601) (lf 927841584031383580) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 9371810780636921724982) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 2483134469) (lf 7449976913) (lf 116009215311886) (lf 2483134469)) (node (lf 8191210140627843104918) (lf 3195235) (lf 8781713109969049321492) (lf 8191210140627843104918)) (node (lf 16443154611) (lf 6715398548333900709904) (lf 16443154611) (lf 16443154611)) (node (lf 44535523156041) (lf 8264979101420431556638) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 10403045515) (lf 8523833403) (lf 1044951123838697520) (lf 10403045515)) (node (lf 26940786663433) (lf 900827138058944536) (lf 7674593222366639472676) (lf 26940786663433)) (node (lf 9224227823600260169882) (lf 8264852997332330070040) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777875) (lf 9371900844932887904296) (lf 1777875) (lf 1777875))) (node (node (lf 26939175854089) (lf 3358995) (lf 7674728314962298044424) (lf 26939175854089)) (node (lf 95119232770189) (lf 810742501865848876) (lf 8707746001783609655338) (lf 95119232770189)) (node (lf 12953460897) (lf 9371954879332323426328) (lf 12953460897) (lf 12953460897)) (node (lf 778319) (lf 8265006131814288850990) (lf 778319) (lf 778319))) (node (node (lf 2080579607) (lf 3522869) (lf 6567707501054132387854) (lf 2080579607)) (node (lf 35737416622121) (lf 918844286085726280) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302214667) (lf 1144019866924613660) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 9371810782835944980538) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1006706695) (lf 7047094321) (lf 116009483894820) (lf 1006706695)) (node (lf 8265006124671624741008) (lf 3178869) (lf 855775199403425830) (lf 8265006124671624741008)) (node (lf 11437260579116744491030) (lf 7822239221555506102288) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53331750363153) (lf 9371873817837565493278) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 42334217805837) (lf 1941725) (lf 1062977070374420584) (lf 42334217805837)) (node (lf 128104447402121) (lf 94568939094044) (lf 9002803831672416895012) (lf 128104447402121)) (node (lf 35738356146207) (lf 6641611576436974796824) (lf 35738356146207) (lf 35738356146207)) (node (lf 5973286937) (lf 7600869300864496861228) (lf 5973286937) (lf 5973286937))) (node (node (lf 114908697059465) (lf 3522845) (lf 8707529812508821061644) (lf 114908697059465)) (node (lf 26941189349415) (lf 954870335063883822) (lf 7674728336952530599984) (lf 26941189349415)) (node (lf 125908377247941) (lf 954855485616750620) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 7822257255745224917044) (lf 843877) (lf 843877))) (node (node (lf 1261021641035644936) (lf 3506497) (lf 8707655914397899292686) (lf 1261021641035644936)) (node (lf 106114751783085) (lf 6420151563962208682000) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 6346436652957855711262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 9371846814931498893376) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 40133852274697) (lf 16443662549) (lf 129756533358700) (lf 40133852274697)) (node (lf 88253503491431971867082756) (lf 3539327) (lf 855780696961564720) (lf 88253503491431971867082756)) (node (lf 12953510041) (lf 8265042144118633463824) (lf 12953510041) (lf 12953510041)) (node (lf 1008921229322190992) (lf 6862972514117985091624) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 43431850270727) (lf 8523620417) (lf 8559955857719852957704) (lf 43431850270727)) (node (lf 32438747488267) (lf 116559171977244) (lf 7674611237864660615206) (lf 32438747488267)) (node (lf 140200686117047) (lf 9371756720948718764056) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 8265006130714777223212) (lf 1007691) (lf 1007691))) (node (node (lf 7674638247921714299016) (lf 3309863) (lf 6567779557548658819084) (lf 7674638247921714299016)) (node (lf 91277957943850287122169870) (lf 927848737836482614) (lf 8781695118660283990078) (lf 91277957943850287122169870)) (node (lf 15503777927) (lf 954858784151683100) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 7822347327737772490804) (lf 1990891) (lf 1990891))) (node (node (lf 1269787) (lf 3375437) (lf 6493992585651732906004) (lf 1269787)) (node (lf 32439150206995) (lf 918813493921284112) (lf 32439150206995) (lf 32439150206995)) (node (lf 130306960629957) (lf 9371720695450234617886) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 9371900862525073948744) (lf 1941613) (lf 1941613)))))) (node (node (node (node (node (lf 548869) (lf 15906726061) (lf 9371900864724097204300) (lf 548869)) (node (lf 10671579283) (lf 3539277) (lf 6494001592850987663380) (lf 10671579283)) (node (lf 92487031301390908245950482) (lf 6198817656675055681552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 7379481342685233922078) (lf 8117504253868195217548) (lf 8117504253868195217548))) (node (node (lf 79791760605869319544422404) (lf 16443547861) (lf 950352990869733412) (lf 79791760605869319544422404)) (node (lf 95119098552453) (lf 107212047613968) (lf 1071953479075741744) (lf 95119098552453)) (node (lf 1581237) (lf 8265069165716397735952) (lf 1581237) (lf 1581237)) (node (lf 1745107) (lf 6862999535715749363752) (lf 1745107) (lf 1745107))) (node (node (lf 43433863536647) (lf 3195139) (lf 792721504474628104) (lf 43433863536647)) (node (lf 90068884532266470469812234) (lf 139651063988252) (lf 8560081975002093977638) (lf 90068884532266470469812234)) (node (lf 105015911309471) (lf 7822239225953552613400) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 9371846803936382615596) (lf 1810643) (lf 1810643))) (node (node (lf 10134659219) (lf 3506473) (lf 9002749775282748817420) (lf 10134659219)) (node (lf 131403519221931) (lf 1144021519950659638) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120437257) (lf 864790088797028380) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 9371954894725486215220) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 1335435) (lf 140203773452463) (lf 950349690724188172) (lf 1335435)) (node (lf 10551960982613777367054) (lf 3359067) (lf 7674647256766074994708) (lf 10551960982613777367054)) (node (lf 64324987412501) (lf 7600815242275805528080) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967695) (lf 7379517371482252951582) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 7379454317793767399558) (lf 16577781943) (lf 950373881993625642) (lf 7379454317793767399558)) (node (lf 100617059360903) (lf 878288798956634136) (lf 1062963872007028816) (lf 100617059360903)) (node (lf 12819325099) (lf 1143997876691763224) (lf 12819325099) (lf 12819325099)) (node (lf 9003002017000365523092) (lf 7600923341861002149928) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 113811198828687) (lf 3244301) (lf 8707628889501600137224) (lf 113811198828687)) (node (lf 59926403964941) (lf 1144021518340046878) (lf 6567833617236861780010) (lf 59926403964941)) (node (lf 4362592305) (lf 7822320290746845429784) (lf 4362592305) (lf 4362592305)) (node (lf 6510321693) (lf 8264961095818015064110) (lf 6510321693) (lf 6510321693))) (node (node (lf 117108257235091) (lf 3522863) (lf 9002803818478277361676) (lf 117108257235091)) (node (lf 131404458745999) (lf 927848738507571264) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668971721) (lf 900822184887795740) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 9371864823832450269238) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 9463472261) (lf 909393) (lf 116009215361044) (lf 9463472261)) (node (lf 123705863954585) (lf 3178861) (lf 801730904363253796) (lf 123705863954585)) (node (lf 2007221) (lf 9371729694952907980816) (lf 2007221) (lf 2007221)) (node (lf 5436465225) (lf 7822284265248361283614) (lf 5436465225) (lf 5436465225))) (node (node (lf 7453250302387237781643) (lf 2056427) (lf 950373882530496562) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 954846689523949592) (lf 7010528450110397169700) (lf 57727112224777)) (node (lf 1581229) (lf 7822176175558769311768) (lf 1581229) (lf 1581229)) (node (lf 1728663) (lf 7084333445201925619756) (lf 1728663) (lf 1728663))) (node (node (lf 44533509398541) (lf 3375385) (lf 9002947931467330224136) (lf 44533509398541)) (node (lf 97318390243469) (lf 878307491996762156) (lf 7010564485504485965872) (lf 97318390243469)) (node (lf 1663171) (lf 864777994168942620) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 8265096203806836424750) (lf 2089183) (lf 2089183))) (node (node (lf 10268893331) (lf 3506487) (lf 792721504877281294) (lf 10268893331)) (node (lf 3288719377) (lf 954875284275494988) (lf 3288719377) (lf 3288719377)) (node (lf 15772278987) (lf 1144024264971190300) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 8265060181606887161914) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 11208302727) (lf 16443662515) (lf 122606956314666) (lf 11208302727)) (node (lf 417827) (lf 3252619) (lf 1098969579281874982) (lf 417827)) (node (lf 12282388647) (lf 8264979093723850162192) (lf 12282388647) (lf 12282388647)) (node (lf 114912858316945) (lf 6641602578033813061672) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 112711552835723) (lf 115457101795695841518534718) (lf 6272523563778688778248) (lf 112711552835723)) (node (lf 15637749925) (lf 107214597963804) (lf 8560145024297365651492) (lf 15637749925)) (node (lf 69823216705591) (lf 7822203197156533583896) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272265) (lf 8264961094718503436332) (lf 15101272265) (lf 15101272265))) (node (node (lf 97316510998665) (lf 3490079) (lf 792721504743063564) (lf 97316510998665)) (node (lf 26941189316623) (lf 864790095440904244) (lf 8781695110963702595632) (lf 26941189316623)) (node (lf 8412670170696942895236) (lf 864785690750451740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942115) (lf 7600923348458071916596) (lf 942115) (lf 942115))) (node (node (lf 1261056275853246472) (lf 3227973) (lf 765699907515662356) (lf 1261056275853246472)) (node (lf 106114751766673) (lf 7822104113566684741648) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114897932) (lf 8264898036627138740254) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7181262891) (lf 7822347334334842257472) (lf 7181262891) (lf 7181262891))))) (node (node (node (node (lf 548875) (lf 130307497500845) (lf 9371954912317672259668) (lf 548875)) (node (lf 12550627467) (lf 3457359) (lf 6494019607249497178132) (lf 12550627467)) (node (lf 133603213615283) (lf 6715326490739862650896) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854109071898083468) (lf 8264925058224903012382) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 110511187370119) (lf 16443416757) (lf 950373881590972452) (lf 110511187370119)) (node (lf 8412490009117514285188) (lf 878297594512916496) (lf 1044932980823097394) (lf 8412490009117514285188)) (node (lf 1581209) (lf 9371954874934276915216) (lf 1581209) (lf 1581209)) (node (lf 1744981) (lf 8264952085320225423400) (lf 1744981) (lf 1744981))) (node (node (lf 81605370723245044522893318) (lf 3293443) (lf 1062937482117349384) (lf 81605370723245044522893318)) (node (lf 102816082649227) (lf 810737553727979550) (lf 7010564480006927826982) (lf 102816082649227)) (node (lf 140200551866527) (lf 7379535382582227583000) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827019) (lf 8265096202707324796972) (lf 1827019) (lf 1827019))) (node (node (lf 12013756563) (lf 3260715) (lf 6494019602851450667020) (lf 12013756563)) (node (lf 105015240155279) (lf 918841538850160698) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135164195684672269221896) (lf 954862082686615580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 8264979114614571089974) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 7158066364012550996100) (lf 1144045712696983726) (lf 950356287794053132) (lf 7158066364012550996100)) (node (lf 105014166282391) (lf 3318163) (lf 8781505944386189901844) (lf 105014166282391)) (node (lf 1387172460461588500) (lf 6420241635954756255760) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 131405532684431) (lf 8264961087021922041886) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 2885787659) (lf 16443580633) (lf 1071972721200316458) (lf 2885787659)) (node (lf 8486285992611741450374) (lf 878300893584719896) (lf 1071984265401319528) (lf 8486285992611741450374)) (node (lf 12550824091) (lf 6715326495137909162008) (lf 12550824091) (lf 12550824091)) (node (lf 729111) (lf 7527172394363048755240) (lf 729111) (lf 729111))) (node (node (lf 7600842271574581174410) (lf 3244303) (lf 8707655911099364409352) (lf 7600842271574581174410)) (node (lf 59926403915789) (lf 878304193193394216) (lf 8560081977201117233194) (lf 59926403915789)) (node (lf 12953575585) (lf 8265060162915189489688) (lf 12953575585) (lf 12953575585)) (node (lf 15101305045) (lf 7822257252446690033710) (lf 15101305045) (lf 15101305045))) (node (node (lf 954846693886673028) (lf 3277107) (lf 7674701295563557027852) (lf 954846693886673028)) (node (lf 8781505959783715651726) (lf 1008911880586788928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 1008908577555300380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 9371900852629469298742) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 10000375941) (lf 7315726417) (lf 950352989795991572) (lf 10000375941)) (node (lf 123705863905425) (lf 3285391) (lf 1044925284241702948) (lf 123705863905425)) (node (lf 16443154597) (lf 7379508356586416799760) (lf 16443154597) (lf 16443154597)) (node (lf 5436465169) (lf 8265042151815214858270) (lf 5436465169) (lf 5436465169))) (node (node (lf 24740957888523) (lf 17114816699) (lf 1071972722542493758) (lf 24740957888523)) (node (lf 10920940892388331913224) (lf 1008889885857701912) (lf 6567833613938326896676) (lf 10920940892388331913224)) (node (lf 35738356244535) (lf 6641602569237720039448) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002143725928598) (lf 7822203208151649861676) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 10035389090457605734408) (lf 3490073) (lf 7674485122781442850828) (lf 10035389090457605734408)) (node (lf 130304007577741) (lf 1144021519279570988) (lf 8781451916583824146480) (lf 130304007577741)) (node (lf 97926681079912863791333380) (lf 954849988058529820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 7084369478396991160372) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10671546515) (lf 3473723) (lf 1071944681774759950) (lf 10671546515)) (node (lf 4362477613) (lf 1008919579315667022) (lf 4362477613) (lf 4362477613)) (node (lf 59928551710789) (lf 1144026463994478620) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047028777) (lf 8265096210403906191418) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 11208417415) (lf 2007157) (lf 122607493185586) (lf 11208417415)) (node (lf 1466531) (lf 3416479) (lf 882798996190953514) (lf 1466531)) (node (lf 12819292311) (lf 7600923328666862616592) (lf 12819292311) (lf 12819292311)) (node (lf 123709085556937) (lf 7379472340983537303592) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 774698310208405636) (lf 1148555360443678942) (lf 8707493781512778776584) (lf 774698310208405636)) (node (lf 128104984289417) (lf 107215269134364) (lf 8707800041680603316260) (lf 128104984289417)) (node (lf 34638307647519) (lf 6862999526919656341528) (lf 34638307647519) (lf 34638307647519)) (node (lf 14564270233) (lf 7822257251347178405932) (lf 14564270233) (lf 14564270233))) (node (node (lf 114910844559501) (lf 3260709) (lf 936836692819181580) (lf 114910844559501)) (node (lf 61026049810471) (lf 1008905283517022260) (lf 9002866889763781591090) (lf 61026049810471)) (node (lf 6912811079) (lf 810743593928343580) (lf 6912811079) (lf 6912811079)) (node (lf 1990885) (lf 7527172400960118521908) (lf 1990885) (lf 1990885))) (node (node (lf 88520954912905) (lf 3375433) (lf 882793497827508244) (lf 88520954912905)) (node (lf 864788446912544912) (lf 774698303697944592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871749) (lf 6715389548831227346974) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 9371900858127027437632) (lf 15906726059) (lf 15906726059))))) (node (node (node (node (lf 1138821) (lf 8523735119) (lf 950352988990685192) (lf 1138821)) (node (lf 1279072873654468628) (lf 3391829) (lf 7010555462912068419604) (lf 1279072873654468628)) (node (lf 6863008549520194945170) (lf 7526983229984559317008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100948774286038799349235726) (lf 7084360459103108497438) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 110510650499205) (lf 2023667) (lf 1071972720797663268) (lf 110510650499205)) (node (lf 30239724216359) (lf 878304191582781456) (lf 936853186835775550) (lf 30239724216359)) (node (lf 34638576115755) (lf 819738698689249304) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974726248130400632852) (lf 8264961092519480180776) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 87420906365063) (lf 3514795) (lf 7674584199774221926408) (lf 87420906365063)) (node (lf 8633913990596238000266) (lf 878307491057238046) (lf 7231979452087373643814) (lf 8633913990596238000266)) (node (lf 140200551768223) (lf 9371783742546483036184) (lf 140200551768223) (lf 140200551768223)) (node (lf 1728667) (lf 6862999539014284247086) (lf 1728667) (lf 1728667))) (node (node (lf 29139004497941) (lf 3391789) (lf 8560054939110678544396) (lf 29139004497941)) (node (lf 96218744414351) (lf 1008913531397734458) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614661) (lf 864791188308672540) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 7600923349557583544374) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 2483101701) (lf 9372022478413690945710) (lf 1062965519932293132) (lf 2483101701)) (node (lf 105014032031887) (lf 3473761) (lf 8781587009179482718228) (lf 105014032031887)) (node (lf 16443154611) (lf 7084324422609508073488) (lf 16443154611) (lf 16443154611)) (node (lf 8781650092566125265038) (lf 7527109338470707314718) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 10403029131) (lf 135256306680024) (lf 950367285326413872) (lf 10403029131)) (node (lf 26940786663461) (lf 864780748853870616) (lf 6272640672762163413028) (lf 26940786663461)) (node (lf 105015911276715) (lf 7526983234382605828120) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 8265060171711282511912) (lf 581655) (lf 581655))) (node (node (lf 9346855575561) (lf 3440913) (lf 7674701293364533772296) (lf 9346855575561)) (node (lf 11879686315) (lf 1008913530189774888) (lf 7010564482205951082538) (lf 11879686315)) (node (lf 1581233) (lf 9371873814539030609944) (lf 1581233) (lf 1581233)) (node (lf 1810645) (lf 7527136368864564609070) (lf 1810645) (lf 1810645))) (node (node (lf 954862087250813060) (lf 3391797) (lf 9003074034455920082956) (lf 954862087250813060)) (node (lf 35737416622125) (lf 1144019869408149568) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663051) (lf 927847081589604380) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 7600923351756606799930) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 13221666949) (lf 7315529777) (lf 1004407180440879124) (lf 13221666949)) (node (lf 1008894837821472912) (lf 3457393) (lf 765703206855852070) (lf 1008894837821472912)) (node (lf 34638307680295) (lf 8264952072126085890064) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750395921) (lf 9371864810638310735902) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 42334217707533) (lf 2056429) (lf 1062965524495695952) (lf 42334217707533)) (node (lf 128104984289447) (lf 89620801110044) (lf 8560081973902582349860) (lf 128104984289447)) (node (lf 35738356211759) (lf 7600833261072361553944) (lf 35738356211759) (lf 35738356211759)) (node (lf 5973385241) (lf 7084360466799689891884) (lf 5973385241) (lf 5973385241))) (node (node (lf 114908697059469) (lf 3440925) (lf 6567707499954620760076) (lf 114908697059469)) (node (lf 15906218125) (lf 878307492130979886) (lf 8707718983484380266544) (lf 15906218125)) (node (lf 125907840344261) (lf 819747494782369820) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714764448) (lf 7084387492795500675124) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 12282159239) (lf 3408193) (lf 7010528438015769264142) (lf 12282159239)) (node (lf 3288670225) (lf 1144037461594194016) (lf 3288670225) (lf 3288670225)) (node (lf 44535388872717) (lf 1008922871206674460) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 7600959383852160712768) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 13745036271623) (lf 13724904574675183108148) (lf 116012436684880) (lf 13745036271623)) (node (lf 55528357437477) (lf 3441023) (lf 1071950180540858410) (lf 55528357437477)) (node (lf 105015642742935) (lf 7527172381168909221904) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322191048) (lf 9371720700947792756776) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 918828891648401540) (lf 9408965512754617893054) (lf 6493920521460625080328) (lf 918828891648401540)) (node (lf 32438747504683) (lf 112163272884252) (lf 9003074047650059616292) (lf 32438747504683)) (node (lf 140200686117051) (lf 7600869289869380583448) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007709) (lf 7527136367765052981292) (lf 1007709) (lf 1007709))) (node (node (lf 114910844690577) (lf 3211559) (lf 6125057699778824273932) (lf 114910844690577)) (node (lf 61027123585063) (lf 878304194132918326) (lf 8707908135768241799218) (lf 61027123585063)) (node (lf 13490512007) (lf 900815587817930780) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 7822338320538517733428) (lf 1990887) (lf 1990887))) (node (node (lf 10805780617) (lf 3490121) (lf 1071944682177413140) (lf 10805780617)) (node (lf 32439284441139) (lf 837748699420655632) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724033677) (lf 7600833264370896437278) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 8265060189303468556360) (lf 16846250155) (lf 16846250155))))) (node (node (node (node (lf 1138823) (lf 140203773485263) (lf 1071972718918615048) (lf 1138823)) (node (lf 1302559) (lf 3539285) (lf 8707655917696434176020) (lf 1302559)) (node (lf 8929061901273685835922) (lf 6346436645261274316816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967755) (lf 8264952079822667284510) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 110512261243017) (lf 17114783987) (lf 950356289807319082) (lf 110512261243017)) (node (lf 88859811120685952419553314) (lf 1008913528579162128) (lf 1098982773421408318) (lf 88859811120685952419553314)) (node (lf 11585104751532957909034) (lf 918817891967795224) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003002018649834406084) (lf 8264979106917989695528) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 113810124972175) (lf 3293449) (lf 6567788562548890320904) (lf 113810124972175)) (node (lf 26941055131661) (lf 954852741804097566) (lf 8560226090190170095654) (lf 26941055131661)) (node (lf 9371810785588751483038) (lf 7822284261949826400280) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9224371956932425629850) (lf 9371756733043346669614) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 46732801187861) (lf 3408175) (lf 7231916387398939181068) (lf 46732801187861)) (node (lf 131403384971407) (lf 900827140743299136) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035269) (lf 954863182198259740) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 8265042165009354391606) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 4630618117) (lf 7449976881) (lf 122606285078542) (lf 4630618117)) (node (lf 8191210140627843104910) (lf 3228003) (lf 9003074038853966594068) (lf 8191210140627843104910)) (node (lf 134702322573477) (lf 6862972500923845558288) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412365) (lf 9371783745845017919518) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 11476787339) (lf 8255332411) (lf 1044957720908464176) (lf 11476787339)) (node (lf 57727649128487) (lf 918841536568459288) (lf 8560036937906308562980) (lf 57727649128487)) (node (lf 1581243) (lf 9371657641756916432920) (lf 1581243) (lf 1581243)) (node (lf 1777863) (lf 9371954888128416448552) (lf 1777863) (lf 1777863))) (node (node (lf 44531361898505) (lf 3391763) (lf 8560172030501967134728) (lf 44531361898505)) (node (lf 11611234445) (lf 878300894926897196) (lf 8781587021274110623786) (lf 11611234445)) (node (lf 565315) (lf 756691601501437980) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 9371810776238875213870) (lf 1040479) (lf 1040479))) (node (node (lf 1677910023) (lf 3359031) (lf 7010429358823966933006) (lf 1677910023)) (node (lf 26941189333009) (lf 954873083104755784) (lf 26941189333009) (lf 26941189333009)) (node (lf 99740291179273090748661770) (lf 918844280247222300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 7600959380553625829434) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 2617319431) (lf 663601) (lf 122606553661476) (lf 2617319431)) (node (lf 1008911880453030032) (lf 3228021) (lf 882796797167697958) (lf 1008911880453030032)) (node (lf 11437512784544503578662) (lf 8264961079325340647440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5436416017) (lf 8265096195010743402526) (lf 5436416017) (lf 5436416017))) (node (node (lf 81000834017446539126980612) (lf 137455329968348) (lf 1099008065611399276) (lf 81000834017446539126980612)) (node (lf 11879653541) (lf 107213926793244) (lf 7010564478907416199204) (lf 11879653541)) (node (lf 69823350956079) (lf 6715398552731947221016) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272277) (lf 8264952087519248678956) (lf 15101272277) (lf 15101272277))) (node (node (lf 97317584773263) (lf 3359007) (lf 8781316788803793485836) (lf 97317584773263)) (node (lf 34637904994347) (lf 1008901984982138926) (lf 8707746005082144538672) (lf 34637904994347)) (node (lf 117111747289221) (lf 1008898681950502940) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 8264979113515059462196) (lf 876645) (lf 876645))) (node (node (lf 10330573011789929414664) (lf 3522881) (lf 7674647253467540111374) (lf 10330573011789929414664)) (node (lf 97318524526737) (lf 6641512492847125954576) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344237589254090412032012) (lf 6420223629252828135454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 7600977398250670227520) (lf 1925227) (lf 1925227)))) (node (node (node (lf 40134926016521) (lf 16443662549) (lf 129757338665068) (lf 40134926016521)) (node (lf 88255274414894044227608610) (lf 3244417) (lf 882802294725836848) (lf 88255274414894044227608610)) (node (lf 1581239) (lf 9371846788543219826704) (lf 1581239) (lf 1581239)) (node (lf 1008921229322158224) (lf 7084333443002902364200) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 25840603766799) (lf 794689) (lf 8781316786604770230280) (lf 25840603766799)) (node (lf 58827831894059) (lf 116561319460892) (lf 6567833615037838524454) (lf 58827831894059)) (node (lf 106115691307167) (lf 6863008534118911098904) (lf 106115691307167) (lf 106115691307167)) (node (lf 614427) (lf 9371810775139363586092) (lf 614427) (lf 614427))) (node (node (lf 7674638256168252850316) (lf 3326247) (lf 7010501415318493364236) (lf 7674638256168252850316)) (node (lf 91277957943850287122137102) (lf 954863187500105782) (lf 9003056057440805912656) (lf 91277957943850287122137102)) (node (lf 8486430125394151096454) (lf 1008901980485435420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 8265069185507607035956) (lf 1925315) (lf 1925315))) (node (node (lf 2080612379) (lf 3391821) (lf 6567779561946705330196) (lf 2080612379)) (node (lf 32439284424723) (lf 927820693310242832) (lf 32439284424723) (lf 32439284424723)) (node (lf 121509793800333) (lf 6641611579735509680158) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 9371954905720602493000) (lf 7315693645) (lf 7315693645)))))))
set_option maxRecDepth 524288 in
private def p38623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c45688030b9a15942d1846903d2124aa33d1210512445c4b5803d0f2e518c9c248af88420a2488b8261115e451ca3393850eba0a7c22a8457226609bc43384c30831519e144911728c70aeca30c8b12281515e37086ce915f0a2488b879b270a0adc1a6912a88eb25ac1449117007a406480d826b28ae45043e19461226611d42109463270a0ad4a33913d28d6450c4579147085243ec23382b1270e01bc038946f90d251b645a86ce915f0ad4433879f0fba22bc2d68545272951ae29f8289222e25ac01e9385056a291c4f187e30bb650942a791470b021e843ee5467a8ce517aa34c0570d3a06d2a33c7a308421f0c1358289222e406480d842921f6119c158938700de21a4a32c5a30fb9518e14491170f2e1e6c3ce9143228e44f44338543272911d63e1826b0512445c130901920360a1413e87890f361e7415a9147227a1f7445485a308ea01bc1585461a8ae45044b58289222e00f41309461050a1e6ca2f5461a8ae45041449117084a517e4589146a8af09ac4b58923015e0a2488b803d04c21e449c28285056a0b14895834d0a6e450c41c91450f8e0e341f882ad026a119c06f91330b9a176ca2b913ca8bb01c4158545b88ce09ac43388ab083600840c682b128b31f2436754578512445c211842521f6451c532c0572795245648a8a64801f0c140078768841b083c106802ea8ab09944ba898905420024182492594da2492a29c855228550369f891408513503414454518fca4512481c9030025513e1cb806b062a1dd4159544d920e004a1cdc26306b60a7c150845700c244dc1cd90f2a8971fdc38f544980a224161348904a88f237446b80baa88b150c2b4c6010ad1154e29f87990d22154a885c53922154fb61348055089a0a4a482c443052517f637086a28bdf17f42f7871e851309a49f6831b120a4fb4144912b0f56450c19690eb2887110ca17544194d626a24a8c1e5123324644a84a639222298aa1fc9ad14ce2632a1ec5430ad150ee03886cea8731ef43ee54378a7e154ca1ac87913d2508e5278a60a7db110c144912b28461e943d593eca85f09a402883510515508ea119147284e44f43cc853f04d20a34148833b06a20d4c0188055224a50bc875914321f6099405787e30bb61a441828553131229ac4f1543380d60abaa18c7af04d250c2a11c7af04d2508ca18c44b0519508e1a99422a85f4494144912b27ba0d84a17806b21e550be8928289225609a41ad93dd06c60abc3e39144a7db4fb48a053f384d24fca9f5c26927d550b648a8a4ca85729ac4ba5429a8060c1aa13c26900b21ec414854258f26176c40154238512450c42a912aa84323648a1490b921625e2a0fc8d9228d50760f8910aa83718b438f54198a8a01b431787c50afd505e2569124a82b1f8c181541390b645023f5c7eb0fdb1fb438f541190a245024a2c4ad1289503e13487af10ce0a4c00c841aa81b0b9c8a0828910b644aa144c3450511502e4bb940994da262a43bc877135229ac52e490d921a26baa03c54300b21ec42b254058a8601643d88566928b1fbc18b491192222512a01ca6b131150064bb8a6d1355183e0b5910a8c13183c3848608a7ff28bc49449e7924e299c4f34a4990ce1072144c2df04d24fec89e93ff05122416221828c8513015487d805121d600c400c80170a7e09a43b6876f0f121e943d587af051245048a191470bb61a442a989e313ce2414485897514762924a0091250fc60c9c4015401862a0d6c1c383850702451487991210fc21ed403082630ed20a944328455083644ca9ffc2df27fb09a4221828aa7f709a402c87b1051d4fe6533896ca7ef1e5c0208284a7eb1fe40628316a7e71ebc433841d00320a4a9f8c84522894fbe4858a3f0ed14fb64289142a7d7105c20c80190ede0a4a9f4c26500c20db415053e792664526539895ea27f1ea446f41318d76258c5348a22825f04bc00f813098f331e432f865127cd31e689f93e70c8231e289fc6590c9e3fca876d13f2292176c87653e79902191c63b53e580be1edc15053e3818a1c7a9f0c6b703c54f7e52c89f4a7bb4484895835d22494f6e3a186870dbe1b3a88cc2bf056e44629ecc7430dd21d5a9ebc7430cca170431953d58e8a18da9e9d2d90baa4b522d1c5a30b321b3a476c8ed10654f463f8882ca79f234c4688786a79b4e7c12185b5841200ba2d7c5b50d7e16ba9e5c5430d3a1eb42b447f18fe61fc438f53c994de285a9e3c72b0d2a08549e2ca1914d2255a9e1c727042a1d349e0c95514de28ca9dfc5b90bbd4ef692582df24fd4eee8b082df22cd284644d8897118e1e1a474c7470d9e23a438f4917922e28429dcc2511a8d4ede37387430cd24ec43848752a76b1ef441753b38e8a15cc2e086630c6518de2b98636a76315cc3a186690c654ebe46788f2a75b1d0c33787310ea54eae686850b19c120d63fa8318906720d43ba8832a753257c5398946a74f229428f4a7b92ce28e453d53a5840612829d1c7f90e3d4e8625980c3062d4e7e0e7820704854e761d282b2a73720144058786a7330f6432c80d502954e5e3a081ff0de54e56403880d0f0d4e4e105823ca723133c9c7c3f708c14e361fb842c8de713649c546a98d061aa43798696a717070c1115389a28a450c41f912a817702dc05d871ea70f062c20d538584c20a029c1c04f01e1) (ReplayFast.packedGroup 6 0x50448a18289222e105424a800f04de09843f19415060e0d6c1b880b1226e43cc298815507dd51ce2578414a853500c4b55411882a50a42579410a7e309bc21b886708350dc61b8836b27e243cc0359120a853232420a5411881a105424a800f04de0a2488b82612032406ca0885cd0bde180c89e90eb008a02aca378431095a129429b834d083644943bb877d10d2237438f88f12826170409a882d01be451449187e5285127ae51789eaa8df0a2488b8323282d02ae05580af015a449487983390fde51ae1c28314a823003c1a69410a8b750ac4b554538a620b4c1c483eca8270a2488b826107e60fbc15a82ed06b645041808791131a4fe41405411881a09bc218841b281b1dbc3be8812881b105414491172032406c0128019031e103418d84ad09624494191832521d6450c07a86038be6180c38f440d8512445c0c590fb008210542068021092a003c13782612032406c48484ad094a449489b93f1281210a48a388d9228650544c68a6712da0a0415a88b111664504a2d82bb22415026144911704c20a144b58a6b13125054181830122861f94058834d228a43cc1c98ec0a7e30d6c1b5912105a60aaa530c2d3056110561449117086209bc9f8841910ce451c20b818b21f610a45308414a7e32984218800f0512445c130846508ce44dc890853709960d2c19b834d21d644948a1836b0fc602bc23a940306094f762f8871e8fa31edc3e84a61801e10c4523c31b0a6e132a51dc7e310051f86298838f07e112de29883f0882b218c144911704c21e6c020828512de103e5278a6110e90d8e29f86910aa1003e8958289222e003c15b9121056a119c13782c522821f0c158806f00e2008480c901b28de5022007d12b04de0a2488b8261096e119c3f08495148e0d6c9ee9125063a103c9f882b105b610c448484b122820d8c3c18863082a219c8a3940d12d629ac4c48a3b1cf2003c0589145074a43caa06c289222e098480c901b04fe0a042148031008a00f487d802f227a43ac05d869b03690d8e1449117063a0d6c1378261270e0d8c87d914500820e9414090f312d602c4535898906014fc614491170eee1f1c3e1914522821e441b1440f892a406480d8015004201c4037806b281a43cc4348867081e1b3c9f89146a7bb44ac25b8a47073221248a24a4788ce09bc523940d27b90d8e1378289222e098418e83630fca0c0c4c68a6712da09fc140842100824e1c87d540d88ce09bc01094098862106a523c46704de1ddc52382aca7e30a2488b879b04c20d8418e80b106022634533896d04fe10a487d81f503594f7615582b305b61f1ca0647e1896e119c13793f127ba00843f053f1a25612dc3e387c328194f7689584b708ce09bc1588a4785b6504a007c7e50f6a003a4a2c39927e11f862188416896f44ac13791210fc20d6c1b393dd06d20d948799145226e02fc3fa84b706311f86890912b04de0a2488b82612032406c3f08a6b12d610c44a28909050200c40008003008a010401e913d21f643ac2a1818b035a06d40fa81e903e21a6c523876f10d621a405d86cf005e15dc03685650be21c7c2578211082e11941204a47831609bc144911704c24e1c20e8455092a12b414e912512ee502418049098512242488b494584de0a2488b831b06520c7419590eb224a450c05c89448ad31e9c144911700620114020803d227a43ec87585430d3a15a23f0d1212256291c21887e0948f26244ba826f0512445c1308455148e0a743b187b9001201848a290f328220c1489287f5073e02fc2568318a82309bc144911706360ca418e90eb224a02e4256839f06211f86890912b04de0a2488b87e1082e51ac1449117092a0984a0b8e87931225d418183010ec6002415047e193124484895826f0512445c1308025003200b40c7818d031643ec02087e11d0e10643b7877d10c621a443391470f3610a4141896f149e2984a389453062e0d048a188792032406c3478691227a159c2d19410a8a70a2488b8261085226244ba912b224a515418183050f72002405780b1228a0a7487590f328e60d5ca295473a0363b041d39137099e139476b94731bd951c6144911706360c7418b91249d0f0a2488b8e8728d70c74a0b4e87892a0a2488b82610606505a3f0c289222e26244ba9121225609843b1829f0542002403090f30fc21254a0b8e7984c20c7418047e18fbe0a2488b818b21f606340c78025225609bc80d84190eee21ac4348867228e10a43f0914328e20bcc73c8e8728d644943f29145074e44dc26784e51d123784a39c53904791f863ef87e30fc20c6489254718512445c21487df2032406ca388319224a1f948a288310c5e51b2a38c289222e09843ef901b28d644943f2831d228a0c041d39137099e139427394710a7223c411e8e20a8e323c47b6546b86820c5a3f0c7e30fc244941cf9144948f0a2488b826108aa119c89082b7053d11d60578289222e00f489b826112d611d418283010ebe1f8c24a8497270a0a148a19133056a10841a6826f22560b1415b914122421f0c23382b10042105a23ac96b0512445c01e826108ea0a14484c79b115f1e44a30914688eb11d4890898b121225dc523896b05ea0a2488b803d019244dc80c901b084222bc8a183590fc61e5c9c282b50576450429b9467228e10942149425226643ec89e85430f46)) (q (ReplayFast.packedGroup 6 0x45143dc829f12ea29ac4b580ab21d61d8c8a187970656000a055c289222e0adc007913304c20ca401e827d050210944574007800a44ac144911722420adc0079133000244dc22b8497224a12541ad826101f201841d8829d0fea25d44bb8a6b14da25ac483800704fa0ff400890eb007a02b414087610025004613680b9067e0c5a003c26d0512445c1949471017243aa002c001226e0d6c00791330512445c13080f7228e10943cd8865000e125424b9125070a0e041c390f32242451403084570f720a944ba897714d629b44b589ab080e00140c1828521f611145234007801e44cc07b914710ca0a2488b879b084a0d6c1309019203609fc8928007224209ac1c6838b04ee451487980b10612263453389ad147e1014204845500221da43d987b514c24504038806f115a51b2003c27f224a003c89980f7228e21941449117084a000489b835b04c2115c20289af149e25ec4c780ab21e60e4c8a287e50f72001a055c0b100c202ac184427f801e44cc07b914710ca0a2488b8425000244dc1ad8261070a0e041c390f32242451422b80610f721014a0082a484ef0e041c69451224903de07b8277228a0e343f6912084ef1ed4a3040f791b2450c13b80f7228909de000913706b6003c8998289222e09841c3838d0726449489090f304ea115c030898d12160a9213ac261092e0c94a0a40f791b220ec8a1400982aa03ba003c2a500120c22000c35b0512445c130800101ee4494003831b063a0c9419182772256450c8758389071e0e4489090f3228a0aec05887e50f72450413a8309131a299c51f88b1001e44cc144911704c2451c13f88650ed109d6144911701ee4494003832522860c748958001071244841c891450f721f941c790f30162018419190eb04ee09d418d835b001e44cc13088d9228e219413f87691486274c4bf8913054a0ffc009427fa032406c29f913d0c02014c1b840f780020a2488b8383072a44ac15b9120800f0004144911704c2001c533898d01ee44ac15b912107460e8430740078002003c8998289222e25b451f890904fe0e241c89121228a0aec3f287b92282517c130842510ca001c142427f921225b40008289222e44ac15b82c5224245041d19389001e44cc144911704c2406480d88b1228e10941428045008200f489e90fb21d618041ab840c8003003c8998289222e0984000912107120e541d183a1225644948a290f3063a0dcc4c68a6712da09fa001c00f22660a2488b827d084a451c13082810ad24e22000c35b001e44cc144911704c20e6c892847522861e5c3f18325086a10948a3892907ee0004533898d060a000c004828128b60a72000c26112da25e41408001053924a61449117064a1e5c13094151d0e26345358a6712d625e4140800105421fb63db946088eb003c8998289222e24a43f6843587364494144911704fa11d44b590f314d60e9c21a914492530e6c892800f22660a2488b8261063a44ac1c7839121e645143f287b927d225d44bb8a6b14da25ac51e892911b2451c3cd88650506001e00387689253003c8998289222e1fb6212941e8737003c8998289222e09b41c1839d225645143dc839b12ea29ac4b587ed06520cac8759143094e1d8a3f6c00f22660a2488b827f84fa10948a388d9271109f6144911704c209f413f8031008a010401e87970f3644f487d90eb2286451c30093ca8ec71fbc05c8343062d1d7e3e3882e81ef0e44a288289222e09841ad838f060a02c487940f381e6005c07b475d8dda1b3a21ac7e50869183e8a290f306e71f941b980b1060912c61c587c305ae50ca23ac06106da098425882a10eba1d8c13f942908e912c6130897512ee29ac536896b131609fc3af847581620db4182443586de1ee4a2a44158e5e1a8a205c071055d0c1e05f946a86030bb41f840ab8ec60a92007c30708ce44842329137082a1044235846908161254007826f0512445c13090192036242425684b1095e44941b584350156450c3f19415131a264c53389d312da293418090eb069611d4307804f01ea06d439b80ba8c1f0a2488b826121f601049fb84290502518c8a344758b9a200a180c289222e098489b912106d650544c989d3149a26445178929131a299c4b6898914d61f8c29b9019203600f4057847528120a04a3382bb228e4504214942521f644f4a09854300ae168c3d181350aca173406f40ab8a6e0a2488b82612032406c1a6860f282243ac01e80ab060226344c88a67145e25b44948281057645043cf9413026a037c2e6881311ba1fb2a08c6030819183e144911721f6236402091470852502221ac415095a449400784af09620a2488b901920360c6ca37832521d6450c30194470c1e03ca206c04f06e3511c07a4307882a0a2488b941122860c1c1929416860f50448a18289222e10349f891470f36105424a800f04de098421a90eb007a10c425684a50a6e449489b87e3015e0dc41839409131a10a453390fb12da0a0415a941d092510d6007834b081a10541378289222e406480d947300620114020913d21f610d49c3886b086a12bc0da873728eb1c7c05d9476a8e710349f8914704de0a2488b9019203651cca3a84210852106c87d886b009e06d40d681f50e6e1c7c05d869f28ef17c407a54758512445c20693f1228e1e6c20a8261050a505c4b58a6b1312) (q (ReplayFast.packedGroup 6 0x257a8a0c6db0e7608145238222a26f013c0d6802501e943ce34588cb10d940662978e6d090e123c7338197198139e608f86329ce71a1c39a86a29ccb1a1c3514b2b8aaa1a7a594d28724d20dbc92c4a438d0e1a7a297c8c31cca2cac594852f113239e445b8d55148637748798e730d0e1d1c47787bd226e21b480c88210f0e1e8c39b869ea03339945958b290a5e226473c88b71aaa290c6ee90f31ce640642928519227b11ec26551378a4a44ae21884ca9ccb2cac594852f113239e445b8d55148637748798e73203213340ff87410a1214347348e650de644964af8a7313aa0f1429451218fd202aa879d0f30e5607fc1cc82171cd225542428a6f19822524885c1bd0dae0782879c199033e33042458e66a037062c20b50198d0e1d1c47888f50e16233446587bd0d3e1e8c3c34e878406085a73cc8990e8e1b4437886e30dd233047398e750e461cec46188f1099a35540cc8a4d1bba14542878e691cd639c60e082031cdf078460fc21714c310144a44a4d83fe06f41c18222948f4ea40f040a9837a1d82053c0a7002a02a2521c8990e8e14bc47f8e7511861ba4307873311e223bc45b823111be145c3de87e90f3e20c49db87dc947f1ef451ec79f0fb9286641088270f0d26be0cc85698d0615a24b3c2050e82133427e8e6927160fdc4b393a5147227424d6c89913531d1c4d449ab9132140e3a385031353230c478499394e628c24c5c95f044525163a1894493130824088823a8f6b1b5c34187b492ff1ecc34b497b8d061b5c0de819b03c2251c4a48a7314de257c50b82230df21a5a4bcc7ef062925d65398a7092db04dc10a494f8a0e07549c9492f855211e2297c52f125d2516371872f0ead24be4418e72920f142413f47658e86183a3b0c74109a60814111452f90de14bc3b287611cea241c6ee824d0c1d241e6aa89070e561a0c0ff84750d2e1b5c66082510c1d24a62ca890b942e29bc4f847619aaa1cac341886f0da6242c3b08696921714bc6aa872b143229a44ab8907042e080c25f8e6a92130fdc25049078332123c66047659aaa1cac341886f0e921d0c6ee8e7503fe1b4c3b285688f9329a450c47658ec23552297c52f1cee355473687651bba1d24736852f1cee35544838e6909b61f22483cd550a5e39dc73687651bba22bc28381d5272635542978e770eca3774437888511b6241c733476589c21d92483c19f0e561a0c47e8e750dd21d4c123824b1982307c36b8697142e28645378a691292255c0f3821d00fa0354737866f1ce122be44284ca8f931d946ee87c911fa39d23f6ca6f14e91f26374872b0d0621bc44283a11cce091c0cf8cc10dae07043dac69703c21ece50b8a6f12911d9639f872b0d0621bc0ff88851cce067c10b895512ae29bc53489611432088c35786968a5f35543958747113214bc46784f71cda23c428785091bba39a41cc8761833e111c73344f7919e22643a384f711e114be44c87471aaa1cac341886f1cd6080c44288d51cce132c478819f099a140c27e852f1bba39a43a0860f1cea1b4c34b938b142e29bc4b0460f8dd20e822b4c69708eb28645348957042d11ce3de88ee886b21ec4408786881b2774379840b9472259a202ca6f12a90e8639987568737257c53989d4873307fc9cb8383842e0dc64af8a7312a50c0e36d874c8503011414042a58e6a1554350429d8f52159213fc8cf04fb2294478427784d61f24a2e40f784d603dc23986cf0f92102a07bc26b055a001644d945880071df43c0818f0839000600791330512445c130901920360014895800300020c6c18e832b065244948a190eb04da1fbc3b180b9274212d4301800d21f60104211818301ee09dc141896b14d626a42048865283d09de002912b0512445c000832b22861e6ca0f40f7a0364064002912b0512445c000832b22860c74892831b04da1fbc9d0832921d61d8c25a8603058a03da006c04f01e90006001800522560d6c00791330512445c130827f04ee44840009141058a09f44b58a6b131226a41528409001a39e414e42a584fe00148958289222e00048a082c504fa25ac535898904ee4484001835b04c21d94181829d928a4492003ca39129d000613f8003001e44cc144911704c222c48a3879b10ca000422290fb0082060c003400184fe000c002912b000244dc293910b1eae130c76b427f801e44cc1449117084a451c002912b10aa508213bc00522560a2488b82b7001e44cc000913708ae000c1ad826104fa25ac535897513520a740058402800f0a14204944112d5000e0009137001e44cc24b912500060e641cb8005000e05f48958289222e43ac19490f3027209dc15a82c522821f0c13f9388853f4fe4497427fa26e003c8998497224a09b424a901b0fde0d049d08317003e0ac423882431812134c8858c3684ef00148958001226e003c8998497224a000c1cb90f3000e43ac09c8289222e00f4194817d04c209dc14087970f22450c8a0834105b6307a13bc0052256000489b800f2266125c8928003072e43cc00390eb027202b41449117007a0ca41cc914512da299c49380df271221142e687ef068203de8a080ab8f3e204a003c001226e003c8998497224a000c1cc826d092a00143b193888007000489b800f2266125c892826d092a0014895835b0512445c130912108ae0adc00390f3073e) (ReplayFast.packedGroup 6 0x22f427394009cf31d242b9866b1cf14f2e1df829724b130ce37293ca84fb1d2428a827c8c6f1d2431b490781d600ba31bc1270c6d1a8e3418694853b035410c427f8a06232413f821f03fe1a8c3a18733053a30cc30786e9098209543a986750ce623ec1ea8907037a5044266948f1dc23c2c78381970e5a52ee36e8e6ea82306f40ff874104464e2e4af8a73290d241e14e8c330d461d0c47d8cdb120e52f22adc69f1656156c4094ee58e5637de0cc87b498670a74351827f2716140c46494bb0e861ccc307824f07aa30cc37587531bee19a47724df787aa14a43a18c330c7607fc3a088c913aa276c5398a5912be24e49cb822501fe0404a0886651bee523c483850d1d8537de7838df700fe053a619c1ff0e82232461c948f120e1334619840d0a5152ee26684d9291e12147744ee583fe1d04a438a7312be4e5c1128101090a3b92a43c9d50a5151ce20289d6a8233c344838ee4a71723ec14ec6a30e661d0c13f821f0a060a7466a81bd0c1e1ba412a87530cea3bd436e87cf168e52a42fe4b4799aa1d0c3ab875304aa18ec33a866d1dea3be404089ef8ada164a14ec6a30e8609fc0ff87411192140c307824f186e0f5c14e8eff1132523c48388ef099a1434771881527163b1c4b2829701fe268e52c89a306fd0a763a1860f049e30dc39986eb0ea60f5c5a394111dea27bc36a8efb0d0e220c73b869f11be06a42fa829ca82318ec3a093ad0cd23bdc77c8817020216e4a4e8f090c3127be3a1860f049e30dc39986eb0ea60f5c31d81ff00fe1f3c4f78a7312be270c2428ee293df27bc4998593029a053c2b5856d01f2035477c93d71ded3c2650489328d671cb4a3946a384fe07fc35994bb290e33640de94c512be29cc4a3895328221b4436e86d71e0a3c3c34388830e6e2cac784872d0d4553160ff8741272e088c77384e11bde3c4aa08d41103c23c3ca61c19329831b8c73b54bf88f63b82a5ec4c1092552ee13f86b30a06521ca5d84851dcd52ee0ff87410de613644af8a7313aa0f5429445698e5615a2a43c8ff0d6551ae0cf8568968b067c10b49c38e8237d49c58eff099a523a359c6b309823b5a359cefd0e4e09fc5a281ff0e82232428194871dfe1d1c44c948f120e23bc266850d1dc63b1c0e1938b052e257c4b18a7314d2251c4a98a151462270c231845d0d5a1acca5985fd0e9a51ac66a86f1116e0fb43de885f055a4c32a59c427042d243e0098a2f121d4f2e44793caa92b06f40f0541d8d0e1cdca0e518980f607926fbcc3901aa3c2a351c7370d46064c10b4df58e8213cc9c54def8e8e241a604c0c904291b2e3a084ef2715142636581fa84ff232428194950e861ccc13f8df11612183c37484c10ea637b4a598c0907a60fcc47d8dfd1132523c47784cd0a1a142440a85291bd637bc4ea829714e626741bf81031bee19944128df501e60ab406a9188a973101449a54b38c76093c3368675195237dc6f981970ada020436e87cf295f07742c994a9a7be2532a4cc72d2931287651c8a1c9277278449d427f8e6613043a186e90ea618ec307824b048e52a428194af0a0e51e413f80f929660f4c47d8cdb1dc201ec0cb814d296f0774a5accc1126d52ce47d8c38a963251c504ca73141152be26087430c1e091c24954ad8f7a20b2a55c04701dd25e61368978a9531d0c307824719aa140c1258c3700f61ccc37487530c76130476b819709260f5c0ee850728f2079e4a580f914d224dc0a641dd83ce1abc0ee497f90de22144418ed71df6065c341872b0dae25fc0f3548389e2520aa53c733284b1d0c1239424a94b1c0437b8216a9470784a50ccc113b139de3438e76a93f1abc356846296571a1c595549d81aa190c0a542a58d0e0a92a4dca5914ad526606a821ca92f1ce446f546b90de220ca358efaa92b5234a498dfb11fe37c2a49c8c90a1e523aa48c55b0d3d523e3a3889911e117f60f081e50326065c0cc80811dae3bec77a86870e6e223c2fe548da91a3bfc47f8f12a91b23eca434e77910639da980d12926020ae4968548b823a097aa44c6d728214f2e34387372795521e47c8efc934f27844d3548583e2481aa41c29708c5520652c89a2a8ff066410b547d8d0e4f2aa3dca6103c151e63a481d50416090aa3bc203032e085aa39c0d5042951c62e0871ea8df22944d4546b833e1a5a4a7c749129d519e3a19424a8c7189c09740898126022401754618e8e230c45284fd11e1517e102945d88c21284a2cc9c128ab29bc4e554518d06152c34949bf94e626faa12c6eb0ead5086410941e944329cc51086baa83f227c4518786a83b1b9435149df93c2277aa0bca79141f2964507541380fa0792a08c19903c150263a183a0a8030fdc9d253e98e92143c9c953cb83561a8a9d4c11f27654e26345871ea28f1f0c3ee514580fa077a8a1c7a50519406636c865d0e9939de39b86a29ceb04849d944158d0e10524b4c9e112d139b639886730ea939ae53489c29cd30784733ca35198329a44a545039982140c73a8ddd8e8614e430745038a0623e473b4d559136225c3c34cc19cda140c47d8e7694bf1aec4a38a731441259e5338a5e8a5f070427291408a0714bc73684f71cd611fc73484871cce123c66088991aaa40642818ddd0e82139452689a90dee259a4c5c73b040a1d345188a73037a13a44c549939326)))) (q (q (ReplayFast.packedGroup 6 0xc12184c2650611153e29f854e8aa314fc2a8428584c20a1230bc73d0c2d1a5e34186968d271a0c34946998d061a62114c741045108863a08220844f1d0411348e78e7e239a30ec73d0c39186e39e861a8c2b1cf430a46198e7a1862141c261050526f64f089bc944728e4511495b9472256a4fbca3913ed2476533891c944f29b4a2649e594da2792501ca591405266652c89989273296449c498594b2261249eca691279260e5348982937329a44dc493f94de24fa489ca6f122527fe53789fe936f29bc4db499794de265a4fdca7313f506165398184939329cc4e4499d94e626724e9c9d3150128964e98a4493db274c4f64931945e24c248fca2f123d250e5278942920729ac481492d94d624b23b4ca410ed11c0e5158702944728b438149fb944e1c0a49fca290e051aee51286ba927b288c35d45bf93f616fa0c2c93d0309244e49f81848027244c00954eb8f6e0a8e13182a2a9d3070c111c7410445524636d874d8e761d3221bc43710ce0634234841a96571b8439a8b2a8de71d0437954338e6e5242239c74708e539b63a18e6c8c1f1bbc307501b84de406a1d0c7470741154e021855286e709941b9430784da0c1aa07c26b286529261378a48a7e710fc9f953af887e503a9d0c747275d20d61368834852709a4149429184d20a422b0c5430ac1159e2a1856690db1a2c436513384da4e820c8c68d03210a36134828c851f09a4147428b84d20a2a158c26b05610ace13582b2862309b418847598e861d623abc7430ead1d563a187548ea71d0c3a942af84d60aba156c26b05590aae13582aa8d4f1a1c35346a18d0e1a82352c6870d49172e2a385ca8ac7150c2b145658a861592319c7450c651d6e3a1875a8aff15142bf431984da0c62189c26d06250c5e1368316862b09b418a46358e8a18d2318c7450c6118e63a2863891ef1d1c47b48ef8e8e23ba479c74711e5445e1449116801f003c899441d84de107220fc26f083d106e137841a882f09bc20b441984de10629c3c26f270d09063a4824084771d2411d53938e924e4a11ec749047908fe3a4823e91e31d1c47848f58e8e23d2a3cc50728f143ce44f90f28ec709b43b144b184d612c29fac26d27e94eb637393aca73f1d249cf54e783aa1444121c749048539de73b81e0a9cb15d436754e384421bfc30b54e18ae619ac2d954df83820c0e36d873b03ca399c18154dd8b82182a8a0c1bd2281536e4c4802ea9af011c05054cd82e6029aa48c68711165242239c8a308e5532e461827ca9931d142b986cea98b1f3c2c954afa8aa25824c4c749131143162a485ac9e0b1a448624e7783823b8a50bc56d295d281650b8a6f12920772485ca3914091636485858c94af044408b802e929707249f4440d983e077213fc50304fe5314a64840d0dc61ba43768f04881b1034461948f11321d1c4778815099a165413f850307aa14a44ed8a5914ae252c39987530c7622bc4af4cd38ce609524afc8b711be1f344aac7fd10c1252e2818595081a5314461948f099a09fca6483d50e8e252c29489d714de25544ea8a7312be080c66c9143227a37ec787827d1cee30d622284929297334c77894cb0e661d4c29489d914d2252c61a51438e8206f4111513d8e5606647434b4784d2450a206c59504fe140c206913d0dc61ba43768b471e0944f62ca840d0a0609fca6b88ff11f6336c78983d5299a14a4267913d1dd153662ce80a6a99b1ccc3a18753281227544ec8a7314d2257c4a594d91dc211ec77493971bfa092c61c807b13ea53340ee54d993b229a44a589d714de25540cb947703ba1cb403d8f0b0ce630e261ac1dd00f6020461a86751dd910362ca827f2992535c101850329b23c4c1ea94a71bfa1d0426984850a52103477454d991f61652a6bc8fb1de5535646388c50f0d53360c994cca99323fc2ca49f394d227ca34ac68303323a1c9e286949e0b3c147788f0f14e233625a3cb472991534e73381dc968f23f45a354d1890a1462a67c787086a225c45b54cd9cee3c42a65c193033239dc77754c991fa3bcaa63ce87226351cc294495d93c225725a3ccdb1e0e3c44538c08113eb1cac0cc869f83ba2984743460f8392091404d81fa8bfb111426545958a06531466a94c71dfa1d0c39986e90ea618ec2ca93ad0cea19a477b80f3186e0fcc77c872d01aa16e403d83d7029e43a449a85a914de468c4ff884d0bc51656a638efd0e861ba439994c519aa140c77a80810b2a230c44c88ef12fe237c51f88b68b2b140c77a87cf298a335404094c71dfa1ba439987430ea609fc7758eff0b2a1cac3968efb1dee1a1c44186730cca1a7c61b83f3014e3be42fa83d7102e237c89888c7295a44b22caccd501021d0c30786e90b2a3b8c23d8ed728ee065c2e8c957198207722cac8bd0e7e1f3c66a80810dba1ccc3a187530c76080c2738893038217f44a3894b129a29cc5348a59144e29c449b89f511ce2d1c2c985951092205c12586b11df230dc3818665029e174477b54c78a0609fc77594c511f23bfc4618cd50406531c77a94c9227a3b8aa64c6db0e4e1cec0e085fd128e252c5398a6912be28d44e183031be2195432586611dee3be49d48c36a98f1b6c393873b0102196c3e78303146a29a44f9894b0b261adc2fe54c584fe52f624584ca939742e498282770d9d1fb63f689caa823) (ReplayFast.packedGroup 6 0x3baab7c5730c6155b69cd956ba9aa237aab4c6fd0bc5559e0ff8216aacb16e44fd556380a6158aab0c7ad0acd557e0808224aabb15b46f8555b823600baaacc5670f52182a092c123024a00ba4f0c06b13c1555e4c9874caaab230caa9c89911dd55463fe88deaa9f104c436554d845a1c7a3ecc7d90f0d552e4618899105623baa9bc7b1287954ce5078a36a79b1a5c9e48a330e9942ee35b86169acf18fc6f845959ace09fc24885949dfb139410294e89df71bfc1104ef7902e186a413c5490d4516be4138821086916562ca87650b5d3bd6202821499ab1cc49ec4c378d9218e22d7d3cd1df61cdc66a8d670b5e30dc77e8661138628d451986db11061b8c85d8a430a9254cc77b8b2b1dea01f4a9b553381aa54caa9cc51504794f3677e85af186e19849e649298a961ca449486a2aa6f27cc6609524aa6b13b48a1552790de1a5aa71c0530ac929be0de810103be33045374ef9a9ee1a5a775c6e70ead3b8e43786929d8f1c643064e7781f2090a540c5e312ff280c4ac45958b2a3bdca9a95270ea21d3c31d85af186e3354a9b8d6701aa25fc77d8eeb1106290c2a495331292282c54086ab0dba3bd43348ef90b723b1c30a4a5f8fb61f642b2497f8b5e30dc2ca8ef71ace03543968cd5033225fc4ab821c92ff335436b8e768b2b54d4a9387510e9e16544bf8efb1106290c2fa88df11921224265497f99aa549c6b394e32a6a19bc77a86651df215b439e86dd0b5e30dc03e868312fe224444e8ee30382297a4bfd5271ace3354a7195350cde3bd43328ef90ada1b742d78c3700fa1d4431d8a8112fe253445b93df2a71552603180a2aa8f143caa15545804206b2aa1c8cf11e1550647888ef099a205411386192a7f283c4b2553d83361ed2a9dd4d50e3d54e63e68592aa6f16bc12a5535aa4e547e399951eaa671cb420289ff042a54c637f85deaa5f013c077552d8b861e1a52fca5f03bd54ae1058242aa5300940d64a6f92c6283453755278b5e097aa92c6e32982220c0c98a4303be152435b858e8c5b1fc431685caaa4715cc319552183820792a8dc56d0c2d53b62e1871e8b5f548477b951b0b5e165432886411dea3be4373809d29d907460eb81d0aa43546c39885af0c76547e3748752aa3b235c38f551b9dfa16bc2ca865b0c963bd477c9519813a1bb4a76c7db29c1538e0cc8efb0e6a42ea9f2c54b0d46177477fca0314353b1e40b881b1dfe3b1c76bc51713591636394854b0b1a1a8a2d7d4e31dae19cc77b86750b5e165466a93e50dd23bd436e87570e5e359ca0a8efaa9a7073c0174ed79dfa3b5c66a86db29c6534ca4887210e463bec37194910e4a3bdc4418a430bea23e4a7688dea3df152c8f75517818e00ba76bccd50b2a3b5c6b355158f5a1592a89c0f902f554462e08630a9c716bca8694e2aa1f206c30d550d8dd21d6aa85c6ff0c2d538ea718efcaa13073c0c855078fe220c2a82c3f72519540e46188f2a82b1cb40cc9414aa03243c3b454ff914a23c2a7ec6e70ea553ee3d18564a9f320e430a54f78f66077a4a0c903128153d63fa8316a9e701643d88292a9e31c6446f5437918623ba6f8c5b90c29270e39394908b5f359c66a85af286e538c77e824b0cea37c477a86dd138553be5048614938707fc2ca848315023b8c4a39149138637d4a76c8c31dfd538e6b3943719aa1c9c36d949129a728d473bccc11503165466a84831ced16be66a85af1dfa1b6c54045afa23216ba540ccd50b2a4f945404e6980ae1592540cd670b5e33545409491286e39a2a41ccc103c150de2ca8cd51daf065c76b4a818dc61c9c5408efca7c3170431950bb8dc63bae0c98197217639922d7cd6719aa3bec36b872b033250dc2d793e11dee3bac3a68efd049619d46f88ef5037a152c0ef944f8f661a8a9f0c5af286e359c66a8efb03321cac33994831df916bea1b8d6719aa3bec0cc872b0dae1654a278ef70b5e027477a854b0d46286c50f93df12324f842c7544fa89e50dc6b38cd51df606643959483a9a65242a1bcd6719aa3bec0cc872b0dae01d4a1b8ef70b5e3bac3a68efd049619d46f88ef5037a50562a586a3143e2464a444eeb99aa3bec2ca8a351982120ca0a45af9ace33540cc872b0dae16542d786a3142a287c9e4914912ba28cc3a68efd049637c40ff81bd0446088410a80f9019205f41f08ec709de13d42748ee31dfe37bc77545af8a92152c2d78ef4a86f359c66a8efb0b2a50dc3398efd27ca4f1aa35c5eb0e3d50dea1b944f9dfa1ba4a26c7310ea550de9e68efaa82b3b8c9fbc1c129114f3666a8595279a4f960e084831dc54f366b38cd5278f1caca488a3527873304a4445af8fb616ba76bc4891dad4ee63d18560a73b15cc2d551198dc62a022cac5951acd42ee4448ed680d301a4367455d8aba290a80cc7a70f5222dc36485aa95031cbc3a941d183a200ba539c5dd0c2a28244fe49cba176272a537c73d29c5156e343855a94db1fa44094a6b8e5651aa526c741149926be39589ae94d31e64a1b4a678e924f3252cc683278d293e39d93c2948b224ca41498b8db6262a4bdc74112f5290639d901885031e741404a3984da513a517c2bd223128b616093e484cb0994a0a4a2b84c24fda514c247277108963a0822493c309ac9ce440784ce101a204c2670811100e13384028543098c150430584ca)) (q (ReplayFast.packedGroup 6 0x450ab52c7a505d2012c14742dd85ba5a92b5bc0852d6b247c4b856b38eea204ab58c5db1e015a16b4283a8ad5f07c412c56ad8f860ac2b55ce470a963902b48c7470e925a44b55968b2d135a2472556abad221d1c3a48e251f3a5aa62768f8886e70dcc4c693f914555a9e4328183080d5a963e18067056113d63f1830489bf1d2426f96a509ea13ac71956a58e8e1d2472584e91f795a8e3e382acad3f01ac15544df89be5a7ab50cf3902023102b4fc7470e925a7c79984e11c055a7e3a3874909a61354708568f8f865a3ab4ec067055d5a6e3e182aead3304dc02e808294f729ec473545b9d3e23e47504379a8b60de2b4bc6d91fb15a563cd886510e95a463a496912d27138426d84d51c455a463a387492d223e442698e30ad231d1c3a484cf09b238fab47c2af00461e1ab46cd5f11fa3582b45c4f309ce38ca3dcc05f0f715a262728fbcad0f1f1c15744df8e8e1d2426f84dd09a238fab42c7c710590de603083790f715a0e3de87450e8e1fa441647b98f720a82b40c8090f0d59fe05f8834ab531b4cad4567d9d563a9c31f8ea488bf1f1ca07445d88be1ae422e567b817e0e5c18a43078fde0ce418355978fd21f1c3139596acf30e7c18a4921810a27b4490560189fe58025e2cbc7178a00bab00c2492c0111de36688ef11e21f1c1d18477056559de433841a9fe719547f956758c82191c7fb4ff38c96196c7f956518dc61cdc4418a42aa771ce4a9d557f902a18e22d2c5a50f4601342b353378daa55fa97dc79f0f4e22da049c6e5012606a40fd52afa5624a1c42892aea22b05940b98606870f0e1c18a43658e6e1ce4a1e435f84da09ac137835f266e4bec1b29326a223445416282bf0592444288ad115058e0aec88e5115aca24452b39c01901e14836426920ca26b44d416382bb223d44d698982b922694b8e972884d25c559c60e093c6817b08ac05e8128acdf1eac14753cd8da64f320dbc6d3036d59b606a814eacd719943a9566984a25022b33c7e92ccb0c6c40956638f5e0a32b30c0510515597e3fa8010ac831fa43d59641052544fe39b888b227e290ab2ec949080a084ab2dd3c1043159661c39654acaf4fd43fa91330e3d59563fa8312aca70c948fa565185824ae2170c2e10515593e1e58273248959360e0964b8db6583a962d2c52c964d3418e92e4ac970c8419292cea61f00940da52c5a6724c9c19592c486bf4c3c1af836b25fd4c3e9a3835d261d592605d8a5701dd591eb23917d063a4672b23c323063e4b3a8c8d191264e0ca496256458f560a32b21c04f0369590600d801d283d278639680dd043508763e389e08427084c37c821cac7f186437a874cac7b0ee4934563b89c649b2b1cc053016a03c2b1bc0550d4d58d602a80590d4158ce3bc877f106158c6266881527411bee37d86149deb258406a872d1de958ae521962b1cc958be29c8756ac5b3994521818b2c57015c0d65629a2d64924a10929aac4f2104941562591861c7ab11c71b04850a9637082a4ac43232438f4a57809e014c35045b5ac26295c0e9d613048208fc0e985b4abab507c47a4095812a022c017542180a25752479c8f1284223cab0fc76f0831587638c8604ac37082c11f5619833247b2b0bc57b023618cab0ac32b258d584e10381cf0479563eac7854eaa13081ca8454f9832e53e2b08d4b308c156ee06895baac1f065c393947aac1b081c38f547ba8f651dab05c6270cf9582602380f0ac0f16e430c5605909a487ab01c71911e553e639587b4a9a7074ca6953e58ca216e4a7c93e4ac03047411f55f18e6257c2affc0d522a1291e0cc86d703fe291aafed5c9142957ee27f95f9823a0902afbc73f0e7a3222afac6e70cea1d6a6fbc72b038237daaf9c1ff228557c63398758abdf172c38f55ed821257aead88228aaff1ca42a5957e948f070c52394e894df15b453755d18d2e574421655e9a34e0c8c99a55e7a7f2249aaf2c31d0652466aaf1c18703b1578602a95df8f5e0a4aaeec1bd148e450aaedc0572879576639485b90b1a21349f24a6f80fa29ba2d3c5a70b361b3a3dfc7c10f7e1b3aaebc7230d2d57563d583550525148e3a487470a45574e0e081e092f3152c3514343868625e2ae8ca1d1375573e0e0945987ee139c449941128b21182ae6c19703c1572e10b899392b627420dbc9932b5106c60db8019036157268a48df4ab8f4f0c4b155c587ea43ca4b6c1bd03fe1b5c0cc872b1df21a5c50a8a1f229225744b68220ab8716e4ae0c9fb12a556fe36a93e4ab7b066439584f3149956ee06a80cb0a9e27b400955b980a203ba2dfd3ef0b7d28e605f8a38ab6f14e42ca55b5878e0532ad9c6270cfd56c6a9f861aab5f066c0f054d780ce535aad6c5470e3d56ae03f814cab531c8c3a655a78d9a090aad2c4ef01fe089aad1d14929d15686102959f89d20892acec5331359566e0288292ab331fa43c35597874a20c277dc1011df61862acac6ff0bc5564e0808220aa6b0814a9a559180f6537aac7c9ed12e55636412881f0f0d562e7328a4311be06a4ac4c7a90ac9561e2a5819f14b156160cf858caafb23bc4788815099a55f430d4df583fe37d2ac1c1ff044556062bf86ceaaff1a4c77f85e6aafb284c4b48224aaf71524306557992a6452450490bba1760882abbd149044955d6248827eaae71eb42b05571816a) (q (ReplayFast.packedGroup 6 0x3e3aa7dc59f29f55d06310871e8aef1eac14840918aee02442d8573f80c60282b9ecd3b0a9634a2309c4fd29fd0d1e3d783470c255cee3d6805328795ce645288f48f4f1e9c3d486a6ae6f040cb0357358fde0c4ab99c7ab05255cc609093d4aab70454aad47038f921c0ab97c7af05215cb63d8959aae5713a4b5c572980ea0c0ab93c4cd13595c96080957cae4714dc0c045c98ae61722b90c46707555c7e31a86390ae61a02b8ec0ff04495c6e28089acae330bdc251455b8dc2156ab8bc3c5079e3332b49c4d909a63e42b47d6932d1e38fab8ac81b2c0d5c4e2dc8101044254fc30b571187aa0f3c28155698dee55a2b87c41d08f15c36289946eae170c5c3b68292ae13151434486ceae0f038c074802eae030e341c488f6854f0b9c2cf805a823304641539700a67b469c3489154a6574cac196831f26794cae9af832726555c160e38190ae07591414687af11bd142635f8508ae0315dc039568f89a65a3ab7fc5b30b5a1e8ca1e4c878cb219543208c8695ff1a0c394893e8fff2bf457f802e8a9b19443ff854d0bb9023e0e5808f03f55bf6285961aadf7142c9c956f99186145c47856f78cd6548a44fc8a5113e106ab7ac4d5099e368ab74c1d50a2209024bcc72912f11dee3bd826b04da1e0441683aaad1f133c26a8e30ad1709acb47429d8e5a0a72ae6c1c12b9924a636a8928a0331e7c80c43398fde0ce2b3ac4db2d1556963259674a79b1c8c9e6556783865692489c7272acd1a163428912830b1a140c256d38e8e5ba2b35c7ad2da5535e16a94d689bf0d6c26f55fb8e6259aa1c3c7f5070d0b8602582e0aa730924afd428183aa54e2130c26105015b5636f96d4acd31bacb3455e188a65782a19c6e128655bceace8764a8af1a1ca2b56f18c8a15b430a56efa7b61f1431488308c5b1c7c060862c94e716e453956ed84161d2446487390e3d5bae105823aab6b01f4ada56e98d12151437888990d9d026604c87dcadc31b7c3978a42a57f151c3bf85450ef219b495f8632adbf1cc43ab52bf824220bc3185123905e18e2888c81b1ce3205c5b24a2fa22239c451792bf0586448ab6dc5430a8a1bbc2d856d78d12151445988ab0d9d12e625c871eaabf21bc36a8a6aa9672294a59530789da557a8a0c5430a8a026c37785ac9ce3444489692d705724c1a23bc7870a865b5c47f88f908ee121c5dd9651135a122c5d584cd15761b4c3918aef0332450458b85150a1e2dec7388b8aa2831c8c88ac199149911deb6b88f911fe1e1c23b911522811a8637186a0ac1f1bc43448545113a52ce0e686cea28345049e0c52b1359450647c8543003a00b45b98b072ca21c9c5ea81b5033e450455193c1279a217c42391e923ee0f8c41753c1897e2dcc00e802d083a47ac21284c70526478a8a0cb73033e1c9c01686612b524f345198405097e10745cd91eb040652ca88ac78708ee150cace8b73160e59443938bd5033e4454ad48a33080a12fc7438b9aa22b150c2a385450c76196c330865517822a8c88a8bcaa1eb270c9e0947688ef1a242a2802317761d1c44c88c322821bc4367847703d643d20dbc1b7044543d62a1965117562da487a819f15dd43d62a19651003a00b40da87470d1222642a286f10d9e00748f2849103da2ccc14890f50572478a8a0c5432ca22eac4d684cd11862da455d819b2c1e2dec6f7827d1716450458b560f8da613340e08aef2c1e291c5c5850f162d445637685ad0e724452b6bc7870a865b6cb6f8b712dae2ecc47d8bd90e8e22644d6965117a65b842a1965117a61a242a286f10d9e08bc0e696eaadc32b44b7096e9172e143c12c56e98dae066c0f08949080a44f458156e1837a0704b708b24adc7150cb2843398672204ab6fd6df090e2ecab6fc52511f62f644d6848b04b2143cb6f56db8f0e5b5c5d988fb17b2150cb288bd3135a2eccb6d96e31bde13042878b832dd22dc2b71c5432ca22f4c4d688990e8e2ecc3448545172e5b7c5b896e30de21b3c0e681c92dd72e0cb74cb2516065b9e0cf872b07315b8e5b88bd3003a00b456881b32dc62c0ab72d1eb084a478ab71c19b099a1cac52691eb164a0fdcb70c51517055b7e5cb89ad099a150cb288bd3176613245818b4b079e122c56896dda26244f2b6dc5432ca22f4c4d6801d005a00a401184a5172e107420f84c90876144c5818b4b2d8a12145b08ad105ee06648f356d78a6e1e1c00e802d0046121c246847f091e106c1488b3705622e0c5688b710a860074016965117a606cc0cd96d707ee5b6625f8b96adaf48548ff82b724114f965d1854b1755172608a85c90c6516362b6872d0dba152c0cc86a30b1a285450493e4adab1cbc35056d38d3a159a24fc50d2a85127624f870109391f663ea87d8935f1b5c4d756d18dd60e82b3cc0bf0fea59e2b67cead1bca13cc74a544580a61ea4a2256cd946656a2b65c015002e04ca1a1c0b906855b263fd8786945b098c51654d782ce535ab63c06701415b1613683170efe00bab61c01b01e959be47e8bd0a15b0144b375089a112417a84ac0b906214226835831d20cd184e028828e821b0174309810c9367060c4328407122b26cc48a8874a073417c83f832b20d540b6844902d064a40e2844c323065e42b2814d02921120c9c84a56c182be0e3c09756bf88da5af63e182acad77219420456b9840a) (ReplayFast.packedGroup 6 0x617e0e58245022e08ea51dc3251475298e0c1869110ca0684531887894d31a444328a68b0bb119420b53878aea16c2220c441270d616e37686e90d01616601080250259615e00a8021036a023ac2ac417203606340fd585383120842c28c29726215ad6b5a8260b09f178c4bf821ab09b143c105954327421b34b3c8242b097012cc24c7a50521611e14b8e8eb08b02fc18858438d1a1a1c0da551d91ba5472ba7c867083108a610281c309ca08a2229c4532e9d279602e8033026e02124bbc78f145a153c4f28976b083005c09655a78c5a569ac1fc6af0d6e164aa3ec6e528f95d4e0a880b5014200bcba982072e091fde3fb8316a0f341dc83c871eb07b0474a3c583b852e0dfa225c44b2e5d0d9e0308367054160e692a91e30d22492ac1bc0052b0160d63fb8312a73b065c52650bb9412452485d46638cc64e72a4ec5b90c86040c30c8f09293960ce39b88c311bd5cf6b9e8d30b06306240d655b58cbe56d2a0bcdef114a0c643fb88ee944f089c11286b70d721bfc380861d282e239a4bec8cf11dd033629f897712fa2794513891f0a9e0334042582f8032005c256833b062e1df420e478b80661e2c2ed85890a9d60b609a97fd0cbe3f6ac15c20314d560a63fc8314b04f23e47f7582591f23e72c11c48516f123d6452882b0a2623d2b8ac8171f79337e504914919bd56ae1e995aa9df704048a48a093016133447a88151df5157644386e30ab95a4e3209714ad1f5a4cb4750198dda4062aebc6d32bad25e636a8978811f1bbc04757458ff25d12a92c7372a4959263439648abb3191caec558b8e6e562aac2c6d52b09505636b9414ab0f1b54ac34ef98dae3be22c6c6410b1930de61b88f4b0431f4c45b581f8d6a239ac0ec8831655606e3ed85b0b03323fc47c8c74b02f13642708faeaf670404bd98618b02b1f4c2ba85aab02730a403e8eb09d6701f475951db8a8e150c306514fa29e050c8ed58118d1a1a2c20d580f90565fdac04c10930110c3e18780c6b01b23e47b6559f8c96042440d959f044d5fbe32d97eeab231984ac84e738dc639caa6fc08129bd602e50491490202542e11382250d6e542abbfc0ff2efd172633585c8b0131374113580789d23e22c02c3bf0299600e3258f7cb003171406357ff90165632ad6c6892b595ff632d866118d55fee3e28830aff3183430485c10cfd5fde09097f58cce5fce2e08634a8e31d14a3857f187520ebc15488230f0d58fe2f6871e99bf040477d44fd89fa140466f4efb9df61adc30d4411840a1042ab7c5c10cc655baa99c22506fa52044b246f991de23c440a84cd2b3e089437c86ff0e9a54cc30c53898f0e4f3c9c450bb820242eaacfc9652292283c518963e882303fcacf419188220642413d3c9104d5fbe3258fd6afdb20541d657eb8af21b3abf4c4c313c21652bf3c36511bd5f9640a88172ec23fa26b3cd671f2d5f8e40b8db68a0b141449757e183321a5abefc1972fbb06647b457db803600ac0d657d989921652bebce650d4e1b84a0357d58cb619547ea57d38f5250f2be8c05503695f3e37a8614acd7015cb3557cd865e4a12790c4d91e415f2e39c80ed10225e82be4c05505155f1e4379550af8b13642708da2af87070c26c8226af8309bc1358478af7f0f7c0bc569389c25a4abdec88f0829553e0ff81972bb921fe43f954e83af0af43dc4119811a075c08c57bb9b26066c6ec57b988da23c2bcdc6712f355edeb0b820cadef5bdc7f454a983c652a44f757b5809e06babd9ca1312d20882bd8c6470ada0424bd853e18cce4f827dfc65b0c963efabd8c4e9103657aabd7d4270c19543e2b6950eaf5b52bc25157aba2925caabd4c063005d5566aac8606af4f1bd410c55638bee558abd2c72d01ba0862bb8d77104495e8e452851311e13c8626e8f20af431704333860aaf3f1e441425307840a4c1abcec0d30431557631e955c97bb0f641e28bdc8bbf16e44bf85deaf3703b40c057998cca1d52bcbc1930ad155deabb89d4af2b245c30d57938b6e178aabcc1010b7255e410c4c3d87b230f248bc91713b95e4606a8a8105395aa627996a8af1f24ec50f46178b72185abc6c5b92ee55e2e45394e4af13403c6198f86af0704042dc9782af0f04047d450c58c764312bc2c7a90ac15db6373976caf07089ca9f8616af031fe42e553bf8c864efabbfc3c30295185e3218616aefb1dac41844158dbe1052bbdc6e70ae619a42d657798ca6053abbbc5490bc1545636f8a572a295dd64ff9772924b0744ba594c89237249448d48f7914a144c47b4a079232281abb9c65901ae20042f15771a7ce052abb7c3d1029d1ac63a086b0ae27229447746b18b720404321971304421ac449f8960aedb19a43a9576b8b722bfabb4c4e109b23ec2bb3c91f01093a061e283d51d015d9627084dd1e955d8e3208df0aec319ac9ea575f8c820424114953f2e295d762dc8a0913f61ac46f8575baeb63eec2708fd2aeb7134c2768ff0aeb31c4c31c5757800a0ac2891c7790a8a1dfc2a39122aeab048433b575380c604a2663ccc700fe2f9aa9bc0592a6d5d46224974f80aa0a422bdc57b005d5d3602a9732ae97229c4509394ae930aac156806f0009545636f84152a2a5b52ba3c80107a2035c8d25745818a0c622f3c7ef062d17862f086f50bcd5d0eba184ed09ca3ec2ba1cfd309e6))))) (q (q (q (ReplayFast.packedGroup 6 0x592cae78c8b2de632323d3c2032e311d6e73593908bab17543d3852511f632343b2875b04a921de97d881290c753b43c347a78f4e23ec64647a7a996317444c86e9118626b4a1b94a72df2547c39984cd0a1e20545f38c430c76319460083c50a52275c4ed89b72936257c437888518aa065c9c6478989ae14a41cd98688eb71d6c2428c5c8eb7123c638849118520f5460089ad099a14a44ea9149272e3064a5385d591fe322a207c9bf08b9101e0cb947a87131ba444c88b687034e2ca74437383362812185c1d505f708f4a45824284eb1e9c3538e650c021b84a7142658d121a2c38987152d9105d60ba9813010201ec63d4175998e349a086c7a30acd02962ea85870a9d023ec3c88ad10ee620c0868275011e029417d81750f8622c445a830b08524a5484282648617417c1c4426588ce62020bac2fb09621f0c45888b50f120e041c681753102119c92391c924d64a4c192837282eb1ff438240a5811e09d492d84311162499cc4192410852029429b88b124ce22d483090630926119423484070f7e1f743d1925f0d4a1a447b488fb0eca26b453440a59162499cc419241116a1214247875b014a12540ba83f307e20c6c185835b30fe495c4b5940304c905d6214879702de05d48b181fb065e0634c3f841b12de218c20740a5882e615401080190b5205d4052475b90a6498213bc6eb0eb5023e13a808f24b6498c3cf98832482418483188b504ee1f743bb87bf08d206343c9c431083509de4589267085222d420384310b02499c3cd842900824184831827724c2169c2cf818d24be106c431879284ef1604933879b0852010483090630c761d6c13b818d082e106c431879324be0d34435940d095e17ba3c9c691286a0d8a13bd26720c2418ca6485a304ed101e4589267116a4184831847b08d253242d385a324c21d6c13bd25f0d4a1a44496408f85f6023c13b4389b102119c923408f8f8641fc837879f08ce1f74b56808f086214dc24942fba0da119c218981084ef22d43e183390d9e62040388467055e4a441c6879f25261f742cd8847251909d6824904723d647942338276821b61e4456887731060434824904723c647943e1833904ea47d43cf88b50fba1b3c2cd807123e20abc1c6884723ed09d682390490f860ce413a82af00e251b213ac2fb08da47b43cb835b0702479c13a898d12ce22c48fc8865084a21d217dd047209209de3e188b531010436c3c88ad10ee620c086827705f50ce63608471310109de3e188b1116a24343c4835b07120e04203840308aa09dcb56806f0671101e4869255253e49e4c3a942904e9100e0c188650f26101a19cc90d03060ce44c788650f26100c24b8a5d24851e4e3c98914931f420c84286ce8f1322d445887c3055a0abc23880710f112436211842724a91e263fe87890d9e1c16382871111bd1e263fe84098e0e1c5446f4339a0e641c436742fb86720bea201c4090806219422a9083210a620219cc4b10f86060c3c487a30f421e7c95192b324a24734214886506720d6c1c48381071a4a6c93a92b10fca02c424b8309287e102219cc4290d22010c0c182ad055e11540338407221e26c4a2089eb122225ac2a881a1010261ba17dc18305f6494421184b1239a41fc83e87c3116222d4959988108aa11c4236840701ee4a6c486835b07020e344c7927525621f94058849706110bee29b84b10f860fd446b9873069a22c445a83ed0fba5c04a29886d06b60e041c695f505f6204c3ef83391456494c82f905d24aa4924c40842711ca11ec7b68a6991fe3e1a515c18308462974515903f207a472c8e78a692295297693c906720ca5a54c408a5d08aa51042034a2b816228ac4c689672d2a420c95a9175210a4a7c534d88106462394a5f4a2b86120c1424b832322d50ce61a694c10a6e0fb41c697612bea514c0b3816f288a16b413b847b06724a9492992b525521a44211892db0063e0a19cc847249a4aac950929708461a444728f8485f71f0c3ee88b50a6e61cc135867111ba4e6c2a285470a8645042d694d70c0d04360c1987910ee620c9208041084614dc51592630f3e235cc39834d07da22c4933810d1ce629a2086c8650f360d6c09a881306721fa492b887524ca2974a11892d288225bc204828505f6125c191925d22c60e3c0b3816f2386440c086926094d31734432879b084601048309063100a21d4534942324be25bca2285ef050a458c899832324ad28aec3c8877310649043cb8423030622c4933886510ea2974a11944112de1024c3a8a2b092a495c18d965910764992c41c7a513670d14221828c90ef22b4c3c91e924b226cc3e1906b20d222c445a928931021154233847b24f6509c213818310ca49fc20387990d2221da4d9d2590f8641ac83491e9115a61e492288b1116a4a243cd84293102115423389b324f5620613b82b100de1b3ac3fc429145561f629b83f2b0f7056c1f8587985da0b6c92c437986f20a0ac3bd877108e214c9585877a55220ec9534a638f2a298ac3ac325145561ce1a683f2b0e3007c00b80a48343060c0d0440790ca101ac37c79b0852010414156b580725ad4042586d89c22932c35c24b2be961a608481c3044d53f633a94fcb0cf093ca3354138dba504ac32c15d30c7081c11d586184a2519a502ca0512f1177e39684152dc2064c2a485df0425) (ReplayFast.packedGroup 6 0xc6c04182ed07e6062c0b7858724e1062e01b879707e60fb40b7818b24e20ae492b838d107a49da0c5c13502aa05bc8e2927100ba248405240838ffa17fa004c31b0ffa53b41958325065e459404192690012538c29b818b256610a4c37896f28460d94218969524d50d96c37896b288210a4192832f22ca419c3fe94ed0636132c24a88c90be249ac1b287a30bff2134a6b45f183065aea0c5c05320ce235446d80bb01ea17dc429927080130c6c3fe94ed06560c941979165010600240ed926920ce014c29b8445099606c4c18913711921a6c9ee408380a6150c9349067058e0ae4ab5927324ae1e8c29b844504d61f0c26585f1279e5f9a004c325065e45940298037065649a43cb87fd06361eb48f3954303160a0c4b8891f0012020a0c5c05320ce53b418d84210be24acc212926b0a6e062c26581b50e6e232446f45f180a6299434e85ff0be206d40c488d50e3d1eb6192832f22ca0cac93490670f2e1ff4a76831b2a9a1084211842924d649e429b87ad11aa0d9602984cb06ca12bca3a554d80a600dc18d954d050555ae16382b9011e49caaa6c971123e00240419543826a014c07995710bee471409f9270801301748e280b500114a8e951924aaa170c6cb3187af2b36542c16f947aaa170b7ca3352b3a4f20c9495954eda0ca0c9483e52a3a5460c9493754e3aca6479aa6bd273064a4ab2a59c2eb30f9000e2578002a95f14dc1769872a8fb0c6ca3e94a1295e52fc3d594b327da016402594e3063e479c93791050286236493c869129ae1752a71d4a128fa538c46c9174a9c75284a5794bf296601648b6831b28fa1eac9f691510d22538c1e885d4a9c721bca6bc8dd285152fea5f9165063a4582a5fc329063e490aa59c31b296651f2a57d4a128fa49a446e91670646491446c831b0f564fb48f494af2967110cb9954afa51250a402c927f0d22175406980d71b95528618d80f2a91741a418e905ca8fb0c6ca3d80f328cd113e22795dea8f751ec196832724d151ee93a831f2509519e8b3917306424592a29c10103fe034c1e6814b217724cc49a90bb080a5e9aa1fd4a10a513be626982051df150d650589612a15499e9338978a8530164b1b428185021c7413e53e7823a5ba29e1c4d9148d4efe395819909a6293295ad4d30d9d4ac6269938b1df94aa62b686490c35240e38a955290eb282c50693c91cd6527c34b47678a7e1e642a789e313d2508c43a876710ca1a14481406380c6011cba952a5876e14a294bc1990d4517be39b86872982220cb2888df00ae17bcac4529389d61e9a933ca1514125572932c4cd24c72264aa1526184a64f62739c1931ce5497e45b87d90925496e39597e08ba317441094c37ac0630da739c8891ce54906285952a842b1cac0cc8214a39f52e410951cd849a50228e5c72d01aa4efa70cc8831c3147269ca956aa3874524ac1424f849e1d928b1c20b0392091411e514b83920914b7551418e7220442a497f8a2672224a3e510f839209144c498650111440e3998752a0ff44c410c503da07a4f9cbbf506383fe03543219578a07f16bcaaa503d89ba5c72790c529073602a277cc19b2bb93b4e3f887d89da31fcc2e54ecf823a5bf2766c7a3116d3b2e37694c89d934f0c4ab4ec58b824ecc2b9860702a216b2761c5f72c713b06313883288a71ebc2294e6585da1f7270cc94503e210521dfc3bf3075380e1e0881b06fd38062db97729bd709bc13684bc9ac738642a58e1c99bf1a2c20e4ccd839208ea663c3cb07a23092060c0c1025931ee63d8cc71c4613447004cc7899e135c7014c8da6aa4d6441c935699171d1ca594c7b89a63c8262ecc5d248931c619392c298bb49a4191916698ab3cac70284e51e4530be36787f12ff5263e0e681c90a3122be3f8861f0b95163e11b974084a33b442c78ccd0eca0944aba8d628b1f3b446b18c550b2a1ba43b2858f049637ac4c788af1d8230bc23d8ec2985f31542ca87650b1e092c6f586e9131e22bc76081ff09b21bcc52389631d9e330488c872f111219d47328ec903261b74ae948af832e0e644578ec2931f1c8439687530ce63b2a457c197273a61b42698ed31bde3b122c7cc5503b61d9461782550b1e0704761951f0c7622bc764807d08f63b040cb81dd129a4f7cc1f84830f9e140a2c7d51f185e31543b281db04aa22bc764807d0dba1d3c31d86e90e8631743328ecd18ca163c4c789f88b1f3b3c2b6858f0a925942632c56d0e7a1b7434181990e563be40ef886f128e253451093df112227bc3e688b698bb165461783d907de3b2c33d80f301aa23ec8178ed3113250dc4d688c30c3e5532457c5950dd223ec769889904fe551c3ed88af116d31563b285252b6d310e4ae86ba8ebb1f7444e875c98531b5c0ff819f2bb930666fa837114d13006079873901752f9e3de87e908ed2d161718b4694d31cac5a24a5d8c9e337a4a5c245129528ae378889903921d2412394670e0e1c2c38686cf2aa6506411d4277848e09da502c727073126ce11896c093630b6cb5641f983f207ac367447185be26ca07bd74908e203da4c7c919282526363989798915b01240da45d58baa31c425f88ac92cf15b4af6492d89d25caca5787a6915b22b42ea848718e124561268764915b1754638847f115a17542478c70915b317462a8c650baa31c45f381c11802)) (q (ReplayFast.packedGroup 6 0x11b4517859d0d9e42f484582bb21352d363999555118622645a688b108e6237c5a28b4f90161f725a6c7652a3e53344d685330dd2226445b8881110a0a34249851308da0fb45174b458e661ba446f9121116d1eb65a28b4d0f59156e3f5855a969b56dc3b24b4591f61494128827f1ad920860f98a650b611eb6a4687ad10412d0e36d95cc9683406c97f4b3f838246223d6c8f9090e11fc2478ee919b63b8425f87ad1de5208623f848f090e3b7c25f8820855b0ab4b5188a3286d102e2058efc967b00a401682112b592c2ea08820313a2256c5344929810206644944b0980f61032555d5770a5109462418250920b1cac88a484f8e5a418a128c49109121234128884f0b2a241426592631ada3ba466d8ee1032e1ccca8f863b155619bc33494fd1e163c3461c872d0b720354109895312ae25645048cc1140657342f186ab10761852555d51f0c7623243b2819703821ba43a18f070dba57344a38949229210149cb82131bfa082c12585ef18723c4406a807d1e163194afd8f0c955301f46324a5b8dae3be24f4c07d06e5277e1fb945e922f4fdc530913c909f09444d6848d2919208666c8ee71de23c4c0e094591ad51eb60e087ac8eb707fcaee469d8d5a51721e1c9170a51094624685950922120c244825107861a743ad88fb19b51d6e5558cd1155216541ad955513be220443d97172b1a132c66b94930f1232a234ec59511fe33621e1c48d0b2a23ec128848d0912120c3ad859509220d6c26688210eca547c42785211dd21a7412581c11ada30e41e1852913ae27642028cc10426504c06a8f070cde3c2a4efc8992aaa230c374873311be22dc3f492fb0f7a204cafd8830909f555440a88991186547c31d86e90e66165426683c5109e25de4af8a5b13be14a2427d51f0eca22c444184cb2926236412a81b102ee213cb02921c909f066c0cb8d6890431d6c2ca88ff1e2616541e28ee70382213c2ca84cd12ee330473589e9271620824f4cee70382165477893910d5a07824bbc595099a24864ec85289043524c6fd95831ad518fe31f89c28fc7066c933475b8b2a133476a81c1120a3b843ad88ff1dbd1d6eaaa88151132230c59e8b3f0e661d94a8f86e9078a1d6c76e881f104a57ec21a88b711be50343ec475b8c761d6c61894fd04963b646b28ded03fe259a3adc1030eb63b6c3378ed9282652d4ada475ba93a35922ffc3c3103a5272128c48d0912120c24885950bfe1d2c12888fb0fc624843ad882119b524864108ee08fc72084774475b8b2a1d6c3f188218a1a132a3f1c1c1099a1a740f08947129245244e484050fc63bcc6b694a528011f8e266850b1bfa560c6b6475b83821d94374951f0e661d0c26686ab0d5a1b7436b875b169e2d347838f110cde53f4a1987db0cd21a1c4418f0b18723c3445b97831136225c6fe94d50f0e08b43f588de8eb7145caaa850d10421f8c9c889c708163bf45848b0b1be637e481f875a8fc755544108b4316823bbc77685af0eb7156cc1945ff891a16542488483091213342ff87e31dbe3b9c66c81c1109e248478985170a1a37ec77882052d7257744b186ad0eb52486246890591f61652427c1930336530478747e391fe16523d6d64b1ad91a760c9819b29823c422ffc8ff04a112ae22297bc88070f641c04365894a10c420c4363895212ac30143098b3e3992151c71f11864f42052c38d2d0d023e0b783088013029415183270642002418d808f06c645b49dd93fa86c7110cacd942f0f624ef2047c08f248a458492585ff109e4934184c5f701e5023e184924522c2493c925853705da0d9492683630842111c222843124aa478c047924707da20f492983912492115c20143638ffa49143d180530a6e22c426588c92fcd0c26221830924fe5cb48b340a585460c9c1908009063621341b180a508860c248b3869d25050c2622182df168a50bc8b840a580721e543f1924522c2493c29b82ed06ca493405289e328060fcc1f6815506b64704058883d0612494c24a83912492125c895924686cb05bc1f9436385460c9c190800906360d8c922916106ca44021b1c44306c650bc145804b21c50d8e16f83628f171b94521469b88da5a8a2ffc16f109e49321b1c2e5220d0d1e2c48039100225da151c5ff24de0d1c00492430ffa0c6c221950b05460b7c34d42a3a4f2110c3ca8581051650bc14680150032015402591650ed61dbc3d291e7220a176c93986910086278ca159441054649e41b182c124ae0ac422a84672d4e49aa1b1ce8b16563a32021c04306c517fe004924300b20c6c3d88904868f002492187ad05be1eb4004924306360d1c939844316890d1e004924306360d1c224c05508920a2a1a3c5ff220a0024921831b27f649bc2c480390f5a479c1a391650bb61e2c4f1942b27fa00642219663051a49e43b7869112420a8e213926b08361154233925700be1edc16082a292433dc47b7873528510d1e9fd926f0f2a01441a3828b24f21084348836313d2508c43c8865086649aa3d6c00924861ff418d947b28ce01449fe800924861a6e34d92688d3b1e94acd469b85ce214493945ff8012490c172831b00964ff22f8c44305c1002618d832b064a0cbc9349165001244141b2c16729650b5e00f80ee831708ec28c408385ae451a004c32b064a49a43fe853704e20024951832f22ca) (q (ReplayFast.packedGroup 6 0x280c5b49773099256da358c24b0ec900e631f81ab0a8600e4b2887332a3e18ec3588abb17561bcc54d94fd15de16345cf46f38a8659445d58729037a16e410280772f6622e445e88152aa62eea358c7650e66150cb288205043e1d0c24a8253167a22e446186b10de62d342ea872d00ed1bce2dc82050e7a1ca457f807712c254d455146b18b72081439e8ac915062b5457f8961260d16f65838bd50b1a2f0203bc1bd0d6100e610f87430c7e12542a196510eca1ccca8f803900ee19cc5418a9b0baa2cf454388c3154613b46148487152501de5d18253153900e6a8f863b0e66150cb288205043e1d0c24a81ab0e7a0074016802900461bcc55f8bc5037a1a0c36b9593167a2bdc4b0896311721cac4b68199080a4f246609477127e4a5c53781df0b7a00e403b46f3a75a1bcca8f863b0e661d0c10281bd2b26258c6608101043e125459e88b9118629f45838bc31e1e2f0253ec96914fa2594507881709da607c30d46f3a75a0404a8f863b0e66087c3a18495157a15b459e88c315aa205cad893068c7f150c31f8bcf164a081492586f3170e2ac4b288ac1159211ec0dc8aaf0ec225842028a6915492e1e379924b0e862f3c24a960f0e662cf44618b3b91f62e1a379c1ab0c7e2f3c592924b17a211543a182050a4a12545e987332a3e093c59e863b0de6230c4b2851d12721d0c24a8733167a230c0118029025600b410884d30356151c344877911f60a8c5e58b0715464eb408083d928a62f048f095ab23b2094488883db16752f4e102849511f616e439e86f312c21d0c3998b3d1172230c57f8bc297a31154374874303b2226447d8ad4979f23fc31f8bcf15a223ec5a48ad4979f1dfc3c187850ef21dc4a538476964b23fc24a8b250e861ccc59e88c3179b23ec5934ba783925b4a31fc7830f0a1dc43bf87790c7e11dc0ed8b1d174e2f3447d8b4918ca2c1a5e6c8fb17aa2d2644c8b4917212e9e3a581b903822e4444c88fb174d18fe47d84950c7e492c3a18733167a230c5e193bf160d18fe0d588fb0a862c9c46196510e8e2c8424a8ad9167a44f43998739080a2c9458d8a330c7d2f0e2a1965117a92db62a18b6c974f2f645c381d515812df640b91f696db59445e94b4d8a8600740168029004659443ff4b49935a08bc3b24b1d8a86007401696d5169a5b8257dc1ff183e5252560c89d1721222646491888d4b1b8c44486a4835706ac5608ba70efe1e0c3c287790ee211dc47d874317a21ba43b288c3113226b4399970915f608bc59e4afb9bde551c0ec41ab95822e9c0d588fb17a106ae8e08bcf0dd606ac12383a08357151434491c1179e1bac6458b7d15f62b045d38543163a07fc9cb84d912c210144db9255179a1cbcb6a96e1032606ac4378b6d07320e04109842f0e5a03241948bc3169220448ed525595822e9c2a2868923822f3c3758c8b16fa2bec58e96e709162db28e0cac1174e150c57d91c116fa23f45e896d32ca2122c0e48bcd16da5b9c58e51c18de22b045d386890a8a322cb3751898e92082cad64ac1958211fc5be4b918e861ba4b8442e985d2612a560cb91091e2b025c8d6e3179a2e445e78afb0dd211542438b6d0dae57344a391cd22922c748e0918918512e46243802d0f06115420d8b6d2dc62f3400e88f917a213dc5c883f7091e2b040d9819b2b3a47aa929c89d0e920754b84524b8f06490e3c287710efe47163bc8476a38313dca308b911dfa2df277ac1ff1dea560a8c4cbd109e62df28b8c7150e221b3a8b6cf4b09a23f4a8b2cfeb10363cfa87ac72721e9451e1a29430a28b1cdc521512b81ba034c642512182da03ca88ac38b281d4416a5c966c8f1b1e342c480428ecf0cec21c84ad2e15112e172844a80ef01dc3b350e3a802067ca5245bf8ada15bc2df50678daa53dc4bc5063836a3b3e00a98408523587c14843e384921d2408e8ecf2c0254e41f190630e2e082436086cd31021dd43e38317075d418e124811d1d9e58041f183a907620824a7a4f6f84761c6c73c4f11941e5572787c1991dd93c3600b82929e1707049c74f0783920914b7d4ef9839208f411d811d0a353bce0e496fa9de325d44734eef83365252776c6dd22893ba626e89049dcf1454b9c45d181aa1742770c73130c13b7e3f4977d14d93b76b1a95de9db70ab45174ed98e5651fa76ac6ff29dd3a36a1d98369d17066403e89792f1e59b25a7c1ff01fe2d3a6fec2032b9650426fdc1ff12260dc41114df38d1a58326f6c6d33055359644988bd28221fb63f688e699b34e8c25e444190ce110266bca6103bd33464df9390995313b49ce46cb8e4e07fcaab86ca98cb3b2489e4c31aebe190435b957c969f0f1c06a9770969b22240d641d9804600b40ec9708968b01f42b681030c920534784861a95bf070456ed43f28251eb6357874c8a6719c4305439b8a520e6c9cb4503a832090a13fc7472d46240cba442518f5a0944299848f0b2a09fc2818b4c8b5f0e8cb514503891e09fc37884850916555446188990a065b44399824f03ee5c0c56e8adf07e62d1445b8a2f0b5e5a8a5a2c7332aaa230c44c88b108e62d1446f93ad169d14ce12887ad0a6626b42958c3098731f1421a4c318b2a09fc5a6c8ff1ad514ceaaa88c3135a22643a385030dd21d94a8f85330b2a2d349d68675168a0fcc1ea88b111022214146849308de) (ReplayFast.packedGroup 6 0x56ea5a8c73d2eb90a9e17882a696971b54aec4b3b8dca562a59bc7292b7d228629593aa90ff228443f4505914e1412597c72f2a292c9627096a8962f07dc1794b1386e20a7257fc1931bf5292e29182b300de50ea129c72704a5024e0e480930b6929260e18dfa900733f40cc8d9288bf27ac525880284c31e74ac78260814b019c05243a5874a117a27ac361016213d221ec43d095e063c524400380061fc2575c15502b6016a571c32b065a458256ac67b2dbe19fa560c44314f52ace1e5825095630cac1284a9f953e2ac496a82bf25d92ac615d82b726c12a7e98f9305058a4af254bc7490e3e1b1c11e40bf84da005c01480bf03a529ee146828b14df1db400b8316908b61141888209047d20de95385db25410e163b284c7106e02fc18b87ef308a1fdc1c29679023a049c42298771162525c33e4845a55e29bc41f8845255929be9428839250520de29584c70e9208fc38687170e3a0824b2b83110a6e0ec2379cccb11f233221cfc39f2cfd1a7629596128cf3145c4158127186d17fe1fb84e5040a070c9ce875b0dee1a722dec10909ba089220fc4c30b2906ae399875922061bac12a413381a6052a096c6cd2a8d04ae0e48afe80ef1cdc444403980ee04b40958039097e2c4a095c12d007201dc5898b17183e2f3203bc13300ee04ac2de8c1f177504ae92587330b7a04cc92586e903561d4cb718bab0256619c33a867315762bbc5cf858d174504ae09985bd24965b8c5d580770e8604b40d5801d005a00a4011812b15360404260841f0bfe2bbc5b481b52c1e067c5bd84f3095246fa2dec4bf00ef04cc92586e90e8604b401c81ab17162bac0ff966915662c745c986d70e5606643999261167a1d4c54b88b90c7601dc5378b8f275a2e32099d24b007206ac09988fb0b7a2e6c3a1960f15662b040dc8b1d15d62e4cae398092e1a2d4a2dec8fb24961d0c099960f0a4a04b40d58c1f0bfe16f45e586438ce6547a2decad52a3e19d458e85bc8bff09543b2441f8e86151c34487332c4104ce01c813316ee307c59d41d983fe0892099d24b025a04cc0ec803911f62e6a0ecc6e90e86226455881d8826704cc5e7828f11f62f0c26096e716e50a3e47d8b06826700e40998b5315c6150cb288b5d09825b9c5a8413380461de41598029025a04cc26c852524961ba43a1803903561dfc084828f0a320c648e991d7052e0dbc59791e1092220dc44c81d8851f06ac08485250efe1de41478bc700461de4014812d026606ac3bf88370a422f04583428f8356042426c852500461de4014812d026606ac2a1801d0efe00b4b2884c1036a307c41b8521178246fc5e1819f16e5092e279889314f637d2096cb25007206ac00e85470d1200a43b88749049604b43798b97153e2db45688ba72c1e2f645c184db16065bb45e480f10c8603542ff8b610a16130c8d78b4b0cf2107c2458b37051e2dc4139917e96db2c9412586f300722e5c096852503b6097c58181db153e00742a38689005a00a45b6868f03325bb40d78bc901e257fa379c12d00722d2447d8b9b0e662222096c24b1e1e1ba48e6803917161bcc5ea8abb153606ac00e877f005a00a43bc802315de2c745d581af03322f4c096850b24c62eec4168b7c8de72a6c0d5864f0dd2494c5bd8039171600740168029048e2aec58e81af15de07045d581990de64eb40788ba301aa2f148ad46f395762a6c37486f29e1f2c945d98b2500725b62125c24b1de71d94925424b8496492a738c7cd13dd2f560e4802900462f52736c6ed0b61307e3bf87791132555424f883097ab3bcc09696ea97a706acb7e91b9292658cc0818e7123ed2f463e789ee979f226424f4bc7919e20c4aa94bc58e9e22225e0c81d09e247825c3c72728fd2d3614b83b525f12c6e12281c916352c9e0808aaa964b1d2c9254b1b8a2e57e258cc24527cd2bfe12295f895b304746664ac9849657c255fc5b915031cb4bc8463d8b7218f439697a501ba2a0255ec2052f612ac63a387331186529c59e4aaf80fa2abc3768b9e955f150c2a2807500fa606c5cf4aa98206601254eca0925512a0e1d2812c94fb080c39389c301a6596a359c101117a193c53e463f84924f9a20fc09f0fb65b6a129d5572b0500e601c924a849b0934581872b16d909363938723169908a638e88de807318fc0d58039049a08a41278a9a845308a4a538b1684531d0cb078b7b092a087c08082290e66547c59e863b1172230c53e8bba849b123c01cc6e90c7e06ac01c841f163a09348e68b20849b06ac01c863f083e2a0c54e85b90b9a007458e802d035e1d0c24a873d00521a0c3948765049a094c56c80f11516080c0cc864301aa1acc8ad89530e9e27ec45c8b3c954f139c44988e6953b1ba48e68aa6950706ac31f8039083e2c745548a83157e2a745534aa996422f1c54ec24d19a92a0e0d580390c7e107c58e896d003a00b40d78743092a151c34480290ef2008c5418731275a4f64051824d04222b645458b3d16320664461807d05462c9c40b90fe95071ba48e68b1a92db1ba41299408883f1ba458b8abb24a62c745778b7b1756107c5d1896d1536092c736496d8382193c374951f0cde1bce5548b9e883f125458e8bab15762bbc0cc872b04061ba49298b7b005a1e0c20f801d035e00a42e685b90d622a6c07880d50d6645448ab895907ee)))) (q (q (ReplayFast.packedGroup 6 0x40ac1ac8143010a017c84c95971799099680b82c3006e2a344b8891f17a64104035815704ca582c5e64265811e0c6c2fb41d7811e09c42a88ab106b101ae80b834f00d642a405ac85b213d01ae84f8447006e0b0c5468971123e25aca1587170e2a1c1c35e886517a641044d990af03ae426416d87c300d60ac4157846d08ce23dc85184bd04ca19d405a902b028658bc6128c2d09aa308a05ac03705862a344b5942b136642bc0eb909912e2247c5e9904100d609ac22386890d1a02d4017804f0bf6413a132d09f006e0b0c546896b2856075c84c87c305b625c448f8bd3208227ac0478271147a0d64132906493670b0c01b8a8d12e2247c5e99041088e27ac047831b0c4e2e3484c805f010a021c09a814303b640ac4d9904f178a2d6c2fbc5cd0bee098485245fb806e0b0c546897113d617ec5e2c59f214a010c45890b08bf70b0c01b8a8d12e2247c5e985fa971b0b6c1d248658b0221922fdd041107e17ec33d86271799219684f803705862a344b7942306d242bc3de886513cb2f5413788b121422e348584865a13e20fe42a90aa86d300dc1618a8d12d650ac0eb909905b61f0c51e883f2155075e1b481d6888f1c1c35e8752869f405c0478865088e0ad417683db05a642a484c805f006e2a344b8891f011e1c5436287070d7a1d4c4268841215642bc1a7902b156227940429041178a23c47604ab18d0e16042c490a50bea5e12432c7070d7a14f43ab4447a02e111c4324a8d811e0c6c9c2879b0f2242c445890a88f730d6c1c9838b215e1ee484c486587e2023c43c8a8d10ca0d2c8154865826e41041c98864951b1c543448707184a2a3447d8c2d207e554c1c488df115b1ef45ea4879811e0ae484c838d10cb42bc41d834d2155111e38386bd088d15463438550856f1a1c34684451159023e047886f0e2a1c1c46f887910ca023c43782b70d8a1af445b92fb05da52bc1f68ab10f2e42bc42390a6971f057c8324ab18fd21ef45368e651cea20b243cc865011e1e6c43782b70e2a1a2c362870711de23c41b283912142109446f8b8f07da0ad4141896f28462e32432c537056d023e85888d9011d111e3ab81770ea50fae42090ae82df14f4832408fa1620adc1288537088e132c15b90ab065e40ac04784470a6e05bc83287170e2a1a2c346825f04b6124424283eb0836142c25e416f82d64192047c5370d7a440c0b7808f214a0fcc1f782eb05a60d6c80b9099068e0bb485442dd83ee419215bd09f056e42c446c8ab121550ade84f825106520cac81590ab10ca0ad416282b7058642a484c901704d61f0c16e969d17762f5423683ae90cb21e4432853920c921e621084291792413a432cb8f0f360a0c4b794230d0e51148528c1f08621114850904f10ca1a4443c4c1f8d0e5114852868b1792413c34888791ed2219485083650a4e428a5eac68b0d121e7cacc4bcd909242ba5c7c687008a00f4852944520552a0e3f488308f2f05dc83245518b0216242c590a52ac6429a132c6890d1a09ac03580b5005e013c82787c3179a42ac3cb8b8f1506429413285510f421a448584bd380ba04f40424bcd86ae17ec8904bcb86b209425e4c04f30852f1e0b2906497831c4c343870717812f1609b8143208241940d5909e978355642b141ef83de41925ddc0470d121a3405a97a896b719ec63c90a683df1a1c34681ef035d26ce343868d2f691d3e3a78329065a0c7c965474f8e9e461418e91988e9f0c8419591788c4b0ca419690928c43176c86945358ed61db441744818bb243520d5c1ab0462057c1c7853504aa0fc45dd862109021482310c231071e14d44d9862502be096c3a786c504aa1bac3668b5b095218825ddc23102be0e3c0d594630a6a2eec290897d0a312eee118838f0a6a057c12a848107e12e4636a9450835708c40af85350356096a5c1cb830cb2195463e4b8398ee19847fb4b4f8cb22d3a315c7450d8618ac38f41ab846214d40af81aa91d35fe4340462191d218843a94b658cca096a5aecc6311fe547c6334b5ba74e146225dc7e506de12ea5acc89d1132148225dc7b928160c1225cc4bb09710b5601981450109029616a80a496af0f641e28c44961b4cf48cf4a8fa97e317248ac489090610623acc75926ce21349b54759907621049b241538ac255cc7664129ab1a555205ec039249624545ad86650e621d6401c924b122a2d6c33285430a8e1cc4303854527ae04a43a286890046054c05e9624922b3bcc094924b00721d142a18733118656b40fe88992aaa547c3748b492ca226b45c888150c7619b43348b0d16ba13340dc8b590e521b54111854b12c225949e4949b0d2621bc4af959d151d04a6925802900462e2c5c1812916ca24545ab4b6591f62d92099c3d102652a3e5478b57078e2a6a547c3c507b22a3a541c0b502ae189c0358a8286731b3419c4ba798f631525a5c56d169509860228260973700ccb4c4ac186762b025cbc4e71ac92e4e36b9296971b1094b4a4a3b8f2e28ea27ac32109e91d9e5c687668d370e8c34d436588ca0d925c7c1571d851e6636b925a80871e640214b8d887260ba468c2db2d7d21fe468887e9717448c01c4b83a57e00e2225c04b08952df61aa90ac818b0314bc04b77818a60a22aec7350ab92dce1cb940f0eea59ea5b8c6dd2a492db625f97e896c31b74a544b538a7e) (q (ReplayFast.packedGroup 6 0x1c4c383860b06a6110ca794045806a427c0059087008a002c8438443202e00d484f87130d0e1c1c3d288b105ce010c858942f168e509cba8801520560d4c852860d209e42ac2ed86911d6a3ddc15e84272132428423389b0808b42a402483530089012685480490016421c22190170d861af4a7990a50b62162403388d92e9a42c4030904e80cf42948158035213e1c4c38390ab0c1a0cb4b584061a02e002c843844329e642942c48035213e0b2434386910f1a3ac478189e3091a0b44a158fd921320edc5164049806a427c005908708865084022c85121550106005908700a20104021c2e73091010601a909f0016421ca1090ab10a242a201bc6870d1a5f4201ac00b210e0d140059087006a50c400582df210d00d60059087216200d416f800b0892421a01ac00b210e00d485487a508e100d6827800b210e0b7c9fd90a50d2200dc80b80350d861b1c35e87cd0b1216c402081db03f614f4021902b00a22df414590ab084210cc53190a080871a1c78187130e0e03240218ff50c0e05dc1f9404381ba370a020c6c30d7a00dc3e685b1202e42942c487130d0e1c1c0ba906502d605dc81590a70c0e175c7fa40378016421c2f8800b068a421a005c00b0092413a005d06500ce41040208045215200dc00582eb02e214f4021909905761edc0308a8d12d650ac150835b07e1010e01b8045215202941f5400b806e07dc0339041001642c402080452152023c138909f00860b140238165151a25aca15806b21320b64b63406b8f6e0d9a033c00b216201148549065016a00dc138808f00ce011485482eb0a7a0fc41c983ea80cf056c0a8804391b20d62005c0370016010c0ac90648087002c047831b00820114854879108520a144b889eb006e01ac03390a500861614853817320c9019e01b808f0e2e1c4c344868d009a02b484c826b00ce5c1ca8b406b801601ac01b400b811e0c6c020804521521e44214828512d650ac01b800b214a020c84c80ad05d6021a056c04521521edc15d8037009a25aca15808f04e21a1c84f8367208202b42b385a110ba429a056c7730f522eec1ac4087808a42a43db82bb010e410403083670542427c1ad8375096e428a043c037009a021a041c037009a0b6403382dd0141002e047831b00820114854879108520a144b889eb12de250c4b5942b006e1a2c343868d0d22154c02185d50b02020c15a82eb05b2427c84c87b706ce41040569549008e40ac06a81a30016060ca7590a108aa1e4a056c03705b20bac0228271162e4192041c5cd0d0e02b42ea4045806e023c18d868705e2169485280450f3a020c024904f116242c434885d508520a144b889eb1222154c02185cd0b0202b6053987103b6069406a96092055012601b804903dd021e16e973e810700dc04186870b4a42948328271011e00dc15b904f205604d4022831b02e605c40ac90a706b241042eb88d9015a42c406f89e70aa5020e5e3803680d705c4832403783ae405c01b82b92132020c0a1909f05da023c13283dd08fe5af201bc083010e429c80b816f208204fc02e86c30e2618cc0a1909f03ae0bb40358037151a309c61589710c8a5d9a041c087214e405c0b79041027e017401b80830b020434b5b8a8c821b075c35e86c3010e020c2d687a3011e050c84f83df0e2605bc31982ed202e1c5434586870d8a0ae484c87c311a25a2c15788f1002a20cca1e88090ff5020e0478143213e0f7c04390a7202e05bc820813f00ba1b0c389863303ae0c6c38a86c5021a42942c396b505724264468808311e21e7c41990ab107a42ba086c1d70286427c45890b10f3605bc8209017006e1a1c3d1810d0106399402b90990f7a413c15c90af08520de20b7c143213e2e3c80b81d70286427c2589099057205bc01b8a8d12d650ac3dc830082df050c0b7909e810f050c84f81d705da405c01b808702c612c484c82b9151a25aca1587b902de0fc2043c143213e05bc80b904100ba075c0a1909f05da01ac01b808f06361c5c38986c30d8e0b4c1f8826520ca2a344b8891f0612429404385810d0219fc31c839104862d92043c0370e2e1c4c36186c7010e09840ed85cd04ba19f412183910c710c2638986c30b3e1e8c184867f0f7a18e2169c1430f2e427a132d0170286427c0eb82ed10f20fc20ebc06b202e00dc85482c7151a25c448f81d7026a09942c0858b0aa201f4853902b17362ac482090ab107219fc31390ae84cb42a40eb8135202e00dc1638a8d12e2247c0a1909f00d60994820805d010e41940ed853d04bd09960a1909f2152075c09a9017006e0b1c5468973144a25aca1587910f7214dc1f882d30fa242620ebd017006e0b1c5468971123e4ffc0a1909f00d6023c18d81d7214e21048578265010a017402f904121320b4c3e3911484cb405c2c08551205609942e680df015a41041a7c1632b6509962c087970d01075e2c5808500ba017c820909905a60e9442190ae8287050c85381d7109642ba0ebc143214e075c42e90a883af405c0a190a7029200dc1618a8d12e2247c34387bd03ae2f54135801b2132017c04285810b0e043485241d78286429c42b90aa8287405c01b82c3151a25bca1183b30286075c132883f21521ef44f24265a02e0ecc0a181d7215216041b490ae8287405c01b82c3151a25c448f83b3011e09c45e9904104ca) (ReplayFast.packedGroup 6 0x40cb4945b3804a59ca2d2c95b042516862d08e7b1cfa139c74145a18b4213ac2718e988b433a4c2788ea08b331984365458b90221ce4bfc4587962637d22a7c6ef29c103aec2c9062809b1c6c38680eb0cce047c303804d02f512c632b95a9033e28cc202949888bf233c25e443f8e9e4b64998832323490fae06a895b121654c414e43e7a9a226b201dc79508be00ea1c7d1312f390a861508e8e86df14b44d64349862a2ddc189820f0e3d0c1eb8d84f706250c16a3d9466860331ec5d3830109c613bc7194301b00e3892171c2e306024b1c193917e86030cbc192919285c746c497483232675003605d800c85ab1b14ad3415b901618320aac86706c9046eb708e690829037e0cf8a69010b4f144bc4067887e5cba01dc795007e153a01ac6cf0602045436786870d1a019c01a80570076122c0da403b8d0e046a01ac68702c6056c0aa87130e0e182c01a8349280a4fec17185b2806b057c383815502c61c4c3058307001617340ad8135006a12c4042803b015e41ec82e832307d61e441639384810b00ec05790152022407419180df124e4fe4bcf842911b2408201ac15f02b6404c01d815f0e0e05540b187130c160c1c00580af0b9a04d4042830517821604830805f02be058c09a907720ba00d415c82d4860b00ec183800b015e173400d88ad20c2017c83b905d006a41ec15c858b05ab037c48d82d4810b173401a9061007602bc06f892328060c148404067822a057c367816302aa056c343953706de006c042838f202641dc82e85d920fa0c1c033800b096222b4057906121020ae425d43a59926206c650438f8d0e54dc01a408582be1b3c08a86872a6e021401ad05d06460cbc01a830720f902160af8163010a0c1c83b907d107a420419b967886df1a1cb7f8bc0810b04d40ad815f0d0e54dc0058163010a02bc809905d20fa00cc06f892b285a28ea042c0af0d0e54dcbe9978500ce006c0188581096222b406f892712462474a019061060a407c84b805f05720212182c7e506de0c1208ac15f02c61b3c08a9076870f1dacb5941158d9e0c040aa81630e261c1c303815b0b5a057c3aa8115202641d42c385d71faa23fc7fb41158d9e0c040aa81630e261c1c303815b0b5a057c3aa83e907ce404c83a85870bae2ef47578f011fee3fcc08a8631070e0e94004906120fa0b04456907a860305540af9024841b21ec43641ab8e72182a05ec38f03561ef405e862702c63b044768831025e1d1c29582370472083418085a70fe219ec398867e8603058c1f787bd0c4e20c43f98a830d7a1c1c3ab960b06961832106c6270b3e083435e8ad4817b0e3c29880bd02aa0c0208dc68d035d02f608d87a30f7a0bb43ee85990dda0e3c29883ed0b42056c0d580f9076602f441988ed10622a0c3a388eb2a1a1fcc2d282390a2a168ca2b87070c16576c0fd84c90925169626685a51e7a383c6bf81ff1555169647f8e051e72192c2d2848519c21b6c37c45a5898614622b3cf3d1c1e3c747a38f272dce35fa05ec1ab071e046c29885a105da0fb43de811f0ace0d343d18b590e8a1f7405e88b10986535428c88df08de1c1c2d1456796aa543447f8b5e8ac700248b9927506464942106c7a3106623b409787470472168ca0c86cf0dc63b3c2b341918dc61b3a08dc52d071e158c3a2862f0b42056c08f87bd0aee2d6408d88eb05da399445888b507da1e7c46f84c30e0e146423786ce8237158c31785a102b615dc1c780bd023e1ef441785210a3e1db43c084850fba0b8cb28811b098206c208dc11502362bacaad820d03a206422d0c2ed0fc1161639c86068aef1bb42d64563871e158c0aa852b0601158e0d587bd071e543454186090ac63d147a186410aed158e3de838f150618240d585630caa15da2bfd18d21d6460402f82b92d6915de41b916e8ac70e3c47f852d1e6d15863d5835327d9154646588cd1432575229ec85510764a1a250c6df2c5512064a986af2385111e27284e91e2910ce00a95448823065c584440b81da182a1c1c203070610421f5d5e701bd0f762428c5a874712147a74397833e065c68f4393802e54a21bcd85f29b50dd61fb8f9a86d31b8c1848887116d0d9e32d94de86b3066c6dc433b87ce0942184c7a30f42290a0b2c4e502ca500216ec2030e5a2d444a9947685b31bd4a3b42d390de574215bc72714810ace26e84d11c290abe1e283d9187500160028a4a85433a5c1fb8e9e850b02240fd426583363292130c7c50afd0976311857e83df0724123823c83af53f412a41a580aa61220d1c1bd157905d6ae686ad1e1505be2508165881627420acc1d5023a090a0a1c68d19bd04362b18a6f0ac10186030862121ad02d61cb9844815b416c86f869121a902961a08250811f1c4c34387072a6e50142cf860a810f0b4434d403d873a0cec01e408386760942035c01f106900f62539654807700f401d904a80cf1a1c36186bd2fa65e1402685b280c3175c24040498f7a122451e40458f8e0e8c159404186a60942005c00b210e0114020844305d101060059087008a012c01a909f0e261a2c343868d0e0e42a402490a5008240ac22590b1056e110c172904f0aee1a44855860d0bb63ad47bb82bf084e4264850846708350106005908708860102024c00b210e1ec4024835128910126343800b210e501402285a12a6e))) (q (ReplayFast.packedGroup 6 0x3e8a51dc9e5200e1ba48e688fb1fc12896069915093d7529cb348e5312e63f824f2c9e51ca6100cb798fe093cb230c39989ab04fa3f846e58fa313ca3ddc4f3c6e91132554c44288df09924bec53649e592e6394c39989e51f8a232416a88fb200d0b5610587490a1e551c16a93a093cb133c4f389e50a52401c4b98e53078a3b5c7a049e591fe40144b98e532b9e27924f3c4cf11fe40144b98e5313aa27644df8cc102ea2796a538d2c93c70bdc24e454f8136153a4b9c9b3080723ec80389e30baa100c7d18973090a34b24f1c9e31f46093c4b98d2c93c7372c9cb896313e63304399951f049e53f431d866d1a5a3fd480086dd12e2573475a84891eed26ce47f90048807372c0ff84d9080525cea37970d1bde13347a08fc5224a02a24b8c6dd01022f42062c0c50e3d25be6d18fa11f563e9c2c68fae8c571bac12381c903f5030603e94b7029d01b603686c30e3e18ac0604397afba33c21acc39706b2326a4b5c8cb2c85250e2149350924f591c8c84923a36e109c8d54631863e0c9c9a6842726d9007e00a801f01e9151e2a285470c6200e248fd7431c5e38f42738e62923b3bf46fa8d1690f302e443c452f8a5e36c248dce2d1c3a593471d49119d76379c6af8905199123de3948b908dc30e4c01280170e6e58ac35386e12b1123b689b827491d7009cb6148d18e7a5daa465c025003203d23cbc79723f9221e9618497259d1e5654782508f1b1ddc453970e8bff2174128453d832e17fa23ec01b005606d205ac5390eca11f43c688f9098a02d444387950f1a22f429c84c71c3e315c27680d307a214f4296907120e645ac23f80f30f263d4c465824b10764a6a29ec539097e131c8b3906b20d203cc3c988cb250a0024b2f853c919712fc46b94470422180a23ec795110e080c194878d117a02d429c84c5119659a423e8961080a51544688e1f09da1e9c78e97a51ef223ac125847f1ea523ae40a88172fee3dfa23ec4c50a721e34443832911962344b3480b50f2a131423e48d191f21e3223ece1f1dfa11f47a948cb8eca23e467d48878f1a131429c88f90eca36423c6d3c10f1921962478cdc90af008400a81b48fcb0ab45a6478d898a364c194848f19f91dce42e80b90f611d8e0cf81971a25074e09281d28e9f0024182885d20fa3004adc46f98dca1f82310c6f90f1913e6328854b0bc10ca629b87e505ea18840ed8795040602d429c84bf098e13143a781b109f206648f4832923c6123453d432986520cac8a8876323e91d3e9fa86870e6e5944a6094f30726614c2f387f720721c7a27cce1d1e365c6c7c288bd0e9e13b43b984f91ea11f9629c84c7098a1f9429b8a8f07920c1241ec8f91f091f960ed8795040602d429c84bf098e1314246852b0a6e11fca1789ad2112217446e88d911ae20f400594470fca479c13a81991c3a1d3c7c2483d91ae236446e89ad098a50bc0ed8795040602d429c84bf098e215ca45874f288e1f947098275107a586470e485d8012219442e928490f3011c07a4865801249d242bc539098a0bd40048857060a4a14a17885d863a494242bc2f503b602d429c84bf098e131446e88d911ae5914a458a8f2112511c3f282751f0a51140cc9839063a47a23f2d8530c0644da3a7c8bd2a6a13b44b0927d28aa128c18f8321063a58a2310d3c10f2a0bdc1ad80b50a7212fc26384c50c421d3c296926d2e6a0c4c84a929b24920cbc8b5474f86b614e425f84c7098a1d3cb9a8313212a1ec63d88ae324a20ca48b947b1a48a5f348b3474f898a1e5405a862105ee14e4295926c8c4313a42758e2087931234b2243398e56103205ac5370a7212fc2638339070a14ac05a4339898a123c34e85390f2a12fc263852b1356584c246847f082e0f240d88d9319fa3e140cc91eb23ce125c8f640b5816a1d2405f823f0482123418b87170eea0ce21e4d613082e1ec41e4927d092e49ea1e4c2f703620c7c18e83c90fca1d3c1f186208fcb1f9490047b1a4d20f24936474f9e3635bc0cc8cdc8793139c3d88e8507c60f24624443f8e9e10fa188c311308a212e061823a8f2b12fc26285390f2a38543b28f5f1356210e47c8f608d3b14e4262873711061b8c34e962a8f2b131425f8d8503fe14e44258c4b0f2a210c4b09149080a28c4bd28f5b2be23d7c39389130432064c06488571eb219c41528f5d170e33bc04d972290af1b6432d874c8f2b12fc2628794909707fc06988571eba25147af87271095215e0ff872b109708644a991490f2a210e0ff8df529d25c9c7b0483f833e292241ec4e709e638523f0c73729e61f82353c7370d4d20e60cf81971a7520de907832d22a5202699a919b065a4d123fdc7fb063e0c9c90f47fba2aa0c848ae431386260c443b68f0c8fcb485c8ac8321284248b23f0cedd14851f4627689048f731fa49da443f887e1ee41978c708f7345ec192918e8f631ec478b84e71e291ec627584f11e991e363c692d08f43461c18f92cc8f2f189c19092048f2b11fc7a64793804a0064077478da6ae0c949944781802e4c3a3b9c2052f5a3bf23aac4c704a11be637c92e9063a4cea37cc3212c291bd63d7959a8d97012c14546458832105c3be8025062d18be192921e8c4f484c907832b23f518861e883cb184117ee1d98149027a453a2fbc393306257ba2f8c6610bb306f436d82528baf) (q (ReplayFast.packedGroup 6 0x6644d684cd0e562ac451d89f92e1a26541e292190a96358c71a913128ed2ac60cc86d72aaa205446188991bde2f3c4fc89952ba60f146fb8a9d929a2a36437949b12bd2a0e4d684cd120a226447f8a631c1e0f1454196dd1c792a0e0cc86d7135a13346f78e2f14df50fcae94a63893e144c71e89171c5d1d869c58760949704246184a4192ca33dc7888cf280931cccaaa88c3110a0e2402488de947b5c3423d8ce301be337251dc1c1282a319471a49f99c56163471349959c161634703495199da037c68141ef8a2e509438681ee8c9301f4324814c9277278c32991049237040c954490783924902451c203043120f62ca80f902651d8ea39821283af075c7754751824e588c9d846e787b6132a281c127276513be320960684a7241c7d64223850214540ea88a50cde1d4413e8ee70e3a140c8b8416592e202044a889f8820b037440082f707760ccc4ca899b1392242cab484f68007123c6ee84bf020a375c3b181051bae328c00184030e4a36b46a788f91bb25c6c6be865513150416373810502ca26ac47c8fd082cb1b9c0828d130006100c71d865511f213bc2ec41058dce04140b289ab1145059600184031976094c69d88bd08fe341c0b2822284a732eca308d071dfa258420289e30ea9088e2438cf8820b1b9c11189ab090e11fc41e964d0209088e37386db0006100c243847f1236094c266822309ca26b47d746e79a723f3c373893b1a71094e48d81bd0caa094a4f1c2032f49000e247853919aa12fc2e680031f9e34e46eb8a3b1277397c4f1893a94773f3c373c47f13563eb480795cf0dcd278ea3084c51f5a14f47c149b3898609424b9c0f915391ace3599306928304042b686492af924ee80786e72b9e11fc7d645938cbe15b49548a0d142627cc49d859310b60532373c4871f05141e10983ffa972053a111c4e709da38b2001c00301b2141c2478507194625041ff8d9f0382353c272820504462584a2a86e7098a5c6c2638d8f1afa35a41fb89e29283141c3b1c9ab0dcd0ffe28394610dcd03664b980d8824b584c092824081b30ffc06c80031282000c1ff876301b2100c47f89b293d71bf430c49b3920e12544f288c31022132476b949713660684ba7849107ee0ab47548297262a22c442693128ec71d8c4b9c48501b11d8e201800301b20ffc4f28747092a1ce44618b3d0ec6250624a94bc8ec71ce440888c3092a26b446f8519207e23fc5d443ff891e036204cc09b01310ca64e494008607080cbce40d981b2000c10187270e960ca4181876313ca241c76b89ad2aaa096426683a7072228ec77e85d912c218ec2028219019219840bf85d486530364001847f2e36228c4b9810591f23eba06cc0d9020a0c0e3b189e5118609f4181847b13650c0e4f289ad099a1c9c9ce8a3a820b11fc06cc003080603643b18105120d068647f8f3a820b1ce44f288c32c9a26cc44288df101622640e08727020a10c4106410591fe2eac5d488852aaa22643a5812917ce3f9c45b864b09121bb41818ea901023f6206cc0d91a0e1c9c47c8faf135626b471684cd273a041206cc9eb01b25934082c4c70652094206cc2030e4e2b1c5618ce709c626acaaa8cbb102a070c77e8961080a5154263825105ee0eec6fd8219093a54cc06c80cf07ee0ffc0828941034127ae4518973ac9a121c41e44f789c61e9a001c0031b5a13dc283c8ff1b710c3e122894e8007000c283848f12e5083e084950e822703942e2820f02260c3a283c50713d628eca4989e4947723fc72349eb8806000c28389eb179e27924f5c48b090a130c0ff872704a226cc48389e5038626b426694e91bf625842028219019223fc4648739135a555425384a509863cec1dd84910d360fb4b818ea9124e10fc14b842711b24c324f2c9e51475241e47f8f988a0f123c001c0030a0e36b427b8db911fa37bc6ec44f789ee1b9e47c8dd88a0f141c4f589728a0f27ac48380030e9637bc51e81d50416253ca3c84c10a0e0bec12f815f023e05840d889e51fde3e147a486e7201528f62608def0db61c9c4f28e611f0a06f40ff81971cdd27ae23f8002920f000c6898def114723e469d40038006100a3adc0e5120d13beb938fd088bf38b4ae68e1c800713bc3ad89eb12e613043a582590e921ce426188c9041628ecaa3850f309a117c36686c511464e8400182fb28e220c2277c4ef0eb627ac51d812d12e528ee47f8fee940b034c10949eb8eb623844f2c8fd304d1d6e27789ab11f212fc7e844ef89de1d6c260897391fe3ee23adc4ef11f21d6c4d684cd0ec625cc4d9c8ff1ed125ce47f8db91c8e1c9c9ce476391fe347a3adcfaf1cc237647c28fef10722812277c4c511f225cc36d84bf1f1a36b471d8fd11eba1d8cb8d8f2f09de1d6a4b9cd3b09ee344a201c973200e100c47c900492e726cc72989731fc2279427b8fc493cb26cc72989731fc251847d18403200a27946968dcb2c9a121c7bb49e59366394c4b9848f1fc126ce4d989ab1fc126ce20189b28dcf0f143258197243504b609693e885ab233c16a44039476394c2018fe10e661b9c93085d48dcf28ec72984031fc227ac69681bd13ca401c3738ff5090e372c7bb81971dda251c8a48df514791b9e4f58d2d1476394c2018fe1037a279480387330dce5db48818dcb200218ec0ff88172f661bf41258a3d88fe) (ReplayFast.packedGroup 6 0x3e94aed82030d9e169c11d85b90c8215ac07c861d1416284c504840511a2269c528821b06fa218424d85db26e10a8644c88c3041a16043e682812aa620544d684cd0e8e1a3c0948be711be525c26587070e1a576c2d3823b01f20a8414b837f133e26849e489831cd60b2c22e949f084a1a5a150c31b1d6e0a8475c864126924dc49b9834b0bb615fa198c899041a0a04aa9874716be3cc4793812917ce0fdc7a288df292e1c1c3868f430b4e08ec32080bd2691045612282810de2124413f8e811132159c29289ad131e5b4c26688c32aa61d1c395868f1e3a2dbc7a98f5f0b7a3a3c101833110f622040948f7f116204540c9860f03f63dcc88787cf0c8e4c7a08acf7f1e3a091449088310f8a1b3c346871721364134a348115047524867af88150fd21fcc26588db1242252e906920a924321bc43a873d1d1e1a0c0f98453145e0d2c4908a15133a26fc1bf837b08ba03e424d823b13f6081c2dc94690c1a3de2490c6990d2e1524355860d2ec63de2198c2450502124478e85bd16de1bc413f96d32aa604d444c8747116e11cc41287dd0132160430783312ea21fa440f88df292e3dfc3838f792bb6169c32089cb263a4c842ed880107da0d2c2bf48258eda4bec41888df023e1c3411d4567929637bc292868f0ace0f144d684cd104a07fc1fa83c5135a13341cd8f52904b252c6f785250d1e159c1e289ad099a387c717819f0de22264395852913aa275c4ec89bf2792260c2488de7052e1174a4f869710de109445b87cd05951f6624581068b7b611c7a9419d820e067447f848b135a133424285bd03fe1f641fa8f528fb307fc4d684cd070116f658d848b135a13345e78e3d1c3e0e0e10183f486631bc404d87d730aa08343c3419d820e23fc242819d07aa122c2488e972dce3a3a0cec3d511fe2c6c2488de6820f067408386e90a4a0e0c19894931dae2f744d68765169208c41e19555102a26b426688c3113216f4101879110f6220440a83f517be3374556958d19ee040ca4e8cf5275a0e846794791aa3e18ecaaa8815135a133439988c30dd222644bb45bdaa3e18ec39986e90e562f8c677819f0a52275c4ed84052792526c109895f01aa21bc6888697275a1b5468743c38e66555446188850092237c9d693b709923b7a1d0c3c325510cc6374852506620e0e12a83a08663532c76b94930dd2226446195552a3e1ccc40a863b070613dc44c86e911861cccaaa88152a3e18ec1988b1289ef0f1461e438383321b5c0e095d31bee31944a6886f2936257c1ec83c5187d0cc64eb89db2792526c3cc886f12bd041e0ce8331020e16f447f84f71bde1cac5f48cbd19d2345423d8383033e33ea2dec10706625c3427bc8ff197a2ac456a43f5a26229a2198c19d1506149412f88992a8e3b5c14081990dae23fc5ab89ad099a5b745378f8e85373efc7e08fbf0c8e3f2a0cec5bd0d6216f4083c8ff020d065637688b6820f248476b8ce9078a26b4266913112422c240cf8cfb110a06740ca8ed719d20f14461827d1a1226b426688992a8e3454aaa872b11462c5c4ea89d7133a2724083882513f22b344f182f7148212741fa820c820f265c4428d35099233a440a8d15159a2b3c5688acb04a259544f182f7019e13dc697837d06f6127445f88c1292e041c14d829707ea1ff440295011992083419887910fb21e6c9a14b179dae33a41e28b13935a13342944b099dae33a41e289ad099a2264aa38d150e56531a575c77d1061248647f892095c72044a4b4921a9963b5c44c9547135a13344908f8f158e3c9a490c1990dae0704ae98c65198224847984ac3823e5fd2531c11f27c1254632389708b7b25442de86e9147a298c5618cb71c5207046fb8c6511865554a8f873310de38dc33688df179e130c76f4ac38dd228f45618d052dce33d4a8f867500912b0e9df93c3120a49947c54a638dd228f444c970d1bde298c65b8e371c121b5c0cc913d04060f142b4895911865554a8f873310de526c40a863b12bd298e3748a3d0d1e298c67283c50eca547c23d866d02ee05840d88cf51a56067c08491ba94c74efc48284dd1e5916f64a885bd15d62b8c47f81990dae26b426688990a4a1a3c5618e2f14c6574c2b38cc112430f144904aeb91fe2b564d684cd120a5554461852504b222643958ad1159a34bc68493972dce258467d8405110a1304a4b85191a2a20444058391073a228c1288a190192083421c8a8e8b7b25446f785bd135a13342898ad515c723fc65e4ad591fe38f47078ac7a27a0f1489845bd9bde26b42668513120a11ec47f81ff0a4a1cac6748d2f19f6067c10b895309964524be585bd1a692b0e4d688990a4a298c260851894832b44697939b292d28f6339944c932b06f40ff81990e563b2410b4951aaaa20544ca895111fe32f4a8f86750cda32d40248cb924ce067c6564951932a555440a88c3113207fc558951f0c7619d433680491482254451e8ac30b720424abe86b72a812b0e69280df19ed29069cb96e714812ac629289ad099a1cac47f8ab11a2a2b0c1ad83c50a3211ec67d819f298d2b0e47f8ce90a2634249cb96e712c233ec20289e313f12ac647f81ff1bde34249cb96e712c233ec20297a513f313241284995935a1334347890515061d94a8f86750cda05dc02481b100921ba444c868f0b9a054ca8f863b0e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24660ff872b042e255c660910a8d7732fc72b8e510b1a397222dd51f0c761d9439986e90e862324401852508b609545f58aa31542318410584c30dae07049fb8df704a22524437840511be084c89595fb0cde17ac4058805191231fc6aa938902ca22dc3ea8c2c88b7547c374868f147a1ac433a866d08b625bc685445b88b64f0cb738cfc88b732fc72b89211ca10bc634781b111f6200c47f872b0d0614946478d3d1f0e1b5c30e8e6309862344c1e82510d8206e43668fb1079e54f42bf948910de330448c88b713b2124c16d82ed0a521f6c178920720a63ffc87b845b0b061aea4f7c48b110a13044e5847b0bba24766348c61122e2faa2eed51f0c761ccc374872b0d1e1a0c51e86b10cea19b4b4789ef040628643a093bf1a62342cb9e8d37123a16e44b0893f13fe22e4aa885dc943332fc72b8a3b1c6127be68b89051c7d272e7e98d3d227a255c66093f7134311ec7d8499f98b23184b738c1c932f3e1c73196e71f611ece73193bf1fa5182e1be913c842b077c0a282148c131ecc053c6090c16155ca9640019a52029c36a807f000227bc3328d36930752dc3244977940a09424b3c07d16a5252e09389069007067c401430b8a220c2a498cfd31a7a3ffc5388ebe821724c4085461d83fe1b5c30e447588ea25e2098c8930e7e37d40e1813092430704a0a48d18416142c17d48a3839209144c4823b0e1a081c46f8089069a05e2446cae30995212e06a91cf2731209606991cf0265203e47884cd14951f660ff939706e25e723d9c80f2d011d8e8a489d5079e14a23a7c88d1016525a315c1090ada191cabe461d9dde298453445bda5523c2432443a182060e82107c647041d167612f82808aff1caca4487b31725106e9cf841a89ef057c27b434186825cd22b3d437100e507a27bd5470a1e1b34a954481a376483c1b69206871320d41cf884a870700840e39580853710fc5e54107946603ae2028e8681331a3c083809901d6149424589ad05360e24a68868f01d61d1c4618733167a0f644d684cd113223bc41581eb070607fc1ec89ad099a1e444378481164e2daa1c1cb0f07062c421c4c10701320a6c24589ad0a4a230c34780eb0e8e0e243998b3d09ee5342240c1ff090113de12788c32e1a07ac54896e715290e2614d89ad0a4a230c34780eb049e2a2c5448363a9a207ae44c86f106621ccca8f876511de1d1c81f8a190712237c345849103d6169c51f429b891626b426688990a4a230c477868f01d61cac5e78def053604d41ec836303fe1d94a8f9463092207dc0f883f109ee159c78a819f237643dc09b907e8acf07fc07f8aaa89ef07fc395939712c21014bce89b286c70a6c1ec81351bde2f3c44c85250916230c47789ad099a1a3c07587470eca547ca3184910d3607dc0f883f106c6067c87b91bb0a5204dc3b14363826a518c6ff8e131bc20a5c84d91d103f2040c3118e1a853737bc5e7848b05360d8c12784f70f22547c31d81ff1bde2f3c4d684cd1132230c477886f10f6159c624848194d21204535456783fe20549cb81c32dce25945488c3b1526283cac68c530212259cb498c4f275a314227bc2af2dce13da1b1c89911861bc4198d2fb0e66220446f429b9bde2f3c44c85250916230c47789ad0d1e03ac248869b0536093c3b28c0d1816303c1f88c0703e2067c14b920685971ddc575429b878a0f546ef4277869a09420f7c82b00722862075c6f111321d1c0e48a2b048e07bc13b942530d619a4383870d0d9e08ec2ce848b01d618aa04cc8ff0132041c3ec848506620b2c292829b135a14644d6852516ae230c3a3836309220fc21b1c52504b641a426184a704a2034ca3e874f06c6459a198d4cb06610fd614b8b41240d0cc6a4982cb16ae1cac1988f8f1ea63c9c0cf83bf9d0e0df626891308663524c1658b570a4a1cac4d69555099a2054248869b0a520fc44ea89d7133a27242028331033e438c7988e9f052e521492c433198ae3d7c78e8e8f114616f41df813724b207dc88e42cb9dae12145e7852504b60a6c1ec89ad2aaa133441583a70722471c16597871c5d0b2e29489d513ae45244e48405272e387c8718e3c8537306c62b96e718bd067610184cf07e904561ec83d51855026647f819d020e14943ec89ad0ace534444c85670a4a26b44c796d3099a230caa986f10e8e1cac248824505022624740827f106a04540cf809910de21ec44088b105960a6c7c78b811d2e04a47d4837d03e6114c51783ed066220c43e286cf006a0dfe38b823a866307cc101886f033e205439587e90fe6236c1a583310a663e9441085b90c8215ac30a8a0b142610144db93c911a2269c10d842d085e1a6424d85db06f60ae4893437d9702091430781fb1f3e443c3e7864724650cc67cf966b24ce18347d2429b9162220443d886f2da61bc444c87470a4a0a8414d8b9502510a6e40a833110621f14367871311b20a6a198c8150fd21fcc14dc86f1d3e0a5c43a84cb11b6252c74f8fcb03e6114c517834b053614cc4108fc70ad65d8a14dd66b1f820a6c30687cf0cee4c7a165cf311e4e0a861fb938d2ba226d435786ad19a102660cf824505021bc4248827f135a263cb6988c32aa62054266813511321d1c395868f116e1f34239882501321f74c2a81fb041a5d44198847d02522f9c1508fa911be525c7c787070e1a) (ReplayFast.packedGroup 6 0x49745c28b63052e2ce21ccd4c11106230c57185fc871f19c4c0a438b96561f721bec0d91a710bc606c900e85671e9c4c989e284031cac23a41e78ca63a2a0cec73d2ac9046606a805a813302647c884d11e51026626b84cf1e65021638b824280db1e64be385e280b7021410940018232000404c806d11f6079c0ce824f2a3e08041e2805b0566067c22d848507310ace292851f1c42316415980ff169e3dec3328833025e3e0440d91e080b7080424288c9078a093c4cf84c300b508067088f1f2dce121479441e7891606763b2852504aa1aec3b2852504aa221423d84c111f61772036c119000202640ce82f1078a23ec35894a72a3e18ec399872b100601b41c5847106fa079c1df8d1683cf1cac401838f03ce14a44eb89d9080a4f24660913d042629a43cc8b93291207745cc820110e606fc4b341e783aa1334268848303cd0df67c8837d123111c667e860b1ec10e3e1df8c688717200c34781b10a4a115426b851b0d2a485c48b83ef0b8a31a2036d4a710061a3c0d886b12a3e1ccc37487430a4a2324105838f00da3184261874304a20fbc069905107164552036c20b0a4a01b21c7c80309ae14a44eb89d9080a33049fb8beb098625da178c8fb294e1a3c0d886b10e5633ac78f8c4710060bc47998203122e104479484831d050bc63588c4707b2529c67587330dd21d0c29288c904160bc4794806d913a0754a3c806d0d9e414426183ee85e3130c373419d8232026447d84c108f61ac4a53838f1239057e08f914a8233026408c815f033a23ec47f82f0833b057c08c8001013211c447d839b11fe0f142428fd31f0e06747d8447191f611c408c815f013223fc7c3819f090a3ec426b83c50a5227544eb899d080a12641098c8f0ad3034c4d944998922452c75f80f9023e0a5c701900c88e3000404c839b91f60e6a0afc48b023302640af88fb0231057e0af8001013223ec1cd88ff1dd2398a1cdc8ff1e95057e0af8001013223ec08c88ff1fa63d2c8b68ac682bf0e6c000809911f60464401868f036223fc7a5815f078a135ca1f93f682bf14947a58fb1078a51e44a7825f023e057c419900d103648821cdc09909820e6c47d88ff1341101e39c956c8737026447d88ff1a7a245c7e9411991fe34f2000c09902320f6447d861d0002122ca53951f080e121447d83d92d1e0e640cf8e2107363d521ccd68f0c761cac1cc8e311232254c4ab914930161f24ac18fab0d5e199433486a31f4e152c7d043998e560e642388e3e87ff0ffc1814471833a3882203c4c31192121402dc251294e547c39584710fb238840cf897712ae26e4203886f00b610ba203d4a70e66237c3fe825101a625dc4ac8999080e0cd2238c63b1c623d540ff94531f5619943348930880f0e64710805b84e612446f4400191f618741c78803026a14943b282552a3e18ec39986e907b21cac341805b08e21714203889d0a220754be0848324a6079c1018e8712a6255c20289b90f92275c000886f135e15a43548cfd0daa34a4294842d0ea219bc24c8d372aca34c2000c8030e563a1c4ab89f30406547c31d87330dd21d0c09a88b70f9a17a42f68ccb000224822f6c9f500f63aca2f4c7d30fae169ca6a868b272a237a0f3cd171ec23a84208807b03fa07740f38242880f23ec401868f036218ec1ec872b0d2a24647aa8f910dae1014101840713ea275c20881b900fa14a474c8fa1099a0f6c3a8866f0fb648747d58fa7109a2afa2e2c80308aa1a549fb8df7038225242bf886f18ca10142a48213019203547e488111d8e2b8a238c5250995016e1c78803026a14943b282552a3e18ec39986e90e860f6439588c90416130c28588891bd609444bb80d312ae25642838cc11272280c03a813301f251e4a9581b90d8e1b3438f83310b6e5dcc02d94891a15016e12880d310061a3c0d886e71a6217142f485ed29a64554238805a871f132423d951f0c760f6412880d3071e342c0cc850700f6122474c438f84a213041ec872b0dce345c10184cf071d1b9e0cc93f714c225da30ec8ff11f60f6430e86e71fa6122c7c3819d090a3ec2373c48b05e2130c3d989068c3b0f6409a872b0d1e149469e825f033218747e989cb040606c47c3841123d21b9c75f461d9a7a04d4292825f09823e1c30e8e6309865bf43d9c0f9024e1eca498cfa701be3e8248ccf551f22080c53447b387b23c4c7c3900d01a6067c32791cf02951a5667e8d0b033a345a1c5d63f01e5046604c88fb11fe27bc08c838b049e529c22dc485133d0e2e3958c8f1f0e067c1c582f11fa63e1c5ec8bd70de21a3c29281c91632091408e8fb10476262438e820701120a840fd886f2c86228c265438b9e0e0bc62428996823323ec47f89ef0e561a3c292880303620bc408c87430dd21d94a8f86bb04aa2fac6348c590dae101cc1581b9038221bc630889d0a22120c45b8c2d07aa29c463f85a70e2e050c8288243071611e208cc68f0362200c39585251fa6323c5eb8bd91a7a3e1c10186d70f66101c2b4840d0d2a04740dc81c110de01d42a48fb10a220c2c241870d0e3a24c446f811909960d5c1a9805b14cd0bc647d88ff13de1a3c0d888030a4a2324178873308b61aec62c84c309060944616971107e65c0c13991fc8d77547c37488fb100628f435886750cda1aec0ff8919124333f469880df1a51)) (q (ReplayFast.packedGroup 6 0x594402b854311061cdc371889d2fb60e4cb16983103a20da424181ff0e6e149447d8d3d1d7e0f5419484cd2eb65d94464887f0a0a237c25e87ef08ed0e66a608399090a5f6a1e1c52516460f0c1ccd4c12ca2015c2a188830e6e1b8c34387471bde55544619833073244fc2428a6d100e562437089250bed026647f8e5f03fe23ec80789ad099a144c7a383c501320ca69c5914285e300040498175065223fc178445baab65d82178c3eb298214941e1976905e2116c28e88fb20363e1c7d88fd307ee07c4945445b87d6116a178c3eb29820f0cbb4965100ae150c44187370dc6149412c97db092611c428e907309960bc452f88b72532226c44b9395109a4a6a238c3eb0786116e0ff84c304a25da447d83cf07023ec21f5d6510a86530444187370dc61a1c3a38899135a5554461983306d222dc3f4847307a608343c397db092207a42d18a3e87a7129480d43298a4a0f4c4f2832887a723fc0ba89ad099a0f4c72f8fad03fe0e041ea847087a723fc0d8852504b23e0c72f8fad1a7207fcaa78381032e1b7442d84931ff61f6c8f9417591fe11ec1578174878723ec731417582ea0ca647d900e82eb05d4157c445298105d672f8fad272e45244ea848b135a133429483d509122442075c6e3116d03062b9857681270004292809302ea0abc06084992ca2220ca538b1d0e66547c3a4889d08f607549ed836905e2165c08d40c189325304b2880570a92064c29294a707a6220c58e951f0e661ba43a483c3035a0bc4a7d88b7112203ac47d80c11a2e342c67e83d90651030631d83d901820fac7d3872d1096531c07c84cd273d0fae19484cf1ef614a439683eb13b9030631d8fc901aa177c0608fcd0cd23f0a075c8fb18d22fac6308c59190a07049c8872d01d62702178c8830aba0bc21e1c4990a4a530426485fc86db034c28342afaa3e529c2ea82af299611ec22d8514855f116c23a85d52a3e18eca5387650dd21d2426b8899169226b4aaa88c306621334117822d046220541e181b1055e0f642e28ac51a26341c67383f70a521e444ea887b137e2724504812908ba500424e8d3306da27aa2e2c7332a3e1ba429281970a52275c4ec84051982084c0ee80d5026e01f4201903b0cde223436787f1177e30e2157c5d519f23d747a882af0406070429489d713b21014660829d2826100c3378f7088b7547ca539493098223ec39984c308b511d623a8ed70baa529ca8f84d708f6145624188fb0c7634ec7e88f851d7a080c41c807b08220774396894d08064f7c332866f201625c47fe44d78baa547c47d8faf1a763f441ec84cf0382080c29489d713b21014660829d2826100c3378ffc88eb130476b951f0986529c39988fb08b7175412880d3079a18ec69d8f85032e03044bb8ffd12b219bcbb68a030806402c396978c87a73b5c39786870e9222649ec88c3135a23bc116822f0fe25bbc38f437d832e174215ec42d04a726e44ec417591f6024c000837d11fe14940ba8253057a53040c98fd3191e5e242428fb107a60ca62678529298e275437b8328857b23fc29282532ca2150ca60819311061cdc3a48fd3191e34f426b855d303a3ffc03e86dd057a3ec423d82f18b8a223215ec203099e574c20689471292330437b89c9080a2764a0084a3042614a47c3831f09923c4a129c39908e905d615e88ff02ea122c29289ad0a2a094c2668ed70baa3f3c1ec8f471f060fdc29489d5137e0bc20bac5d511fe14944d6851504a6133476b8fcf07b23d1c69c82030a5227544eb89d9137e1014660829d02ea100c22d8f828bd3080c20845dd82065e54294455fa1e607ba1bec00109320df22adc6870aba1cd49e7886287a70f4c2488ebe86fb524c15ec8ff201d024e47d80928133121469c40938d620264000837d11fe2f0c3a4900f17ae4024a60872d032612647e98e8712a610144df89d709ae0724248824518665e240d384851d7e262404980891f62406c26683f70a52117415e910889af402439694c103263a1c20289d712ae33044a989bf2ca2015c44187370dc61a1c69e84d71f0e58ac0ba81871f62227445b83690b46159226bc47b1f62574c267949f0a52077415e84891d7d126644187370d0e1d2410588c909a2237c261855a82eb133c0ba437d81320004292847508061cb44d685150a4a524c12984cd1dae126447f8f831f9e3d1c1fb83c5298e0df4294449991fe1cb44d684cd1f9e3d1c10183c520fe03744fc4475918622643a486870dc61cdc44194c12ca244fc45b85431cd211142d181c909310df64ea8197137e34e4178c47508b902660008ac90b9a1d24292837d05e21a1c371855d0e6a220cb28981d1786157c26884d7111a1c742e28491048a2b6424280988b8b231ca6088830dc61a1cb1597db030e53546aa87bf116d135ea608193303a30cc23d84c904a223fc69e8fd31ffe3ec426786dd079e29ba268c749041623242f7437d8a4a2264aa3839906f91266bed88c304fa2264aa3901b11de1b8c3438749116e58ac8798493040e3b4a1bec8992a8e2b242e6852501b23f3c76b89ad1e8e133428a83c504a6116c7c183f70a5227544ec89bf198205d422e837d08eb0a5c238c4911d75116eaaa8815135a13342e680d90992094417b92a513aa26741bd829709123aea1dfc26b04da0ea204cc7490a4a146c04c97490b6a) (q (ReplayFast.packedGroup 6 0x179637e9569218a1792270c2c725d1136e00084e109b63512544c001079e0f645f744b587ee5742062c4b501892a0e88b90fb0846003a30bc11d2f7d12ee327980a81f7070426783f72722117424e86ad0d6a548459f86171be203ec25d41478282051c8704145828a4532540d0e521de0c948734a718caa31b23f4c8a52f711d7e3f4875e94df080c5404a1994322c02535c6bf0d924bea4cfc82b007209b44cf4a678922096252fc00111fe35fa52bc25902fd292e3c98210832b22640ca418d831a105a521d4d510da4e52453cff3114d28660008bae839f073cc314931b03231cc47d8c8e8f97006420b4567800223ec47f8dda873724c43e54395901a159a038c39b143101be03796bc808b0e54022406f8f865a6c038806e85af005416b433d81720cf4adc44b98e3e12e4061883480d331040008bf080cb01940344a4180965cba51fd705011128f644c9553072223c251dc70b1d8d28ae1ac8cf094333cfc47c8f3c93eb23fc6af49ef8e3206aa4f5c1c90485277eaaa83911359265e4cb80011d5623e4756475d9e7a00046bf406f80de1d724eec7a528711fce3de8833105e14d43f995232871272e32f8b8293831bc424949a191de25f4c1a41918d0e06424cfc39d0311265eb468d5a9327329c03e8dc692ef36ec4b8c8f91b7925be3a492b492cf534c1214551838615424a2c5132e7124c635f88b6924b1aec66249218cc2195432d8c76923b3e6c79e82971d55246e36b8eee92333a0475583c11e79245e7f18fed0a963f6a08ac11507b20f5c7554115822a31ca425d7691fe213cc7cd406b9aea212c6d2404580d60112488d7e31b79230646096f51b62136c6ca48f386360fca460cda51b7a139c6cb48af915e35d41ec8bf0915f0f1c1e28bf8914f56947fc8651200522363288c8291131964639487f9fa63ec42718f4a90c7218cb5080ff021231ba431cc131c8a040c702437586ea3eea425c2f70b2920e607f81011af520866a58d490a96353a3d9c7b31b4a13b46de481d97f204046db47d98ad637c23d9c4e109a636c23cbc6bb17c91b9eba2944a8c5f47a48f1832b23e902fe05f85e68c4f0664395840518121b9a18ec7970c4e0c74317479fad56390a3c8c00923e91dae3c997b4839b07fc0e6475184e60f2c19a472f8cce1704bdb94708b7f16fc4ac47218002034c06e8c6c88c3109c23044ef902e13ba373c72b0d064f2449f85690b6e55ea36fc20304010e6644e888307311aee35d8c25010231aa35dc07d00f63a8a354cc7500f63ab234ac819102e3ce2339d7151f6d194e44181b08c7f3304ae6463d878260ea30ecf4f09ce3d5a305c7390cce5374bff951082cf05ac0b381fa8bdb00e408f8b8a8bbf03cc39a964885ff230417f84a28667037419941c585320712199c801066513de27b812c838b071423145d1863e128a2e2c72b0e5a100a1a5c34b04a116fe50185e08b4717041e1953a8b1f1b7c3978a430236501c3d182f281e31b7c3978a5701e20e4c59744758e2611d20adc73902b50f8e27f83e287a710ec1e9420d912e08320acc51102b115a63958b92819b000c6dc4033806603321dfc3bf2fe115062a085be8aa313944ef451583ea208226ec7450b1d135e3cf8be688eb1c2445743e38c7e0f8a228c66b1d890a961528451165511c6a64883088bf145c0c441cd900218f20d4c07d0a0d04960d481cd0a2207c4092442d903a246a1f2d50905090f0e3a288a72fd50a160e4824513120a1204cc1c1112622f44df89c912ea118c251809911cd0bd61f28250831315444794099852a0bd4bf6409390de10b2000c093013200041e1818887331054b7080570dd20e621e1c485110622743748525082a5b8402b8399928a446445b82550ce653ea0c4c099000238640c4438189b20e020c4c09900021cbc34386e90e86024c29287652a3e220ca60965103ae12ac12a84a100ae0fac2498a3d0cda05dc0c495890aca297c2f7876b11924f4428e968f0653323442d884926f9000604c809300020ca437487652a3e227423d84850e6614941cc825503ae19b422f83c311f607fc69d8f851ffa06f40cb94ba878707fcb868def1186135c1e1939d08e9117e65d8e1d032e11c4b868def28de383471d84cd078a531a194c0990126000422f84dd0652093c2ea981707b207fc47d83811f5d0ca612785d507b207fc39987430a4a26b446183290a2a146459e81eb07022dfa28ac3292a3e18ec5e783d903fe14541c08f248a2b07fc2b4903c89bb11c412785d507b22c7c590951f0c761ba42928899135a555446181eb0662133428c8e0d0a521e444ed887b1272563472c81030266130c6fc445f8132547c39987650dd2024c0008525073209540eb8a3d0cda100c22f951f0c7623ec26e98171f5e34ec7fe900b03861b740b2939d1d7a12247c244ddaaaa0124194881509ba341c6938d33272e1416a9f955c89bb07fc8a1939d12ca3dc47888f7c89af349c699862b19cd11d67b88f7d0c563c6a22fc6e90a4a1d9412a8a3d0806547c336873303ae32ec72c845f08e323ec730445f9c9a1b74aaa8049102a117ca58955c8787134c26e8f2e87331c8439687570ea6334c2014329899a134c26c92631f190bc694f9249084a4a2a04cc09300020bc447f809882eb49ec9448425248902660ba8099090a0f0c29283992982) (ReplayFast.packedGroup 6 0x20541d285172a0501fe00087310dd21d4c3ab82550026088ca4993ad00fe2b1c5fa84cf1186012476b83eb09962fcc45785d515c614a41fb819b10de0af203fc0010026226439886e90ea61d5c12a8223292657ec9d688c3135250dc0248ed7046220541f584cb115e06c4571974f00fe032c5a28dab15ba3672065c0011ae62b746b8407f9b82369c6cc8d891aee370c1fb8103033646f2009c7310dd21d5c12a87530c7657ec9d681a90026032c64d8be51a3234746918cf10e7a15b440b807f1a02224c5cb8d0d0986082c26882511a3e0d6406986830daa084c4a98a09144210b430d81b9114239da03fc6e92bf6004c0d480cb1a3a348c40b8cf1275a34645f28ab719361cc43ab825500721d4c31d8743113a075406884cb1a1a06fc68f81bb00fe120c49241bf8aba220c0c8861915c506ee10186d5305629a44378957116e27cc73840d1907a51e44b98932819700041b6401383521cc4374875704aa1d4c31d95fb275a11640008013156231bc63a8c4d0dba15b440b81970672316c44e80cb158e03441fe84830f2d0346437888330561752065c56d000251e407c861b141a27cc4a884831849004e39886e90eae09540d484590e960004afd80390ea618ec9d680cb01a201f40df84cb00263fac7cb8fb72b9e3d9a009c07d00020b645da8bb91f3a3ef47b689010382080c0cb8b6113a606ec42d801285b315b403e86dd0002205c16c819706722de42068f990aba220c5718a1107f910362b6807d08190ce639e86fa85b3000430e8f4f1eae07044498203117a239c5678a771ed227cc6608b70837f000439886e90ea618ec9d684c309a209441e880d32fbe141a068c0011fba3e4c7b195cf1f6623242688a8b1fb1032e39886e90eae09540d48459000257ec01c87530c764eb43a1889d03aa032c265881101a201f40df8ba51fd63edc39f8203117a164c2de80f905b208b419c855d110606442f78619a9aa1f0445b433980023d9c0cb83391fcd16f603e814d07ae120c7534593800224d449b862713e633045b88fe6837f01f436e80cb113a000439886e90ea618ecafd81bf032e0ff443788830b7a164c339881730563fba2dec00101f2040c16c85111e56080c4d78f3a87fb1b7445b87cd142d0b660ea95fb275a1d0c56841bf83aa57ec9d687431eda205c2c980f90206260c78c40d183521cc4374875704aa116406584cb113a00043a9863b2bf64eb47eb8fdd1f663d8c40b81bf05b2034424186ba85b34eb4afd8fd703aa1d0c07c810313063cd2068c0d1029906fe1eb80fd89063a8a068c933126a282420282d90c31032e00087310dd21d4c31d93ad0986134441e8251126a034c20297df0425004e03e85070196034400981bf01fa3bb4a5a8648837706ec1fe8eed0d0a252222cc1a90e621ba43ab82550ea618ecafd93ad08b236f46db8db317f21cfc2b686dd00fa16f45888d9709a207044499521019a251c3418a208b7b4eb46d9807d0dba1ba4afd8db712221d0c44e81d50b7a132c2c980f9020635d44c1c51115a116f6261947904a203e41e885bc88b306a439886e90eae09543a9863b2bf64eb44c1845911822c5c1ec8ade88b3130c46484d1151223ec6ea8d931b8e30144c98da31bb25eec39e856d0dba2b7ca9081c10d062aac4a3894916c2288452a89b71082224422c809312bd260e0d487310dd21d5c12a87530c7657ec9d68743113a07544c184cb11f637546e38c0513260f6455589d9126e14a432484cd01f22b4612187170e3a3a34571843d08f12aae4f98cc116e25eec0ee49838dd257ec9d684c309a251e454480f911f637546e38c0513265eec4c146fb8382224cae6894714121bec51041a98e621ba43a9863b2bf64eb4260847b099209440d48ad100022f9468c8d1d1a46343468088170ada2aac45e889311ce29d453c8405141e5f3c1814ad199360db647d8ca68353132423d84c10e621ba43a9863b2bf64eb458c800103522ac46378c752bee2b1c62d86dd102e15b445e84e7161d06a600084c904a21cc437487530c764eb41e880d306da3f7456881a886db4eb439886e90ea618ec260847b0992094458d81c101a60f4400095fb11262c7c03e836d029e2b547f38fb91266205c45e84e71de12c7e44980011fae3ecc40b8203117a139c4738a75080a3b641098e731fb12c6e1e880011f263e2403e83ff06da1cac7cc4b1991822c445448adf162f23ec6024b11918236f44888db71b6636946cb873f0ada1b7445e8b0f8382224c4738a7714f224f450786fa95bf23ec6e38adf1b452c263e790fc86db00041b6440d83321cac0ee840d1daa251a545c1c1000237dc545886f01a62b8c2ca436d89925ef42ca819307a20db241ec001098620f4a3c4add8382133c56e4b0183822b5257ac8bd09452bae362889b27a12b66b4283ae95ab1b5c0cc8cd704252b460c981992f7a3fba567c6d71db2066466b43ff81a60ffa566cba100022bd2565ce470002353a563cc6300022fda562cc1300022fb255fce4100023522558cc6b00022fea3b5c3d101a647a43b59166921b243494a8429248d1a5634a9164955b43043129036858f441c94182c724892aae68684e71a012a8e54896891f392a8672384ed1f712a465928a9083a7584c0e94a9583822a2a549ce451bea3e5a548d6751c492a2e0cc965d2911)))) (q (q (ReplayFast.packedGroup 6 0xbac40e87012ee102ae245808591f62fe43b2951f057a004c64d82550156369445e812f1b0e0db40428d971182224c0e08f0b138e39ac0038a771dda239c0d48db2810b361c1b68c9b2a3e1ccc44e80851b6601f41b980cd11060da408d408583aa227431d86e90e8619a40d484831b6e356c2dc807b03ba251c4a68a09127213bc30a8aa901f215ac6ba86cf0a220212097c8fb057a02ac6d288bd19362fe4a8f863b08f613246cb88c104a2224c06b83d110020bac6d9807d025e24d449b89ff13e6330427c8b7101990bae40080d72a3e18ec33481a91b6e239c2dc8a7513fe5dcc2f087290a92594406640ab8eca09545fc951f0c761ccc37480130e86130426184990416361c0798251019a06c41b680d707a220048ae902322aa1faca8e83f3102602ac2db8a6b0f522cdc17585b11b650db60c994c106b106fe36e81be85b301ec2418d60857b004c6da88fb1b9d092e0ff8200844f1a3c000819914550896101822084471fb43d342218a9606642b493c513c1083e2b68a72837f1ca40cd854b289e3bba0d4c669122104c60ff8586825f01f4bbc41018d0e1ccc3a184a1082a237c00c88070bed01264f48dd880274eb4398801330ce3b84a1286eb2bf600e40248001020204c40978ab115322b1c0d488c303d506a66378ac500d2218c0d4412f82620404024800100261bacafd80390e625094770812f174a06fc2428012825f04040248899041e07fc09781010e62004c375813100920004afd8039284a3b849d68b9d05b1083e09881010092000400986eb2bf600e439894251dc22c5416c41bf918626b40f5851882630404024800100261bacafd8731284a3b84c3393ad119e04c45588ac518de07fc44c8bcf041d04c608088cf1bde012400080130dd657ec39894251dc2619c0988e451f2e2f3c931955303fe070c4318f39099a20541108965290218f42488ea68263004c77087310dd6012400087530c76088c08088cf2aa6205493184cd0e62004ca1298670092000477086eb2bf62f3c43193ad1bde2afc7128e052552284c4d3863d09223792080c0490002004c37595fb0e6250947709867026204045628c6f18ea2b1c40b88bd04960f72080c1310092000439880130dd657eca128ee102023fac7db8e451c323f9c39584851f2e37d45858961037e3d9a080d3ad00263b8439894250dd657ec3a9863b009204c4000822703fe0404099859509920af42428aa3286a0894a2a8965141e4aa4a8d8673102e1bf47b689091f390af67ee86b31f65089e0098ee10e62509402480010262392c7198817117a3864565872b090a2a447128893172e239c70b8a75037f132420283030b2904c602480010e62004c37595fb1dc2619c9d681bf044e2ac46378c750ada38642ea86830daa04c41ee4227809206fc0ff80010e62004c37587530c7657ec77093ad044e3fac7eb84c3098238642ca8f671fce034c1e88683033e1b542838a590b0612140988f96844f01240df80010e62004c37587530c763b84111c133083d06fe02480010e62004c37587530c7657eca128ee130ce4eb45628abf1c8a392c40b84c31192130470c85951c2e2b2c06983d10e56067c36a85070426255c4ac87c929361a5c351886f0b122554a4b404980261bacafd87310ea618ec7709867275a088c15e804917f236cc6db881d1132089c0df8da4844f37bc46783a11b2d012615e822300261bacafd80390e623b84c3393ad0092089c5428bfb17fe2fdc44c8205118607ac107422780920af400986eb2bf600e439894251dc2089c57c82d8844f0af411180130dd61cc43a9863b07b2226477d89d5162506fe102812f91862502024c2bd04461cc400986eb0ea618ecafd8ee130ce4eb46f788cf00922fec5ff8bf511322f3c0e180690c5604241b64049857a37bc11180130dd657ec0248d9d179e0f640e184d910724e2c1134049857a088c39880130dd61d4c31d95fb284a3b84c338743020206fc1ec89330296130c1288bcf24c604bc1f784a7095247548218327009247721d0c1c312820db637f9540857b088c39880130dd61d4c31d95fb1dc2619c9d682bd1b6636dc40e8dbd122215b430d8a1312d2289c27984851b2d0af6009873130ce2c5c00986eb2bf60db40098ee104460af41ec87b30976521a15ec2230e62004c37595fb30ce130c1288b17079a0af41b6c8fb1ba90af608088fb090a368cbe2938b2f85088e00986eb2bf600e439887530c7650947709867275a2b146a38ad71a9a088c15e82d991860d8c4d642bd91322afc2b68d4707b22f3c931897d1a82133440a85dc844723ec6a9420f8c5601a2099c10103fe034c85d8132837f602cb188a5c8027190c00941bb8152134c3b141a9841e54fcad040d1aa4e257a065c513031101feb478aa2809317aca8e40138e621ba4b1787310dd21d5c3a993ad04aa004ca49822300fe032c64d8d191a1a080c461804907d6132c6788d1f2abe2b8a065c7310dd21d4c11194932bf64eb446180491dae0fac2658ae310de032c5fc8ab1189a2b1c2ea86dd3055032e06881a90376080c4d78fe701963cea0ddcfb701963caa0d4cf931ec63f640e094f881a336dc6d98d7501970f1c40d8b4480ff004c39886e90ea61d5c12a8223292657ec9d6800100fe32845ed8c9d1932325c1ec84cf01963b5c1d08c928197) (ReplayFast.packedGroup 6 0x3461b88df4818b01b4399804903ae031470c87332eda53f439f80010026171406884c301fa03c45628c4d0baa2b1c63781ff0d06067c45e95c31d0d03c600980010e6653f4bb680d1098603f42e2803903ae547c31d86e901e21214054819f048639140988f9681fb31b47218fb50d663f7a068c0130b8a1cccbb694fd2a3e18ec00085950e42034407e8ac5189a175463781ff033e16e4080c801309d03f6009951f0c761ccca7e976d0002165406887210b8a075c24280a901e2067c109895312b2452450197730b722a4a078c0011ece213c70b40d1800231b472181331fbd031603687330916075a036d51f0c761ccc02480010026529c35880c501a201b4b28888329821264078854900ae046c0c985fd29f60da444e8c3501fa040406a8c4d17ca2b1cae78c5a8203084c4ac8a030bc2213442a883b236a468c1ed853481fb00047b28d1b1f6a573c7ca406d81a21ac4a5380130b8a04040a7812f044e01b41138001023234647b18fb30406573c20880fd1f25053ea5386b10362004c2e2951f0c761ccc00087431192130c10580f30b2a1c8409782270426408c4ac871f1002280cbc9406d958e1b7c558405b8002089c02d82131a323f5c4ab89590b721f24501806c8203004c2e2951f0c7600046368f651a363f541b6807d02021654261869f1f69040639083d10a0d034635894a70002004c260847b099212ac2ca872101a204045f285d5158e08945584101a94e1ac423d872101a21714260951f0c76000433d81011a3e3f647dc83d100fa24ea080c73f00021a0c08081990dae016c1098fb31f26254c10188bd09ce041444981c112ea28844fd8f3511ce15ac2db81272afd04060008d191a1a2004181897f09f103460008c6d1a36100c7ea8f9500fa2c02062d4a72a3e1ccc02486e900265db401c814f018a594444194c1093250cc2cf97db0bfa22dc5088100818b01240a787332eda1ac4a53951f0c7600040d8816f018a31345f28c6f102e0db406881a9158d0346399976d0d62012400080130e86130c10580f30b2a1c84400902322be45741c393d0818b05bc024814f294e06c400985c50e665db4a8f863b0002034468f8f691fce065c40b80c51f7206a645e82dc81a303540a787332eda00e435894a72a3e18ec00086e9044e084c4a9895712b2282466087c91406526c0d480d1048634747b38f9704971b5cae6424381aa084c4ac8a0312ae1f244a98a090d0600042dc91cb0bc615243fe881710aa37c4283856b0d5601d42d886970fae1f4c43788df117253540ce82031711034611380d5000222740ea848301a234747b38fb70bd23a9a068c5b90bc6205c42a8df10ad61aac8b880d083530354399800100261d0c46484c3041603cc2ca90231c021c7a0b7c049029e529c0d880130b8a1cccbb686b1000231b47b28d1b1fbe205c1b680c51f6a080cae784111f2a120c75240c58d621ccc024800100261d0c46484c3041603cc2ca872107a2408c8af9155018a20cc9e8862d072212f43bb94790835053e399976d0d62529ca8f863b0002004c260847b099212ac2ca85c50e42053c0b785d51fce3ee440085b914dd05be39f80010d0605bc6378ac70b72080c45e95c113c505be341800102de0664109895914065e3454a8f9682df1cfc0008d1d1a1a16e410188bd2b820c0a0a7c00118da3f7c7da8f95102e22f4273830311263bc44a9414d8002526463a412f80023da468f85d51fb201f41be410d800238941258f9281f700047ca95bd1c8502a60008acb0baa100c0988f988093004c0248733049e1ac43b2951f29fa18ec336817702e603ec6de8dcf194e354c6e38dd5037a1b740548d93015606fc0b281e11bb235844a388830732046c2c789bf1b465f141b482951122118a054c0490d62093c07d8d53194e36f4260847b099223046d88d6d0ec602a207dc0492a3e19b4358824f0e6653f400988fb1b6a326c6a38db3122236dc36e955d141a284c66089692a6a36942608d8706da5252042d7850109035e1e880d72e8e40bc3f58876810b54dc08682e280930af40428c051b7a0f6402494a71c32354c6ec872901f6368cbe2812f256236c2097c3d9098609441c085290dfe5dd44eb40fb890a01260428dbd180a0f643b2951f057a329c12a812f1b4603ec6ea86691b8e2b746d884c1093201246c940fb810a36f465382bd0eca09540978da3180a0f64a8f863b0b7205346c980ab029e36c426588c1063614a44ea89d9137e27245048cc101f5053e261849904a2376436b87292ba6281cbb9414d810a36f415e876504aa04bc60283d92a3e18ec26084c91182094429480d71002275c4ff97730bc21ca42a496511bb104be6538c0507b2547c31d86e90e86227423d81d5015604bc0ee8947129a330450493df127227640a7814d0a52032406b80f9099a094412187170e3a120c36783311ac215aca6c816f1b8e1b74a62416f8dd21d0c44e86cf0ad62c14583951f0c7619a4bc585a70b2e3754a678df1100e2104876412f85b2329a055c19329825eea042c76511f6021451480ab1b0e04bc2618da50f6622f410284851b2e0fdc0b7412f91f602ac6c380851c3203343b28a2917f2547c31d82bd04a2035c40084851b2e224c27981c3025e36cc27c933713fa28044df87c908c225e2097cbf907a2035ca8f863b0cd2)) (q (ReplayFast.packedGroup 6 0x3fc0a783f7280255a43fe809311bd053e0008d0d04963ee207fcf231f2e03fcb49414d8002313478c8f67078e5272098c5c500023d9468d8f9508063ed408dc6d72b9a2984a3b411990b646ca086c6870dd6440c31d873330ce00043a188a52e1a51bcb898c8b099a20542b586230f8a19ec43188310b2e1fc4b6a81fd03260434396821712a6452450481d91be23912086cc6d1c865c947ef4109800234346598d1d19c2080c4074103918600047b28e171e323d9c0ff880e8203000470b890519e103fe7cb8c5b02063c8a07ecf67189a040c78c40fb83fe00041138995042e3404ad1895281e300047b28c6d1e6e100c07f81ff14d20dc40ec40c593be0fba034c06912da01a405480491186004c399986729fa554ca8f86b1102a19b40628db51b0e0db46d98db724ce033406bc39907d50316034951f0cda18ec3b28177015201244619553102a1ac439994fd30ce004c07883eb01ae327c64e8ca31942152caae86d50e52031206bc01300d21cccc3394fd0d6202a402488c32aa62054a8f866d0eca05dc07883eb0c7603ec07e89ad099a035c08481011ba236b46e185052d71040652d8100821336a452d840281af004c034873330ce53f435880a90092230caa988152a3e19b43b2817701e20fac31d80fb01fa26b426688990dd20cc44d984c3179e0f3c536852911be2754437914901ae25ecbe18d7d0212374207ecd4b19222afc6a687e3159503ee6c58c951b1236346c787290dba152caae80c5818a282c3fe93c91dc6237a078c8990dd2230c6f7970d073206c40a980f101f603f464f8c9919263284102880e81fb06f407e8a5b1b5204060df8da681fb35f46e88dad157a370a07dcc911a82208456583c503364862078cd431b0a32546c48d6f0346363206bcd451b06325c4bd8d9e80d301a43aa80690152012446180130e861ccc4d980d7167a03c454289ad0eca0d8c12a40f18026012405488c300d226cc06b87430e662cf4078845501f62bb44d687650a3207ac12a40fb88aa1d0c39988c3167a26b43b2851904aa07ac56b80fb15d103c60098049015201a44d980d711861d0c3998b3d135a1d9412a94d12e1a2b940f540d7a94e532c06b8bf917ee2fcc5fa8bdb07d63b5c26781c10baa22bc0cd86d7294614a206bd4cb294e1ccc46180d701fa04040788c9b0dd22264aa983eb1dae0db432c81c1102a033445787290dae54f454e81e081e30404a6594a70e66230c3a186e9113226b4aa983eb0eca547c76b8b490662133440a822f0c7622bc29489d513ae27644ed89bf14124f24660949b01e2188c33486cf0d16257c094886f15e223dc57e40f181e21ae435686b51be23284ad78dd08203529c39988c31b0e361464a95531dae19641ec84cf102a35bc56e85291b122754bb68a092e6e363207ecd8b1b6a36a464f83d9099e0fac0e08529080627640cd86d72905035ea6594a70e66365c6cd8d83192e26b41f58ed707b213346cf852913d227546cc8a092eda035a07dc3d9256103c60788dab1e163282078c5d71ae63c2c64940d79b3a175c6b840699bba0c6c05480491186004c26587331bde0b5406b8a87150a2fb45fc8bf50dd222644d68bcf079e0cc42528069041a1e240948bfe81af0c6c05480130092132c39980f101e61d0c5e783ef0dd222644d684a901ad03c618d804900262ff41e880f12de636d2078c0a9009226b426680130a4a132ca498def179e352c6cd8d792716559a06fc4d31e4103162a58729041d02a602480130e66230c4f340858e5a037408040499bba0122036c0f3144a094202dc0d30772459a024c01300920004399951f00b63f94396806d1c96021433a98670cda3f746918feb0dba16347f794c103262bea042c0490002016c0368e4b03fe004c7f287650e6631d412a80d5109e0a7470c8feb12b23fbcbb68a031fba561c27c8f6d10025f62036c0130092000402d8fe52a3e18eca5386b11a4631d40368f6d06da05344a9895712b228244f98cc1140602147ee807d02322dc47f74085800231d406a872d2a3e18ec39986e92eda3fac2dc91cb0bc6152442a883b0a0e37c403a86a90ad6606a036c0130092000402d8fe50d6231d406a94a71a4611ec2558f9d152a3fba02dd51f0c761d9439980490002004c3a1806d018a02a4c3381770cda021406f805b2ca2220ca60839900ae562408d983129f6237c1b48aeb11921474548832880b71cb4000805b01e2347c5658f6915424e72078c72d0002089c07881ff040234647d98ca91ec503c67228b4b157d016e39680011192130c2ca80dd00b62b2c7ec81cd1fcd037e39f951f0c7600047218d1b1faa3f7c7b281ff032e06f436e856d102e0ce47ca83990b8a100c9ce82170d06238c6214085aa3e1d94054816d0e66619c062806d0092000400984c108f61324255851d1522165404280df01ba46b43cf81ff2f4a254c8a48df52286340206fc0011a3603ec20140a980da1d9412a8e1901fa012403680c501e200040548ac5189a175455881ff01bd02a607e804900da0314078876504aa004c2428001015204340cf8f4f0262385a086c0d50002084c08c810d12a6572472040fd80da1d94245825481e31d9412a8001002631b47218e1903fe171420180f11eca29a44a99149090a37d47ca40f18002004c260847b09923ed47ca85950606) (q (ReplayFast.packedGroup 6 0x46c3ae88bd0e7e080c50c81770e7202047ed86ed0a063fa440b88e714ea29dc53c893f0c4e24f4a4d861111ae202c4028d5512bd02ce45e82031092239c53a840528aa174410d40818b9a004c262806b000213047dd81990dae1cac34181c11126139c45e873f04062eb4244945d1d56100404087cf03c6251c4a4894d139227ec51093c9130a128c3f380b30a821e643cd82ce81271b4c36d8ca280d723fc2458093098a326c47c8dbd00d6351c0de84c1098a024c6d28205118613242ca80d717f20f443308885113226b4aaa84cd102a5ae40db8965019a526c39b86e312bd01ae262809311f236f426480d70026097c260859517f20f4406295551dae5954035926881af122c04984c501ae36d43928c9b0db613046d286550e9a28c48a488f91b7a230c0808d471dfa5ae46cb84cd29fd0406049810081af024c26281a91a8e035c4618c9b0982369457689ad2aaa1d3c26696b908f6452428c8a31301e07bc6db820d0c9610ecad494c1019906a604980d70203230c26484c1098a555476b827d2caa01ac24481a881af024c26289708127083c04980d7098a132424581008127122c10b8093098a13242ca8013037e230c3a784c101ae13144d684cd08f614640f0895322923bf4b5c8d00837f24c40df81a2842f024c06b84c509921654609848b0cc229f465940938126083e06b84c5098238cc39388f91f7a26b424584cd1a1a29344828193040353047dc41fd8e725e8430585792735079647c8e4a8127122c06b84c50992024c080c7270b2a04044d684cd03ca254c2029149146607f4af994910caa390a0fec7271966346cac186550f5907964f180a91a35040639381a301521014519949111f219547f240938b9a035c39384c1098a221408088c3135a55543a7847b0a32603c0f084051466024cc0e80d9086256a487981ef0c962e92049d7ef2922024c3a641e1aaaa26b41ce89df1186035c00984c504b2080c39384c90b2a02a410c8ab7019207bc5478439041904062e680d70026131412c87270992165426081e1034602a44a98957080a45246608a33292218ec0f297ef303a11ec06c8aa3120a04020f2c6db110a035c26084c50242170431996170d7e1b2423d88b70a3a2a8cc128489088626c492e92492be607040f282b91bc9078603881a3015207844a997ab1c95068e47c8d2281af122c26284c103463434264859511f23ef44618ed71132555413e8f2b102a0eec06b863b03ae19845ae40d78e4e1314264859509825244519840513fe035c7da80dd2f4a2004aca40d7a92228dca4d88850982131439c895f0dda122406b41d783ae196c7d941cd8e1253c20dfc66114f9068e47c81a30e4e131426485950982004c44280a912a610144ce8a33292206fc12f97fd039a3b5c3308930839b221426284c90b2a13041f781cd00d20654a3e87db0bfa1734c0e8cc723d2066406c41bf8caa06fc76b80ff81fe3f920dfc595037e3f9479b88c3135a211c42f97d505ee09f4266837b032a3e5414b87db1d4906fe2ca873901fe230c4d6955504fa525cb2a880503fa0bdc0058201023e51c49d98209045a196c0df4201afde20c43de819483fb196c3258f3527523ce207fc65b0c9603fc7ee41eb8bfa5302054c2030e4e278c05441e1917a080c39384eb25260acc4e8895b0153085ca6180a88347131447c8d23118609f426484c11dae5554b2a81a283b31a0c0cc85691442160c0ef41d78c9619547db93a91f69073626284c90b2a13047de8f3f05ee11ec28d8f9d108a58ea080c64b0caa04020dfc2071f262e7c5ce81051faa298c026857a820b195408241a99b2e35d42ca82ad07da2d346ad41a3898a130468684c90b2a338417b84891a0233842ca82ad07da2d346624177960600045d9416f9f3600046d0414faeb61354724414d9aa60004725412f86362a3c2f387b08237139c44988bd1032088a086c3d100fa197c1ff41099c9200046a84103931217b404441019c8639d472240ffa7523faa07dd21f26be1a449b640f18da65a5a003ceab0f9e020436e8f9b03823cf448e891909c60b344c08987137e001c4fb846303c61ad40c981990b223fb42a486a481af3e2474d83671f6502a605480d88197032c47a80388153080c5c340938db23462034d65506221b344d0404994720e12009cddd00d2012400980a90e66547c04986b1049e53f433680d7135a133400085c501e2040c08080ff273a03ec68f40ff800203fc6594101800204047b4410381e217144d684cd1132230c0008def2e1a040c084939d01ff2b2c722858d157d03c60008d1b1c862654201409380d2012405488c30026024ca5380f1021a0faa078c0690e861ccc02480a91186004c04994a702362cf44d684cd2aa6000407f80f10a3220ac0f58ba5162a213c54c411b8026012403480a901261ba446188990662554c4d687331366130c25380f3018a29b421f84912e0503c6461800117462b3472181eb01e103fe0548013009201a424280938eca1ba446188990662547caa989ad0e6600043a18255292609f476b8b49045a0fac0d88131012619a430f8153025e1c7c113868b20b204a42a58b9c81270fac09885c51186554c40a8001029a024c06a8c5b17ca2b1c08d85d4812700041b683eb0c7626b426688c30426254c4ab8959139228244dc8cc11406) (ReplayFast.packedGroup 6 0x7660ec964d11f231820c2c007009a03fc23f8185041a123439388f92b223a42106c8f91ea9076647c8c68830b23e462c40ff897e26ac34e80ff11f2345a07fc0ff0006067c026872708fe3a1c2028a332b5219845f58b0b17c103fe00389ab11f233f206dc0b5199d01360269493000e0134461827d07d603fc003804d118609f406d81d900d604cc000864b03ae1954b2681312f963e5a06dc04d2926000407f8007009a230c13e8d0115722ad40ec87270266343410183f7042e0d6468f820d0da6347433c97cb135a083c6708d1b2faa133468c8979142a286c50f89c91406257424e93a505fe086c17e86fd117e036c59b854d109a561435b856f0ae20614a804217800e0134109c8c304fa0faa106c0011a0234341fb813311861c9c1ac8d1f0da6554c40a820f1a32499c1068d1a841f0b4c3768899116e1f6c249420d9a0234341fb82d315c5076607f8001000e33c402688c304fa3d3c1f58f692ce2192c7b3811f0cb619547b193b31ec903fe4d5804c80d71b6c00089c321ea28d431f8f88809b0134000874b00d61b6c00388f91eda065c07f89c321ea28d47de8cc1093207640d881d528f2253c0b0811f11a220cc34a923681ff23e432a80fe83b300047b695cd1f39030639c8a630d8651c2054c66b018101ae0ec804d841e013423f8007097e23e405486db0e4e083408f806b2b9a59346608a352922196c32a8fc327663f22035c20d1f2243d432d865500d63e82106c6db0e4e0834ae6964d19823f3451a864b292108367c8820d1f5502a647c87271ec23d540e080a9023e084c7ba866b0dda5464bb093b30fe63deca7086552e51084e393865b29be084a054c8f91e3e09244198f811036192c4e18a33080a02a419d92870782084e2468e90809b0134107c4c7020b12341f1404d800e11fc25f85ed049223e46758d171a1633f456984e307ee131c66d810505ee34c424e8739139e5204107811f0cce298cbf986c30af214d4a6a804c841f33ac68b8cdb05ee0eec67e8d0b07ee138c4198d3710360dec14b8ccb07d24d3c3229332841b192c87a41fd9eaa51dc7c841eb832a39e4239883083c723e47f241e18bda2a6a0ecc001034506fe05b8a4a837704d44e5416b8dda0e3a0b2c70f08e9053e4a29416829730cc37c4133800e132a08dc8c50419043e0038bc8814f476c053410d8dba0592002c523000904063468382818b234c66c40b380022db201dc5db00750266af287a080d74ecc7d340078916001c009806b194a13146dd84c11b5e02646a884c9037635aa04cc007002601ac2648d6b098a026446184c11b5e555476b827d2caa1d7417b848902de1d746b58d5f07da1f9204cc4c5002601ac00380819b7601e647d8dda809b1704333961728e20824103804d005d001e245800680d3193c0994007802601ac26280011a4201e47248069000e13047dd970d1f36139448280b280f3001c76b806980261314035800706b6000469084c11f7613242ca84211fe222f40348fe313c6254c4ac914912ea24e44cc8a032a6a39240408fdb00f231cc08e97e508f62a9c7cd40799002037439683d10cb25dcc0a5966d066a17842dc85bb00ba043c03c807b0f3a0a7c1414081898a13240008595098201ac0098fbb13c62564501880101ba348410182210ca23fb42f0888f0a9211143534069898a1304035801300023eec7f888bd0e7e001c690820300d2096412f811d01020a943388fed0d061cac76c895312ae27ec3e485b70ad2152423d85851f3605ac27380988103004c262800100d63fc47ed873f0026131403580011a4213047dd8203099211ec7cd8893038202040f58fec81031b7476c895312ae33043e481d880d30004262806b00263fc469084c90b2a01a41528fed03320204639876b09120fca040c06b098a004c00084c11f7634843e88e49000e02049f38f9a80d30004262806b00263fc469084c11f76080c2648595018a31cc0348e49029e54d43e889611fda1014a2a8af5298211ec0c9844d0a3a084c1919248818b0004262801300d63f6c2608fbb0992165406983d100fa0434c16872b0a0e530c7f64069802601ac26280011fe2001c9f380c51f35016e9fb8fec800f131426480010b2a130403580131f761d7417b8d2104060eec08088c3037e3f8c02d8259000e0a947f68ed912ae330413e93f71f35001e009806b098a0004690875d0202016c12c88c304fa001c7ed405b802601ac2628001099216542608fbb0eba0bdc1dd81bf1fc60404101805b02360a947f68ed90332254c8a4972b1c9201a42fe91e680b700042ca8fbb05ee31cc1f7963d212a016a0dfc9e3066606a64cc895882370004262801300d63f6c3ae8101099216542608fbb05ee080c50c81770236392427496b9125a06f448289610dee2af47f6840528aa08647f4888f093a0324ae281fc82370004262801300d63f6c3ae8101118609f400341018026131403584c100023eec26485951fe2046c23d8f9a81af1b344c788f0800f1314260806b002600047dd8489000d0316009806b098a0004690808101670abc7f64081802601ac26284c100023eec264859502361d7408e88bd0e7e080c341872b033202047f1822113c23f6c4a989fb033a16dcb7b4081898a13240008595098201ac0098fbb09ce224c395819901661b5c34188850382))))) (q (q (q (ReplayFast.packedGroup 6 0xd424c800e806b003ca49800f006a23e4096872700023fbc36986610e9a28cc20282251eda03f420f400f80d623e4007812d00023ef403b8fb90916084a03bc00f025a23e40008fbd113200d403586f10e4e1b4c24588c32aaa3b5c7ab88151e56067c25883c71f6a198439c874d279a2a3451b403591f2003c096806b000200d4044820b2ca2530403b949300ae069c5db80f118e902260008fbd090a122c1f5403580d61bc447c81c9001e04b40008035292631d4053914b048a0c3c78384911fd606147ce8f3f1d5a0a5c3258f3f10661a541e0932302c64c2a01ac06b0de223e40e4800f025a1d24393874b00022e247dc8c631f7a0914242848b092222644d695551dae09fc7c48f571d36133440a8f2b033e0a5c0eb80890136183c0e998551f6e046c09980351f6a040443788b10a2a21d43ec41018236555444c88c3032a1f5c26b975111be1c1c2d39311264a109495e4089801e000409688f91f7a01ac5c4848b0e96022409940ff880a03f60cf8a0481e307241228378814f3ef40af8c74801f003c135826f025a01ac00084853046122c5b383f7014e0fac76b8ba908fa2d540cf9209052e124459840a78002003c09688f9176d003e05380f10426003a078c00f186601aa053c06b001e1b94343874b025a089c24a81c90e921c9c0008c330e6e53044419651301a064c0d384850a86105cc12811b014e3a1c6fe840514660adc7ee943301fe4722053c485126207f438e810311bd003e112800f0202230c13e812d044e080c03581c900021bc44d688991dae13340788491055a03f40538f9901b2068475483f7053a0a5c2078952814f080c05340fd826a0fc47a78f191d120f1c14b93cb213608c4a6480fd23a103c610187270e960004078982d0e9a28cc202815314d20a7406c4153800203c4393874b305a1d3451993c9080a230c09a8f6902a60a747b241538e4e1d2c571886f04321a4c06491408203003c1128203025a00044f2980d014f088c534400f82a60894461827d025a01ac76b8491055a003c24a80010baa313462d8c41184a0fc41e0819f07ee0fd2007c12d092a0894035810102a6226424888c304fa3b5c15695550dde089c0e48749000209144c4860f0136074c80d811b006a3b44053800f1ed23e6406c81a11d5219541fb8297213a4c54988884d0b4e4c4a007c12d044e230caaa806b039209144c481d31da2029c30781930136205424889ad099a3b5c13e86ef04061d2439380010d061b4c007886f11b622c453295d70b624e1c50a856b0d860a8c5048207046e590c0bc83b302f606040da8297096a3a220dac9bf133a11741bd83f709363d940ce8f668303359c7ca417b9e3212d4791400f918609f424a901b03261d2c0968ed72aaa01ac0e483891132124415689ad0b02089c18d87490002065446f87d70e0e1c34ba895db0b4e08ec0bd8e892cfa3a5473f83f7001e4c449b892e105325ad20bdc0f90f9a1a0c40a84cd04061c9c000817b030206d414b873b0caa18f497e931d26224c844d2849b0b9e288a0dac6d30e4e00047cb865507825a4c5058a09080a4f24528821b0d46176c43041819e323c8c05e865507ee4d2442a937282f73d947ca8fdf1e6e0fdc3259850814f555476b88d9100e07aa01ac6710e722044076979b02f6029c2ba803482a701ac08086ef0e9604b424a8225044e07243a480011262124424282450c1e026c0e9899703fa6094c2b901b00721c3438b871b040e5d5c08d80ff2c8606d49ca85330c2e015c0f180710a36138c14b918b2636176c98b410183c204040f08225118609f4096822700d600042ea8c4d1562316c37889ad11323b5caaa84cd1882060457184910d3631b40a98c25096e152c1e0829726050606aaa8815033e000454d886f110221ecaeb8129142a31bc4e48a092de21bf4a004101844a1d2c0968495044e01ac044c245118609f40e487490de22264b699555020202240f986cf0e0e1c4c38b810f048608ec08f80350cee06020f0c74b025a1254112806b126212140fe8207082e046c38e87170e1a00040e486f113ca03c411382030e92040c46f886f2dae5e5c0804103926212444cb86f111b20d341a98357101a201c081811d238a228a081c24503921d240f0818502064e543df8a2e84872044be580ed15c600e4306810100ae5582113c49502650896245806a820309140808284844319845384089839209144c487c5283208ec1038089050a590c42b825d02f507f61228ef883a7047c7b741a389fe074a0c2c7492d3e0dfcba4410183921d2410395090476106408f877710d20402096c48f00d503fe44d94e480d7068c0c2874b009a03fc12f8221044a04b4035866103f9089611081a3030a1d2c026800101fe097c003872717ca04b4686836d07d63a1c68f8223880a1984b66422183461d2c02680ff0b3907f60008ac72c9a316a0d1c18503461b6c3a5804d000203fc39381fd12620884c1241fd834606143a5804d01fe097c4a781fd1261085e241899683fb000447c866121ea3ef20d1c00101fe068a0c2c74b009a000407f825f000e31346788185050200047a786612ce207661f58f68830b001c000980d01ff26ac25f80ff030a11fc36d804d000e1c9c0ec821703fa0886ae68cc1146a083a0fec72711f207f210bc727080a28cc107c6612921) (ReplayFast.packedGroup 6 0x5cd40508f4281a3131c12880b511b201acb2688f904fe003c72b8d310386139457f941c8047131c12880b5097e503400380131b9a36a423f84191b360fdc07780d12e36008a077c0131b9a0dbc01140d19b52131c12897351af202861dd80a08133321c04c864b0c9e320a04ccc8719021984801407ba656465203ac0992bd24b72015c01d0036497a013c3f7052e07cc95d845d223e0b0c4d189c4803703bc01381af16f22d9c03a8aed001e2c540e1801b1752067c0158bb7135a13346fd402b95da067c0078b15038613cc6fd401b8036009c0778aed00ea003c58a81af16f2220c1f5817701a22eda00dc02701de2bb403a800f162a06bc5bc8b670e9600ac00d826b04de06b41b6825900f647ac22b91e4835f009c0778b6700ea121455b86db15da0db4007872715f62c520bbd41d0326244a077c8ff00e9028e160911281430bdc993407b804e2bb45b3802b003606b455b8c2929822ea203ac0131432009e00984c704a209b4134801b004e09bc29b852b135a01ec493835f258a23ac077860100ea2b845af965100d501d6136826b00e901ee25f84c704a202d4009802b0036028403d83f7091e06b4051848d1669028605084c71565028e23f8ae5298201aa050c52b0a6e12fc2638251016a09b401580a3084a108c0509335241e51a4b28847c814709b4134826b04de4b4444392b908ae11fc5ba40a18a5614dc25f84c704a202d4136826904e6109403d84970c4223649ad407b891a2cb203ac77b02420ea201cc70b2c3900b6464983480533dac0008d90804723e46e7401da496007401c866d2a3d00761488247003a2aec0008aa4803b1dfc3c187850ef21dc423b8291004600740148aef048e1d9412a8b49051d00a60c98543000206640cb8bab0d4a2da2011ca8700022a6a00ec291048e00e42a1801d005a1de43b880230052028403a8adb00f607746608a3501462c74bbd81af15e61f7458440a382ee0934107407580460074123802901420a443bf87830f0a1de43b88001166601ec14a40298522091c01c8745003a1a242a28023005201d405186ed0fb6075c31d866902ee093436d874d146a33040ef81b903821b3c44e8ae700022dea014c2910efe1e0c3c287790ee200a40008aaf052b11dc14882470072150c00e802d163a5dec0d78b9f21f2197c9f2866521f500a614882470072150c00e802d0052008c14a825f04aa2c74374977b24a606bc3ff8af315ce01f432f81c121f6419c3328af6852b091c01c8543003a00b40148023052a2c74374898d2ef606bc3ff8af723de2bca14ac29115de23fc0bb4291898e0074014802d00460a4429c84c7003a00a40778537098e094400e8771090e0a4c5474291897e5b12142c53b0ac5091e7798247091e004c12d42478f06091c9214283a59e4b7421391fc85030704ad7427f88fe01ac24383ea8483075427d824084bb22549f742579fc600046e6424f80023722125c83b10824dea124d02d2051090e1399838844b14dc42e4223876a4b44961836b2571057e2ae838a82a7057c0a98d9480db03b439a806c82c7058c6d184e51aa5085632887cf1251083622d80390cd6151a0ddc1bb1242223463e41fd8e2a1c443df94d483d72064275935883c3325c0078d08825b34f40968ca683b71b9c18c41d78a8a150c2d541d390fe139c2758f26837f201c9ca8d55304106d665884f31a2d068615783ea830b23e46d841818f960a420bdc8bd112615420b5d5cf0a7a37a20b1c4ed09ce35120afc1531ae213ac6d1415382a6138c2788db082a735cc2738d8082030b1c08091010592493a09ac8f90caa373a083cca511f2329a081cd6111f2357a080c2c7058a0b0c88640f18c9619845ff40898c0a0d0c303406d8aaa2cac0b5867110fa1822035c4bf00da0224035800301e2034c3aa40fd91f23f22078c1ff033e1b4c3308a4e80db01b4b8d800300d602240cf800f0e4e23e43308e3f020e56a2053c8f91c7d01b6044848f0006067c210806b026a003c3a582570362131c8249047026a003c036825101a645440df90950f2217cca8e4089891e0224b8d806b090e029c42180fd09ca11fc10640a7801e029a044c06b0006022408089ad099a03c4247810281e307fc36981bd01e2450a081c48728c201ac00186d310ca16646764101891e02240358487108603f423f844681fb23e42f88cfc81e303c42ec40898006003c07e810103b6121c70a81b101110406007848f090e32b207ec00f090e029a078c19912c2258c2028cc10429036e38b94c880d712fc03540a791f23882035c0a700d6121c00180db135a13344618613091e03c40cf8c29149233fa078cf4d148e33ba06dc06b1186029c3098003001e3044711848f001e32c40e093c70afe192c32a865b0a9238e471b8e350e721bb422840a7891e121c0d8806b000626b42668089014e3bf44b0840528aa438c03b40a7899a0dbc2638539120a094406d84fd033e0eec8f44089935a1404044800f06de131c29c8251016a067cb2691e9077632aa044c8c30c26003c7098caf033e43d442f836f0a7247a2035c06b090e210c247800f11f238fc001819f0da61c9c57d8d1680d7000c243848f00d623e4369872710063a1c4a991491dfa2bec23f8d0a80ef02d43aa406b91f2003c710848f001e32fcb26847f1c6100d67339494801f)) (q (ReplayFast.packedGroup 6 0x560049250802314dc25f84c7017e003439c80a10a7200440039661019226ac00d8251016a004c23f80150a56584c20b824d009e02dc3fe88d904ea180400182430026131c0d68250816f1884962831d084602da00ac007003614e4263801505ae14ac0d440a1898e094405a84bf0a7226ac05f80f30a6e001c00d81a3008e00540089661019211fc24796ad0202002400980a1020503ce29b8153097e14e405f801109fe0ea409383ab01fa131c1f180f30e72001c00d81a3008e584cb3080c91356094405a80130ffa235c2f98a97105a08cc3de878d145e06b6081848f0143003c74b8ebf01423a7a0a9c4bf0a7202fc00884c7000e59842ff40fd897e131c05f83e301e614e400380112cc2094440282248023001c00d84c7212a00440d18775002a054c1c240bf8a6e12fc2638251016a001c05f93fb2c8a0a3414597c92cc629ec353876f0032000c20e807b01f6014c0248923084e0c7c40440bf897e14e405f80fc82a7131c5b98241056102fe26382510f62131c05f84ff068103f629c80fc816f0aac2d081530446003c0e98f30809f1e4c027952f2ae206b405b8ccc83fb1fd4096401d803a07f2036c01d00d906fe00e81be854700741f241a3803a068a14fc01d14850a7600e94ce853300743974295803a25ba148c01d12cd0a3e00e860a850b007422f427f803a168a092c01d024909be00e88a284d700742ad4255803a0e52126c01d0eb5091e00e8d54831300740c44129803a04a211fc01d080d025600e809484230074aad420f803a443a0f0c01d29a5018e00e806283bf00749c441dd803a0efa0ebc01d2e95074600e9706836b00740e841af803a54ea0d4c01d0b69061600e903e82ef0074ac64163803a53520abc01d0869052e00e941e825f00749ca412d803a1e1a017c01d005d041e51d9702820b00740f98a3e81fb131c3ca40f5afde3f6c3238fe881df5ff4c168c7280d742dc7829050803f586c54b82332725003624680ef098e001c00f94f32f921a9c035801f2886131c00397c90a6e03bca79800d04a2000c03d84bf158101ee07a880900f61a4441b40f586420c9c58640ef81a2007a035c01f00d60346263848d286101ae03b801f001a001c263825100d612fc29b847f091a4fac53d944300a6012449184270c624d12035c4bf003e131c00380550a720034128806b01ea5c2c29b830480d71e040a5839280a74d348d5831f267101263fd9212803f01dc25f801e8047108c948401f8046007c00384c7119611fc20b4023803e001c263802308fe1912011c00d098e0944142843e803f007c00684c704a214dc29c885c803f008c295806b0092131c29c8537001a094481c965f01720044263909527ea03cc465887901ea014c00f81050421007e263801f01e6236c3ba85390a6e004c38f848d0d8622c423f8e6d05620ec40ab8121114e41e2024c537009101ae29c8537001a131c0358250814f423c848871e80eb422c31290268093003426382510a721ec2011c4c7001a14e4024873711be1fdc29b802280930124003848f0361012600684c70a6e14e412880490e6e237c035c7730fed012623f8013098e094429b852b135a14e401187f711be1c34001806b009208fa035c2f10c5e247c0cf80a68047131c3b98250801b123c9e0847f098e001c246800d00d614e412880b511b212fca0684190026247c26380072c8a14ac178400d891a131ca0684bf000e11fc20c8023098e0944a0684bf00d6001cb22807501ba02d43fe8013001a345474f819704e60f2c19a85a51335003601184c704a2503425f806b000e591403a80dd13561d2405a88dd11ae1ff4009820301a20fdc050812d1d7e065c13991ff211a00348be40d181ba004c0f08e97032e09cc1e589e103520cd2050c01328222e5cae789cf199226644248273066901d64d584c704a202d400380131b5e376c6af847f04e60f2c20c8da107ee139c967852d25bd01ae2638007079200740358007097e131ca06847f083214e412880b511b2006c03a87ef2e6a179c1838017034614ac053407581a202840358007097e131ca06847f0832236424784c704a202d40038013036214dc295848d124e01d44d68103084e10941e591fc81a30284001806b000e12fc263940d08fe106429c8251016a236400980f312d614ac24689ad091e029c1f18153020e040c0cd82732401029e0c2816305e1028624784c711ba23640508007097e14e437088ed098e094429b812e80d711fc01184c704a202d446c88dd097e1ff406e806b001e029c32a80d11c46080c87a8caf283a1e2c0c985490b7e2782068c0dd0e4a07fcbd28959080a280c51985e10e9a15243689144814f131c46e88d900d60284007802304a2037400384bf281a11fc20c8539016a1ff432a852b135a029c0ff97a505e2255c4ac84e51982280c5a185e1036a15243c540a780d6530c26388d900462374035852b135a1954007825101ba02d43fe80a70406593447c89e1197e25643c58a032eed029e25f852b135a003c05340a18ac25f5a011c5370026008c050847f1f49028623f88f927823e9a011c023098e12fca06800708aa10642638251016a004c05083f71f8e4f0407e40a18a72131c12880a124f60f2c2468e9c8143131c12880b500260344050971b20122e5c47288490a564d1a050c4c704a2) (q (ReplayFast.packedGroup 6 0x3ea088c179020b0414320811082f319543258fde826f054c415800700360a140c483a70c76099413b80130eaa041c453809902fa026c52b41118026396c02c8fe8820b004c72a80591fc503ce0a180dfa0ba411c211906c8193417c824842320dd01de03b92c9065e465a03bc325064e460a02cc8ff00ee1494009816f090a032402c852500f6004c03b816f0002329406f83bd01e50326292801300ee05bcb8680c881e7120c6af40ab8026300a03dc0130eb90166009807b11fe016203dc8ff00ee1494009816f1bde01e203bc00100ee041447e80f31ac201ec2488ca680f7041403b88fd00f6000400389b3015614ba079c10500ee23f403d81c300020f5407989b31b61041603b807b005200040098ddb02f626cc6d7407791fe01ec01481c308aa000400981a11bae26cc6d780f314b60f5403b407b91fe01ea064c8fb020901ee03d88fb000214940098133179e376a03dc8fb0052115410f80010a4a001c00980c90a321484253875d076e04441f58dd7092206fc1568d5f04e60a5c95c942705b2510c17582bd00f504461db802909b2115400080070026329429489d91982246c1f58dd6820b00040098dda8193000400989ad1bb501de6af8491194900a60038013019201dc01440c982f2041409b81ff0e4e001c47f80770192313408889b301a608644a99149301a2f3c6f78f192ace3d3a064c00711fe01dcc068077000e23fc0db81d9026e003c082800700ee23fc0db8f4f038607fc3938111003603220dbcdef022103264d684cd094a53a40db811b12c2192c32a865b080a3d9c7b28f63043215cc064828e8347001c6f783ea8223001c47f8077301a001c47f8077047233c408881a3040a0a1c7b4822f135a13340db81c3074508be03b88ff000e192c1178f66850f12141f5423980ee04440d188ff000e0a1c78c970d1e9e1394aa58f670c9608e2143c1a3037a1b6c03b811111fe001c274959f1ece08bc11cc5d91b0d08be03b88ff000e19543308f65189a04cc18241a3820a05e6007813791fe001c03b8d86822323fc00380771ead041600380131c3e01dc47f8e1681cb096492640958bf6453c09b91a0810f1fd40d140739f7601660008dae807b007c76b803c80ab4d4c982836b265900f600f8007118609a43a4873900b20b2c13e94931132084c4d68133083200f408380ed04ea0c5c08280e502f20914117822d00aa542404a817d0ce2021c2499405050e1834017871300e615f4a83409584d20252082c01f000e230ca498133062e1ebc02c82cb04fa10644d6889904d21d2408b8111047208dc118810500aa542401782870925041613484910de20414ba881fa82f309a40e78179012b02545204159818a0c1a02cc5c10cce585c00f87391186030410480588227205440b8ac31fd1007e5648341003e01b60078160803f0d0403c8ff11b761ce43a480071ed6007c0998fbb020e03b418282751fd2205c5cb816f03aa121444e836d00aa0224419815909061c6cbd7405584d206c402a983100da157444186e30bde007445b4089a47a2154910401f80f20d040038f6b1fe236ec00f8739119226cc10584990142030419f84911fd2067c0d88817011201c441983bb05be4882044c20b0e92047428588d107c20ebc56c86c70fe1007e39c834104d2007c08e80830026001c05083e10266232410581131e0e142c17d82910d8206e436383372dda17acb1a88df10de013403c8089067d0136026816191fe25c2044c0791b763b946904079800201e200fc0830e720b3c016830d2dda1b1c1678007094e0b5ca95801f02c20222186c00706190d06246801081f703ec6e986471b8903ee32d864b1b81014e9938053064e467203dc07b01f50cfe066800f1fd90cee3ba85c3035d0646123819081cb03941049800866f0144025817c80b31d246f98269005e093402c86068637121480d40a186360282016c31b00590cd618d966084a3102c128406d80da094207ec0fd04a1089e18d822686670c6ca55429f853e0942198c31b0bbd09be137825084ab0954128431795c6094218ac31b0d950c4e18d896a86230c6c465430f86361bd2186c31b06250c1e18d8348860b5f2c12843038b16094217ec31b0fc10bde18d879285e30c6c84a42eb86361122170c31b168d0b7618d844e85b30c6ca1842d7863653ca16ac31b2cc50b4e18d959a859f0c6c5bb42cd86365cca164c31b2e99075e0eb825083a3074412842c786365a92162c31b2c810b0e18d82e0857b0c6cb2242b786365782159c31b27e90aae18d93f2854b0c6c9d7412f825e0942149c80704a10a361aa8250850f0a1c128428b86360a4a13ac34504a109961ab825084870d441284241867e0942112c30d04a1088e19b825081cf039c12841d386360a320dfc31b07d906b618d83ee83530f7c12841a386360c5a0b5c31b0629054e406825082670c6c09940e381c60942074c0e904a1041e408825082070754bc540ed81da094207ec80d037d03ce2698760817f1c7c3f585ca816f4d8c90d842925a902d66d783f71b41013e1328d908023001c25f85390a6e013c00984c704a202d425f847f091e004429b80b70a5626b4a2d80bf1d2e378c6ab8e9919861c9c65440bf820605ac37940b78a72131c128964f016902869fd96452cc2041a027c4c704a25914b308a7b0609) (ReplayFast.packedGroup 6 0x3f43df90c321660ddc84d40fd839207b41809300812f006c1498153048e1bc445b848501fa16a42cd868b023607e4c2a404d800e006c3aa805b056a0a4c0a980130126091c03680710782041c4d988d904ee124c026812f053e20bc345846508d2025c45b87dd0b4e038626f90b4812f22d409c985a809b001c02d82b50eaa124c00d829302a6004c049824700da01c41e081071366237446b88d9014a09dc0148777012e1a0433b80e10d7a1b0445a86e30362050c28f846d09ba0134240807906d9050e3a2801300e2001c09c875f0c3e1e3423c818f2a3904e609c804d00e601e40f58ff082730964b13928681c31ddc00384930036091c00988b70f725a2c070813903aa0964594413987861a343c640e18af2147c237811f2eb20f0a04bc6ed01f9024e1498153020e235c46c82b5000e006c0098755029623c4049849308ca046c14f812908e6025a049c8d7000e006c0a9829302960ad412a89b311b201b43aa80d70de222dc3de9439115a11c202dc01300b60004049849113e9024e02d80590002235c3aa8093000e004c4cb8d3f04fa124a049c05b13661d54241809311fe0202049c48300b626cc46e810700da09dc003801b0eaa09541f588ff000e06c424180010052004c3ae8ca5016a375c1e2819b20a2485407280e1082e00940b2405b936618ec083813900da00a400380130eaa024c3ae80731b763aac39684911a4251dc4a9895722923304b958109090602040b7821300b5024e4d9863b020e04e4036800700521d5439281431ab6058424184911b2e0fac64d8093019a05fea488e670501050e014800f0286065c36d90f515f638ca0a1c00f0026050c4cb83e71989050e0078029090612441808d0106da2924659413980da1d544d9817f026a003c39380011c863a9479b8fb51316124468d413591fe36d2070c4830e8e039438f88cf10d6245201fc03f0eaa154c34889ed1256038406cc00101b23fb2092c14b093d048e2fc946a80db041c0364121a6fe10a491940e5800e12bc0c7841681b7004cb5740cb885247c205fd2d52692108c90d40a7a3e2108c9464097832a19da036c007003602fc46c80db00da025c052804104ee00a400987550196046c44e8485025e09641548483132e04841d6839b0fa6048c94680a701c9048ebaa86808243001c00d801309ae20a445b8a9f0dda19da06dc1530abe0952065c29302a626cc46c80a5008209dc003801b00521d5403f851d0236091c09780db0196048445b86e30de206c2090c7bd0f860eaa06dc0db25d6109c96f40db8852108c9b740cba44a48042129230817f01b404b804104ee001c00d87551366050c06d80cb2e9e105c80d8419004a063c43588dd017e01fc28e8121242e415c91588492a3a0594917412180524a7c21492488197036c04b80a5008209dc003801b0eaa054c14980cb0026119423383a90756120c4cb81212c1624c41eb928082430484a568a9f02ba28ba06dc06d01b6004c3aa848504b1036e00389b3028601b405282770036004c3aa841708320084012818f0ede1ddc3be886b11ba096405f851d09221bc4158829d07520eacb41862c817f1d1c12a882b017d02ae05592f325c2109c90140ab81564dd42119238814f1094955406d82a6001c00d8285014e1d5403640a78e92025c052804104ee001c00d80130eaa23644d9815305260a1406d811d024e048c33e85cb014e08ac11b82070466049409a841d0eee20b4b90413583ae054c497829e824b004c0398029000e05bc20b95048103004c0b78073010200a206dc153000e006c14280130eaa26cc039802901b604940b780818102000469095cf1fe102060098080824b054c003801b050a0a4c46b88d9014a09dc28881d715b20ea40ee846710d9036e0a9800700360a1414989b311ae23643a4826500261d540e4826f024a1a0433e86ef0ae604d40b781d701b6539a09ac01300e6001c00d81910271049646b8265000e006c46c826f02a60a143aa89b3002601cc04b827700520764a0e8125203605bc1fb813483b3001c00d8153050a004c3aa89b300e604e4242816e8273004c03c8029002636ec7f68b0b1fe104d68ef91a9269204e449840a791ba235c46c8029000e54740a180a6820b4bb442d92d4815710942149226814f1c7c05390c7084a436204bc0ab02fe025c0828013020e026204bc105012e18ec00981350c6e049cbf981ba826b02ac09a8059020a025c102956f0cc2305a055c655026a00040828659015504d63aa8013012e041409b813501dd04de32a8888826b04d40bd956f044104d67f1956f02f5041609a817f026a025c00987550b9a04dc00080590c821944082811d1ba65d846e241058c76004c08297311c9d04de09a80130eaa04dc3288fda826f04d404b863b00261d5432097311fd104d604b863b000e006c3aa810704aa195432d8179043204849ea8dbe812f1d5409b809703b2041c09a82198002078a102c6610cb630520ecc09702ff004c3aa810704ad025e0ec8829026e18ec1328277000e006c00987550caa19643288931025e225c09080790d1605fc0be8fdb0136025c2e48ecb03c209620ecc137020e004c3aa817904ae190403c8fe882f31954325824f02f106de02c8dba8313004c6f380591d5505ee0bd8fe90c9e31ca0bdc6610c9631ba07dc0f50002)))) (q (q (ReplayFast.packedGroup 6 0x90c020808f0e261a1ca9b87070a661d54009825f20f6214483e403f800e000c16b82430082023c13a87170e2a1c4c3838049109a430201bc36109ea04f402e810b1321000e003804302ca09a4001804300961b0c35e82e90b56020c046800b0082112c009803700d607dc0098041007d023638b87130d1a02340ae80c7005d01ae3aa825f007d01461ea83c11ae9010e35e86c30b6216b401b800300860104458840880871e9414582a705c100fe812907d20ea176c01f400380a21b0c35e8003008616c2001c6c30d7a0ba42d5816900065284121400384d21a1c34686c30d7a063c338866f020e001c057805128420c3c19a82d30f4a16c404882c3013e00bc0d980b9001601ac001825f01bd01ae056832100d502be0038107031e1c4c36187070d7a183416682c9057a012c15385b0807f1a1c81290752106411c057803e820f1c4c3838243020e183208ac115001e22ba0c7c7130d861c1c35e86050c0e16b42d582c70519037e06f818f000e508206fd05d0052043c09980df208e12b421480092106236483e418f867a002483e4183a2ea4584212916882d7016c0144161916a1b3c234818c8293000447f8c0281e30524078864f1ba505260788c02828f25e477f84f8827753046eb4125919a04ea08cc76d0675043636b828081a30abc10940c584da065a052c74504fd025e37b85e4812b0e7425c40878c8e043203cc7030d4500ce03c8289006602948784079812a025a02fc00f1ab5014e177987a8067051c2fd82888063034416c82e705a207e446c82dd002e001c18782b700a6017c019921f2612098c0188767094e4d349ab8457030607aa018c2d90062120c1524033800e0c3c46c82b705b207e417380d100a6017c0c783270066021c15b8007061e0b7400b82d903ba23640fc82d105ce034446d805300be0b5c3b384a7018a01e41b68028818b414482a9219240e4874062834706b605aa03cc7af056e001c18782d903ba23640fc82e701a2235446d805300be004c1348001109a0124092816100f1021e15b8007061e0b7402582d911b207e417380d100a6017c897884d2259017e08c84a710aa075c42d80292476149c1b6405391b6235406882d905ce23640ee8007061e09a415580310566120c029805f065a021c38f87492d220524819408790b640d202fc85b21ba436c38f405385ba005c1558031010e0b6417388d90eb1012685e90bf0e3d00c616c82e711b2001c1878119031e014c018832700672134997403191b2001c16b830f031e4cac29f826705b20b9c16882b505ba012c0188029056e0124998912f26124d940c180af0b12017c3db878f03d6243c01983fb145a0be43b4411982320cb40f6411990aa0462092c7f90566049416741f989220b620fac3cf07a205120a3c5fb028d077646c81dc83db0c7c42d934083d70b6415a82dd0096001c16b830f031e44bc9af930926ca017ca75878f0b1200ca0eec70d000e0b5c16c82b70d4222c4248848d03b20506009814083b3082c099414184b205020ebc85b26f5065e3de81fc831322c40c491a4831f469416c82e7031321348d1416585ca0c520a9cf9b001e365a0a2cc73001e2fe2090c8df292e1cdc189410583fe00040148df512c21014a2a8a69282204140c9875513660802082c0130eaa244c4d9807281ef1214378812f10de001c00d8755110622c44558149135a01fc0a280f702a60154020812104ea0414426931a82a70104009875526f644e498c899710aa0ae49aa827525cd048642684e12275041616082bf225103de02081052d46092c86790d101ed041602080130eaa04140d4838d04b6092c94e41058652041409087c7310105162428755000e006c0a489ad00fe05120a4c519030a14720a2c1f703e6001c0978a41090a5d3c014928b2492108c8f64055805201540c480011d3637b4754412f892204e4014875506da22c40978041000e220c0d891f3109a47d20a1c0070ca50506014813906b247cc8fa885123d104fe8fa885523d104ee3a387f12aa504e6009800100b223fc6a8412f80261d545334121a19621548594105a19a215485a4103938222da07ec14b12f9039615a8a2f03e6124a070c7490205029e05382bb243a108c9a540a7a5fe108c90340a5828204ec8744095827e025204bd14f02920512049c0a7249901c6141806f80de4854212922280df108c4a1406d886e219c21e83650479016e48696e523f1015669f80591ab5013635e88d9116d010603680070036236446b89b302a60a4c02a874704aa052c47880410f7a22b414f883108ca03940c6951d0c5251b2020c0070036054c149805502962364026804104ee00a402d806f03ea22da037c0070036054c14980550296236407581b080ab0a4c0a988d9009a010413b8007003600a41238055116e1b8c37881b100b7016c05b8859243a4da421492d680b7217c42d812102090156003801b0526054c0098755048e01b403889b311b2013405282770f7222d402a885f10920f0499f899706ba0b6c99140558f72054c3aa805b00aa147c28d846508de1d243df829e80ab016c070805505b601ba02ac055108e4d64985836b2665016e861884721710136036804104ee001c00d80130eaa016c15a88d91366054c149809300e20f04123804d0de2121445b851b0f725af407080970fba) (q (ReplayFast.packedGroup 6 0x2bc01a81091fb6245c0a38215015a21544268997028a27e417a81b1243a4ee490c401f8026000403480350212089c7dd84991fda007405780dd100200e4014819f003e266c3a88997090605bc2488a951a41007e06e872d12b6242caca89e0803b00e401a801300d204243a48a1900023fc439c8007005200747ed86ed003e04cc0ec88c911be202c4028247116e1f4c3ed823f03be265c050868b0bd617041398fe927a2205c978401f80d2004c000801d1fb61bb450c8ff1006a04244d9831700fa1c54040889d01c222dc3eb8162803b00a400380130e7200040348ff10e7e286401a8109003e26cc02083171f7622e438e820300fa3484040836d03aa0c2c79e84eb103200743718fed0362189c4f8894914ea239c35c8eed028a0c147f4883312a2022417a8996803b227418b88c70e3201040039171116e1f04241801d105e057c3d1815b03620d2c044407d862e231438c800113663eec0208029000e28643788485039205bc20c8b9707ee2124420883b26ee4d3400e834b0f46056a00fc029000e004c39c8039006a01a40848749143200047f8813303b2232424c88df1fda1ff44058805033e091c00f803f03ea034c03f88b70f9a021449a8a5300fa2184690881710323fa44a58f3c810b000401f8013006a01a408480290266126407f8fec80ff1af43788603024606c48ad401f8052004c0008069006a042409984991fda067c39c88c911be1ff40ec800700723fc4089801f01823fa42b6807f0b6e17ac2f98615141229440428997092206c4055920322b612b41919210810b1f3c1e5886080ff00d400980690212007c0008ff10226201450c880b048e076401481330e721d24b7681df009a22b43ea909704e6265a01cc001002601a47f88035021201fc01c80f501de170453183050d865bb4099403980521ce4423863b1432000437680851366010418b8fbb0e2a1c6438e803913de2e5c12885590aae039c0a9817b03c20292042c6ed000e1ce43a480010266076446488df1016201412388b70fa61f6c11f81df0236104c2e084a50926458c0bd407f8c7600d40098069021200040578651026e19047ed8fe91cf21c2438c85c711be010480c966480d300d4000800f03c900d6000809700d21c9c4f288f92982064c03f8d230db600d43a6865b0caa3f74c0e80ae806b1b6c01a407f812e01a44f294c1032659442a48737110623e40ff821f00021214c1281c3010a3f74c0e80af0caa021c03f8dfa810f232446f89b301661ff406e85be810b01a404b89e52982064c39386d90cb61d345198405122501a604b81ff043e004c0008ff11fda220cb2887372982064c0548fe9102e021489984851ed6212c0b781c3172e3eec46488df1366026c03480af007e2cac2fa86011fb603ec2b695eb01b607cca8940858002004c0548fe9012e3fb4a60819303fe34840de8087303a02bc05c85b90c825d6c04289b2810f004c0008d211fe23fa440b8fdb01f615b436e8029010e0ce44cb84831f3502a60098001012e3fb4b2894c100ae1cdc44186e30d0e28643a280a9018e03542b285c1000e58acc188187023206bc2bc819081ab1cdc3718369227e22744648080818f000400980a91a421d1404b8fed2ca2530402b873711061a1cc0e9433015e02e4bad88c90982237cc1889b30fd6599205cc72d2982064c52640a98e8a004c00080971fda5944a6080570326286424281a7109605bc0e180a9303a50cc2b98491015e3bd401f85c90cd6153c1068211005e1fcc0e58823032102a60098001012e3fb4242816f03861cdc8998f6b0e8a5944a60805711061b8c3438a191fe2087c054810505fa04cc46482990bde0cc401f825b095e034c0c140a9890a05bc000873722663dac4418b3b119251647dd409b8c8216e404240978002265400980c71a423fc405c80af090a05bc04b86ab01363fa440b86411be2284c4b48df4813700044ca8013018e348404b86d51fb602e4057848502de070c425872b1fe2122c7b5819f1dea00fc04d889303fe37d4054896112c6152420293c91cd6584434c40978002004c0638ff1132a3484242816f2bfa00044ca8013018e348404b848b1ed5025e00980b9015e031c00089951a42025c7f8848502de070c425872b033e25e43518ef51fb6152401f809b01523fa440b8b9713663eea04bc0011fe212140b788930386212c378872b0d0607fc3a080dd1002122c7b5819f12f21a8c4f08ef51fb615244a98959007e2884501809b0ad6025c2bb819d0cd63fa2063c0b9015e26540ff80010caa23e4ad48d23146228cc8a48405090a609477e8fbd2f4a26ca05cc013132a000401480b91fe23484242816f03fe306205cc029033e1ce44ca872b0002244c36988f912ae101469187c914661bc4351874d0a921984325865b007e3fac2288fdc815f004c00081e304ad02b606a81e710aa051a051c00106da0e5a03ec65f00fa5dba04fc03f18b6004c4d68c73099a06842ea8bf9013e067c5248c12813f004c0a2408f8b9e15a2046c65d0cae19346d98db50cc636da03bc029033610aa02fc05f1d5500fe01f8c7480d702340358077064e028c95b408da5824bd4160911a80d7460c8bb82c115010176a47839d2aa50126a478531008728f41f8403f8682238400989308007001c0019427092200fc001800705ae) (ReplayFast.packedGroup 6 0x54a037d13525c500fe014801302de01ec05a8297007d01660098001001e021c057803fa26a4aea01cc0130072003c01f403b91aa236446d8007003612a425389b305aa06fc14d92c500761c7c61780bb0396071c1268ed080770a6c014800b021e0c7421180ac804f007409980f6803b001c0138485092201bc0c0811b284e510c00886f1003600a40098133008209d4382801d113255544d688c3116e0c5c46f87bd0f4a06944ee870703de04b40bb80590b02035c28c87df00fe02ac2d382a3007602649ae406f804e12440088485000e004c4d9807d0206226400f4059800e009c24284910302046c00886f10036004c44c9555116e1e944ee81ef01cd014e02c84db029901466de8d9709e6351a013c0270922004424280290026014401c899711fe498c44c81a12a8e356c6f28ea91d2a133441f4051804e26cc464849100221bc4003801b0052004c00f83cb24c62264aaa8bcf094a129c45b81bf023601c426b81210535009e2488011090a1bc4003801b00a201bc44c9555135a277c46188b7102a133425b869b01ae14640df8245069609bc07c8053017a61540fd84910052004c02f809500e6009c0b740958026124402f802911fe003c05080271b2d017e02f803880df124400880130039014624880110026007406d804101aa1c142488011090a1bc4003801b00262264aaa89ad1186068445b88df0e0e01bc04a81f103d20c6c42b86cf01ba1f5c2af85191232003c028805f91fe017a04ac06f2aaa1bc444c88b70f7a036c0208491090a001c01480950fba1dbc20c88550149025603780db0082230c46f87072aaa1bc444c88b7092226b43828011090a001c00d80130fae039c2af818d0b4e0252073c5190c1e045204ac09510aa217c97740958052022642a885f270210a491a406f81b6010446188df0e0e55543788899116e1ef418b89ad0e0a124400884850052001c009809501ce01bc20c818d0ede1df4a1c94c90b4e20c405b85170111039e003802903e20c6c0ba40dd935a039caaa409581b6010446188df0e0e0c5c2489555135a1a6c3788899116e121400381a101aa1c1400892b901ba07c40f4831b10ae1b3c04a87d701cf0984a0c954b031502563de809525a6001c00d80132872157c2d38519010e4f4c00080e1826a095a06ed2dd0f7a00a4003807123fa10640c6876f012a50e496985a70d224f4c20140db8922004409940d58e1a08a200ec567003a25da069c013003d033e46e87ea815302a482f40cb802606dc08440c780b2397a04bc013012d03060dd80b9a556032c926406b84e601aa059c29b008e0bca057c02900260dd2056d0930642422a055d19d234e109c8aa40a9a10a109483740a5814a02a49bc8423247d02a621484252451029697b9205084e4b92050c34111fe369204dc25910b9021e02f891d001e021a04bcd2100b232f204ac7a328c901a605d80691795023e014817d00662b1402c809e81130444000805902f23542043cd97052e35d2042c26d11b606144d688d513665d1404a408181e200040bd407fa6da487c213934c80fb0b9c17040238f22008c00a40798296267c477406981864f8a01fc029002600e46ab8d5b1ab2357439182a0806b061400fc567006a23e400f8dbc80733aac0008d5e805b0bc401684a7095a12cc0ac40359b76007e01c84830072004c00e8069000222147b5801f11063fb44378bb1175a3fc40b780351e7a206401f84911a4100fe2788893033e1cac341873f0dae1e640e095d1142a287c1fc83fb137e25d451089bd12ba071423188e70f7610bc38088bb04f609e410d80cf2a0100d601a801300d2042400f8001003a22147b581d90266220c7f6819f0e5621bc285803f2a5627ac0dc87b51a4100fe0098069000200744428f6b003e220c7f6819f006a042407c8127023a05ec412803e807300d400980690212007c000801d110a3dac0ec88d511b604cc4418fed033e1cac4378ff1132e0b641e58273007205bc21789b5137626fc5048a1d0f321a5c69086af0d56291479e894b120e3c1c7f4817b01f23bda01cc7491fe20754a3c80391e7a1214468403986b620640df92db2116506c419401f8082004c0008069003a220c7f6886f003e34843cc8a1f12ba22147b5872b136651dc7dd401f890a00d400980690212000400e8ff102de072400088851ed6220c7f6819f0e561a0c43d886f0e7e28644d98fbb0832080c45e941107ee2e5c4e689d1102a2124420883b102e20643e48a23269a4ddc8648fe91e7a1a642db834b035222a47658549060601e200ec01300d228640008ff1006a042400e801f00721214245816f1ed601044d98fbb07ee2e5c40a88491076205c40c8fe91e7a073403cc1272e3e18d431c82450256083c0d4850907a64d3201cc01f0082004c0008069006a042450c801d003e01fc7f6807d1a421b5c0cc80af0e5a00e47f8873f136602047dd8203117a01e40428fdb042a085a03cc6830bb6174c03c407f8d0e1b8cb2887372982126406a80570aca010404088df01c2058a03ec00100d2004c690801f003a02bc01c8ff1006a0424347819900fa01fc02080858dda1d244fc89b30362020482d9235113a07542d388b680ff0664341872d0e7e00044d98fbb040622f410d895312ae27ec3e4808e80fb000403480131a420664347801f003a))) (q (ReplayFast.packedGroup 6 0x19dc4538005017e2a0c00590d7006e4112010c0150082007400b80091796004407480e3000e230caa989ad0a5622643a3801b11be0354383802129960784012802302da009c014885f10a600ac90f842926d900ae42f885325b1009e01480b710aa02249774023800e08ec0a8811f022e0874179802302d5008600388c3002a010446f8707003a005c0048bcb002203b4aa989ad0a56226400187470052004c12c805b08ca617401285190042552c01181950cee229c05c40238fb609840b0401d8006001c0164015800e230caa98017008200245e589ad0a56226400187470052004c6f79493094a009412c812f00b643cc0d88433021e1b8c07595e300561f6c367881f04c1004600b804100122f2c4d6852b1132000c3a38007003600a4009825f002200546f784a509520094097805b21e606c41c980eb27061f5413540158082000c003802d0022000c00989ad0a56097c4618017008200245e594c1002a237c45881408023000c00989ad0a56097c00388c3002e01040048bcb11321d1c00d94932996145c01280d10362009c00a806911be004445988b1046a081c00280b3005e0bca00ac029000e236c39c805b0b666172008c9ad0a56001ca6580251186554c02080091132005c00d88df024a22cc45881570f8e1f140598294801300444d6852b118628f40d68003002e00a40038013026613dc25281a304b206c4004805b11b2008a008c9ad0a56000c003801b0052004c0208011116205544619553002a120c17a812f04be524c00e887b1102220c01a81770066020404940338006004c12f80290cfe00cc039816f07ee4a44426928e8067000c01488ff001e0db40668033193500464d6852b113200ec0018007036203ac1768010807726b42958003000e00ec17a80108077001c4619553147a26b429580030052004c024825f05da120c02d8195094a617428c81cf062e0d3c06040398026000c6904037816200da016c01d306606c2012c0070006124a00bc003007626cc0289745008e001c01694cb00a61d2404180410482088c3aa8029002600e408d802501a25554440801d073e20d404280c5008a005c06186c7007e08ec12f849305e605cc04e81ab1782018409880e080a3011c76b802d807600b2023c03b13661d54003801300a20e4c0d89853003e1cdc01d89b30082001c00d88c33066011c445822500f10146028803b0eaa014c232846b1352034a029c03b1366020c003974f00490146009803b0eaa09640418029000e016c028812f0925014601d80410eaa004c12c89b30106009c11180290192016c46d88d500d2014441a97a3003d014601d80410eaa004c12c89b30106009c11180290192016c46d88d500d2053c00f40478e8e076c41a89028087001c44f985d11e100fe8119027084640c201dc03b068204ca01dc341094e00e64d680d2804b088c02087550052001c00180d3135a230c25395530fea0e740d083190362009420b80a510aa01c2019c0131b761c8c36b80290dda120c6cb810d02fe2524413808c805b1d5406940278052001c079401d8006050a00ac007000600462498537002237bc0694011804e14dc0018029002604cc0208275003a0044a608015003e21bc45888d50fd204e402a836d23ca478c15d91f2803b14dc00e40278a6e000c00982592996007a00ed4cb01a50056099804104ea0044014801300b611944d6801e802322740018007003600a40d883930d0e1b8cb2888830e6e015c45b962d0152237c18481b50f7e058a001c485004e000c00e84910de200a4003974f088259dcc0884ad094a008400c81c724c65cbc44188d9002200b44d980331162059c171824900a65d5cb67827300d605c400a40338052004c14d8621063a0c4402985cd00a2067c06c4027804e000c00e824500d9009e248801d0006009c242802d80222364003974f2cee26cc25688f305ee0a6a013c067003212149f840038026123c00f801d091e121401c86f1092200b422980071482009c01a887b11b607240fd87490f5e074c0209147284e510c455801b002626b4aaa8185025208b41188c2f0066000c47440358052004c0a4809e804f00d42478026806b001c00e802d0f5e12440e989b2805b00e400e88b1090a123c24880070036004c01681f711aa096c00f805f030a010c76d402d803a124401c848f005a0fc4003801b002600d2016c03b005a010400e88ab091e2f2c4d988d5004e0724069805d071223ba01dc02d0076123c4d980268077123c009801f007600b41a58039003a22c44558485091e124437880070036004c4d69555030a16bc08a805f0e92001c00d8029145e039402380632a12029c666908b041200be032802e807700b41a58039003a22c4242848f0922004c0fb825b01a655544d685af145e017a016c039091e004c016813304b6524c069402d803a2364248848f007223cc3d8801d11b21244247803911e600fc016801d0922123c01c88f311620402016c03b003a236446d8491091e00e447980070036004c42e9039005a06144cb403f8ee60cca01dc491091e00e4479801d01be236403a8aad065e0cac0c44039891e034c00e887b1102236444188b111561214247886f09221bc4003801b0052004c3a39555135a0614094869b00761464151819308a607cc01c8059007e028403783f711fe) (q (ReplayFast.packedGroup 4 0x9c401480070026004428794cb0a2e034400480010146003c5d68bb100723e6c7dd875d1fda240405782030e561b5cae88a7f085621cc43889b5137e272478582ff04b9002600889ad0a1e0344004801d0a2e532c4619553099a000c0028013002a097c01e80e10052004c00b80cd1b2e326c6dd86d30e4619540bf4017800a09c4014801311fe297c1e280b502763294294825300ed0056001800b000e004c00a88ff14be0f1409d804f23d100464d684cd000600240098259003a530400888ff002b000c005802906da04fa008c0130196042404b8905002100260208005000e0024a8182c5135100260208133000a1eac3a38007003637bc286850f0952002448180cf01f900263a388d90082230c0028007059a006400a90f300fa012c3d594210016006cb3381772d96023c0048122802b001c44f8043094a26a2008c013018e3fb2005c53701a6001413a81331bde001416f8024800b0d0400240098d8a0132002c0d3135a14ac00280090006001c09981a3036100260028009135a14ac00180170052004c0999493094a026c12c88d900b5001600489ad0a5622640018017000e006c014801300822f2c00880e301da03a400a801d2982008445988b102aa21ec44081852e760504a848129043e532c0f081d1004a045c045809105e6) (ReplayFast.packedGroup 1 0x980010682007a000c00500021d540038003091a0af2001c8c30016001400087550062525c0064001935a133400188e1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38623 : (runProg 6 (evenMask 217) (s38623,get4 s38623 0) p38623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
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
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h92 h94 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 Z2750 56),Z5817,(R u1 Z3 1)⟩,⟨(R u45 Z625 45),Z3674,Z7194,(R u45 Z625 45)⟩,⟨Z1267,(R Z4762 u78 78),Z1267,Z1267⟩,⟨Z1988,Z5223,Z1988,Z1988⟩⟩,⟨⟨Z161,(R u126 (R u124 Z2983 124) 126),(R Z6282 u16 16),Z161⟩,⟨Z906,Z3892,(R Z7337 u16 16),Z906⟩,⟨(R u92 Z1447 92),Z4876,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R Z2101 u120 120),Z5335,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z309,(R u64 (R (R Z3287 u60 60) u62 62) 64),(R Z6764 u16 16),Z309⟩,⟨Z1063,(R Z4170 u78 78),Z7504,Z1063⟩,⟨Z1607,Z4992,Z1607,Z1607⟩,⟨(R u45 Z2311 45),Z5473,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z405,Z3508,Z6940,Z405⟩,⟨Z1175,Z4494,Z7838,Z1175⟩,⟨Z1837,(R Z5114 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z5637,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2828,Z6022,(R u65 Z25 65)⟩,⟨(R Z746 u16 16),Z3716,Z7235,(R Z746 u16 16)⟩,⟨Z1307,Z4786,Z1307,Z1307⟩,⟨Z2026,Z5246,Z2026,Z2026⟩⟩,⟨⟨Z188,(R u107 Z3041 107),Z6406,Z188⟩,⟨Z959,Z4046,(R Z7377 u16 16),Z959⟩,⟨(R Z1489 u30 30),(R Z4914 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2203,Z5372,Z2203,Z2203⟩⟩,⟨⟨Z336,Z3359,Z6800,Z336⟩,⟨Z1099,Z4232,Z7553,Z1099⟩,⟨Z1623,Z5016,Z1623,Z1623⟩,⟨Z2329,Z5521,Z2329,Z2329⟩⟩,⟨⟨Z483,Z3539,Z6976,Z483⟩,⟨Z1191,Z4558,Z1191,Z1191⟩,⟨Z1876,(R Z5133 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2550 113),Z5679,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u56 Z2845 56) 64),Z6118,(R u1 Z43 1)⟩,⟨Z775,Z3773,(R Z7293 u16 16),Z775⟩,⟨Z1343,Z4816,Z1343,Z1343⟩,⟨(R u56 Z2052 56),Z5268,(R u56 Z2052 56),(R u56 Z2052 56)⟩⟩,⟨⟨(R u65 Z233 65),(R u45 Z3125 45),Z6478,(R u65 Z233 65)⟩,⟨Z999,Z4096,Z7407,Z999⟩,⟨(R u126 (R u94 Z1552 94) 126),Z4937,(R u126 (R u94 Z1552 94) 126),(R u126 (R u94 Z1552 94) 126)⟩,⟨(R u107 Z2230 107),Z5418,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z363,Z3412,Z6869,Z363⟩,⟨(R u94 Z1130 94),Z4326,Z7623,(R u94 Z1130 94)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5059 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5560,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u43 Z522 43),Z3574,(R Z7053 u16 16),(R u43 Z522 43)⟩,⟨(R u56 Z1208 56),Z4620,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z1918 109),(R Z5158 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z5720,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 Z2863 56),(R Z6238 u16 16),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3847,(R Z7314 u16 16),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1383 u28 28),Z4848,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u56 Z2069 56),Z5302,(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨Z272,Z3211,Z6713,Z272⟩,⟨Z1027,(R Z4134 u78 78),Z7438,Z1027⟩,⟨Z1582,Z4969,Z1582,Z1582⟩,⟨(R u107 Z2270 107),Z5442,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z388,Z3462,(R Z6917 u16 16),Z388⟩,⟨Z1151,Z4404,Z7673,Z1151⟩,⟨Z1778,(R Z5087 u78 78),Z1778,Z1778⟩,⟨(R u49 Z2493 49),Z5607,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3620,Z7149,(R (R Z588 u16 16) u28 28)⟩,⟨Z1233,Z4739,Z1233,Z1233⟩,⟨Z1966,Z5195,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z5762,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2770,Z5831,(R u1 Z8 1)⟩,⟨(R u109 Z659 109),Z3680,Z7204,(R u109 Z659 109)⟩,⟨Z1279,Z4769,Z1279,Z1279⟩,⟨Z1992,Z5227,Z1992,Z1992⟩⟩,⟨⟨Z172,(R u124 Z2988 124),Z6300,Z172⟩,⟨Z929,Z3982,(R Z7341 u16 16),Z929⟩,⟨(R u124 (R u92 Z1454 92) 124),Z4888,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5342,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z320,Z3320,(R Z6768 u16 16),Z320⟩,⟨Z1068,Z4194,Z7508,Z1068⟩,⟨Z1611,Z4997,Z1611,Z1611⟩,⟨(R u109 Z2315 109),Z5483,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z437 65),Z3517,Z6947,(R u65 Z437 65)⟩,⟨Z1179,Z4514,Z1179,Z1179⟩,⟨Z1853,(R Z5118 u78 78),Z1853,Z1853⟩,⟨Z2522,Z5653,Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2832,Z6044,(R u65 Z30 65)⟩,⟨Z750,Z3735,Z7244,Z750⟩,⟨Z1327,Z4793,Z1327,Z1327⟩,⟨Z2034,Z5250,Z2034,Z2034⟩⟩,⟨⟨Z193,(R u124 Z3080 124),Z6430,Z193⟩,⟨Z980,Z4062,(R Z7385 u16 16),Z980⟩,⟨(R u94 Z1495 94),Z4922,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2211 43),Z5376,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z347,Z3378,Z6821,Z347⟩,⟨Z1107,Z4254,Z7570,Z1107⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5028,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u45 Z2334 45),Z5531,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z500,Z3553,Z6986,Z500⟩,⟨Z1195,Z4566,Z1195,Z1195⟩,⟨Z1882,(R Z5140 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2554 113),Z5688,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u56 Z2849 56) 64),(R Z6172 u16 16),(R u65 Z63 65)⟩,⟨Z811,Z3813,(R Z7299 u16 16),Z811⟩,⟨(R u92 Z1347 92),Z4826,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2056,Z5272,Z2056,Z2056⟩⟩,⟨⟨Z247,(R u126 (R u109 Z3141 109) 126),Z6518,Z247⟩,⟨Z1008,Z4100,Z7418,Z1008⟩,⟨(R u126 (R u94 Z1563 94) 126),Z4947,(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,⟨(R u107 Z2238 107),Z5422,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z372,Z3433,Z6874,Z372⟩,⟨Z1134,Z4344,Z7637,Z1134⟩,⟨Z1731,(R Z5064 u78 78),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5576,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u107 Z545 107),Z3589,(R Z7057 u16 16),(R u107 Z545 107)⟩,⟨Z1213,Z4632,Z1213,Z1213⟩,⟨(R u109 Z1931 109),(R Z5165 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),Z5731,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2934 113),(R Z6246 u16 16),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3861,(R Z7320 u16 16),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1389 92),Z4858,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2080,Z5315,Z2080,Z2080⟩⟩,⟨⟨Z285,Z3250,Z6719,Z285⟩,⟨Z1031,(R Z4146 u78 78),Z7464,Z1031⟩,⟨Z1586,Z4974,Z1586,Z1586⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5453,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z392,Z3467,(R Z6921 u16 16),Z392⟩,⟨Z1155,Z4432,Z7680,Z1155⟩,⟨Z1782,(R Z5096 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2505 49),Z5611,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u92 Z594 92),Z3637,(R Z7176 u16 16),(R u92 Z594 92)⟩,⟨Z1244,Z4746,Z1244,Z1244⟩,⟨Z1970,Z5207,Z1970,Z1970⟩,⟨(R u113 Z2708 113),Z5769,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z2780 126),Z5962,(R u1 Z16 1)⟩,⟨(R Z665 u78 78),Z3686,Z7221,(R Z665 u78 78)⟩,⟨Z1292,Z4773,Z1292,Z1292⟩,⟨Z1997,Z5234,Z1997,Z1997⟩⟩,⟨⟨Z177,Z2999,Z6328,Z177⟩,⟨Z933,Z3998,(R Z7349 u16 16),Z933⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z4904 u78 78),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨Z2175,Z5351,Z2175,Z2175⟩⟩,⟨⟨Z328,Z3326,Z6779,Z328⟩,⟨Z1089,Z4210,Z7516,Z1089⟩,⟨Z1615,Z5004,Z1615,Z1615⟩,⟨(R u109 Z2320 109),Z5498,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z455,Z3524,Z6960,Z455⟩,⟨Z1183,Z4528,Z1183,Z1183⟩,⟨Z1861,(R Z5122 u78 78),Z1861,Z1861⟩,⟨(R u49 Z2526 49),Z5662,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨Z35,(R Z2836 u120 120),Z6058,Z35⟩,⟨Z758,Z3758,Z7270,Z758⟩,⟨(R u94 (R u92 Z1334 92) 94),Z4800,(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨Z2043,Z5257,Z2043,Z2043⟩⟩,⟨⟨(R u1 Z206 1),(R u124 (R u92 Z3093 92) 124),Z6442,(R u1 Z206 1)⟩,⟨Z986,Z4076,(R Z7392 u16 16),Z986⟩,⟨(R u94 Z1499 94),Z4926,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2216 43),Z5384,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z351,Z3388,Z6826,Z351⟩,⟨(R Z1117 u30 30),Z4274,Z7574,(R Z1117 u30 30)⟩,⟨(R u92 Z1656 92),Z5035,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u109 Z2357 109),Z5537,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z508 u78 78),Z3560,Z7012,(R Z508 u78 78)⟩,⟨Z1199,Z4571,Z1199,Z1199⟩,⟨Z1887,(R Z5147 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2558 113),Z5701,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 Z2853 56),Z6186,(R u65 Z67 65)⟩,⟨Z822,Z3826,(R Z7303 u16 16),Z822⟩,⟨(R u94 Z1352 94),Z4830,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u56 Z2061 56),Z5284,(R u56 Z2061 56),(R u56 Z2061 56)⟩⟩,⟨⟨Z258,(R u109 Z3150 109),Z6620,Z258⟩,⟨(R u92 Z1017 92),Z4104,Z7426,(R u92 Z1017 92)⟩,⟨Z1574,Z4954,Z1574,Z1574⟩,⟨Z2242,Z5426,Z2242,Z2242⟩⟩,⟨⟨Z380,Z3439,(R Z6901 u16 16),Z380⟩,⟨(R u94 Z1138 94),Z4372,Z7641,(R u94 Z1138 94)⟩,⟨Z1755,(R Z5068 u78 78),Z1755,Z1755⟩,⟨Z2479,Z5592,Z2479,Z2479⟩⟩,⟨⟨(R u107 Z554 107),Z3595,Z7083,(R u107 Z554 107)⟩,⟨(R u56 Z1217 56),Z4672,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1950,(R Z5172 u78 78),Z1950,Z1950⟩,⟨(R Z2652 u60 60),Z5742,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2956,(R Z6262 u16 16),(R u65 Z130 65)⟩,⟨Z883,Z3880,(R Z7326 u16 16),Z883⟩,⟨(R u92 Z1394 92),Z4862,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2088,Z5319,Z2088,Z2088⟩⟩,⟨⟨(R Z295 u78 78),(R Z3260 u128 128),Z6736,(R Z295 u78 78)⟩,⟨(R u92 Z1035 92),(R Z4154 u78 78),Z7476,(R u92 Z1035 92)⟩,⟨Z1590,Z4981,Z1590,Z1590⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5459,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z396,Z3495,(R Z6927 u16 16),Z396⟩,⟨Z1162,Z4452,Z7712,Z1162⟩,⟨(R u43 Z1793 43),(R Z5103 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2509 113),Z5619,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u92 Z603 92),Z3653,(R Z7182 u16 16),(R u92 Z603 92)⟩,⟨(R Z1252 u120 120),(R Z4754 u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1976,Z5212,Z1976,Z1976⟩,⟨(R u113 Z2718 113),Z5782,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z2796 56),Z6006,(R u65 Z21 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z3710,Z7231,(R (R Z695 u16 16) u30 30)⟩,⟨Z1302,Z4778,Z1302,Z1302⟩,⟨Z2020,Z5238,Z2020,Z2020⟩⟩,⟨⟨Z184,(R u124 (R u107 Z3031 107) 124),Z6350,Z184⟩,⟨Z953,Z4010,(R Z7372 u16 16),Z953⟩,⟨Z1479,(R Z4910 u78 78),Z1479,Z1479⟩,⟨Z2180,Z5362,Z2180,Z2180⟩⟩,⟨⟨Z332,Z3339,Z6788,Z332⟩,⟨Z1094,Z4220,Z7541,Z1094⟩,⟨Z1619,Z5012,Z1619,Z1619⟩,⟨(R u109 Z2325 109),Z5511,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z472,Z3531,Z6967,Z472⟩,⟨Z1187,Z4549,Z1187,Z1187⟩,⟨Z1866,(R Z5129 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2530 49),Z5666,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z2841 56),Z6088,(R u1 Z39 1)⟩,⟨Z767,Z3763,Z7281,Z767⟩,⟨(R u94 Z1338 94),Z4812,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2048,Z5261,Z2048,Z2048⟩⟩,⟨⟨(R u65 Z226 65),Z3105,Z6470,(R u65 Z226 65)⟩,⟨Z992,Z4083,Z7399,Z992⟩,⟨Z1506,Z4930,Z1506,Z1506⟩,⟨(R u43 Z2224 43),Z5398,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z356,Z3395,Z6858,Z356⟩,⟨Z1125,Z4310,Z7584,Z1125⟩,⟨(R u94 (R u92 Z1663 92) 94),Z5042,(R u94 (R u92 Z1663 92) 94),(R u94 (R u92 Z1663 92) 94)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5544,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z512,Z3566,(R Z7037 u16 16),Z512⟩,⟨Z1204,Z4587,Z1204,Z1204⟩,⟨(R u45 Z1892 45),(R Z5151 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z5711,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u56 Z2857 56) 64),Z6206,(R u65 Z71 65)⟩,⟨(R Z826 u78 78),Z3830,(R Z7308 u16 16),(R Z826 u78 78)⟩,⟨Z1373,Z4837,Z1373,Z1373⟩,⟨(R u56 Z2065 56),Z5292,(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨Z264,(R u126 (R u94 Z3202 94) 126),Z6666,Z264⟩,⟨(R u92 Z1023 92),(R Z4124 u78 78),Z7430,(R u92 Z1023 92)⟩,⟨Z1578,Z4961,Z1578,Z1578⟩,⟨(R u43 Z2247 43),Z5434,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z384,Z3455,Z6909,Z384⟩,⟨Z1144,Z4388,Z7664,Z1144⟩,⟨Z1770,(R Z5077 u78 78),Z1770,Z1770⟩,⟨(R Z2485 u128 128),Z5599,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z559,Z3616,Z7110,Z559⟩,⟨(R u56 Z1221 56),Z4708,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1959,(R Z5182 u78 78),Z1959,Z1959⟩,⟨(R u124 Z2669 124),Z5755,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩,⟨⟨⟨Z152,(R Z2971 u62 62),(R Z6272 u16 16),Z152⟩,⟨Z900,Z3884,(R Z7330 u16 16),Z900⟩,⟨Z1412,Z4869,Z1412,Z1412⟩,⟨Z2097,Z5327,Z2097,Z2097⟩⟩,⟨⟨Z300,(R u64 (R u56 Z3272 56) 64),Z6757,Z300⟩,⟨Z1046,(R Z4162 u78 78),Z7489,Z1046⟩,⟨Z1603,Z4985,Z1603,Z1603⟩,⟨(R u45 Z2301 45),Z5466,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z400,Z3501,Z6933,Z400⟩,⟨Z1167,Z4474,Z7728,Z1167⟩,⟨(R u107 Z1827 107),(R Z5107 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),Z5627,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u92 Z610 92),Z3660,(R Z7186 u16 16),(R u92 Z610 92)⟩,⟨Z1257,(R Z4758 u78 78),Z1257,Z1257⟩,⟨Z1983,Z5216,Z1983,Z1983⟩,⟨(R u113 Z2726 113),Z5797,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2759 u62 62),Z5818,(R u1 Z4 1)⟩,⟨(R u45 Z628 45),Z3675,Z7196,(R u45 Z628 45)⟩,⟨Z1275,(R Z4763 u78 78),Z1275,Z1275⟩,⟨Z1989,Z5224,Z1989,Z1989⟩⟩,⟨⟨Z162,(R u126 (R u124 Z2984 124) 126),(R Z6286 u16 16),Z162⟩,⟨Z907,Z3976,(R Z7338 u16 16),Z907⟩,⟨(R u124 (R u92 Z1448 92) 124),Z4878,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5339,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z310,Z3317,(R Z6765 u16 16),Z310⟩,⟨Z1064,(R Z4172 u78 78),Z7505,Z1064⟩,⟨Z1608,Z4993,Z1608,Z1608⟩,⟨(R u45 Z2312 45),Z5475,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3510,Z6941,(R u1 Z414 1)⟩,⟨Z1176,Z4496,Z1176,Z1176⟩,⟨Z1841,(R Z5115 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2518 113),Z5638,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2829,Z6034,(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z3719,Z7236,(R Z747 u16 16)⟩,⟨Z1315,Z4788,Z1315,Z1315⟩,⟨Z2028,Z5247,Z2028,Z2028⟩⟩,⟨⟨Z189,(R u107 Z3042 107),Z6418,Z189⟩,⟨Z960,Z4048,(R Z7379 u16 16),Z960⟩,⟨(R Z1490 u30 30),(R Z4915 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2204,Z5373,Z2204,Z2204⟩⟩,⟨⟨Z340,Z3372,Z6801,Z340⟩,⟨Z1101,Z4234,Z7554,Z1101⟩,⟨Z1624,Z5020,Z1624,Z1624⟩,⟨(R u45 Z2330 45),Z5522,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z484,Z3540,Z6977,Z484⟩,⟨Z1192,Z4560,Z1192,Z1192⟩,⟨Z1877,(R Z5137 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2551 113),Z5681,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z2846 56),Z6122,(R u1 Z44 1)⟩,⟨Z776,Z3774,(R Z7294 u16 16),Z776⟩,⟨(R u94 (R u92 Z1344 92) 94),Z4820,(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,⟨Z2053,Z5269,Z2053,Z2053⟩⟩,⟨⟨(R u65 Z237 65),(R u126 (R u109 Z3134 109) 126),Z6482,(R u65 Z237 65)⟩,⟨Z1001,Z4097,Z7411,Z1001⟩,⟨(R u126 (R u94 Z1554 94) 126),Z4940,(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,⟨(R u107 Z2232 107),Z5419,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z365,Z3417,Z6870,Z365⟩,⟨Z1131,Z4328,Z7625,Z1131⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5060 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5561,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u43 Z531 43),Z3575,(R Z7054 u16 16),(R u43 Z531 43)⟩,⟨Z1209,Z4624,Z1209,Z1209⟩,⟨(R u109 Z1924 109),(R Z5159 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z5724,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2893,(R Z6240 u16 16),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3848,(R Z7316 u16 16),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1385 u28 28),Z4849,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2076,Z5306,Z2076,Z2076⟩⟩,⟨⟨Z276,(R u64 Z3218 64),(R Z6715 u16 16),Z276⟩,⟨Z1028,(R Z4136 u78 78),Z7439,Z1028⟩,⟨Z1583,Z4970,Z1583,Z1583⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5444,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z389,Z3463,(R Z6918 u16 16),Z389⟩,⟨Z1152,Z4418,Z7676,Z1152⟩,⟨Z1779,(R Z5088 u78 78),Z1779,Z1779⟩,⟨(R u49 Z2495 49),Z5608,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z589 u28 28),Z3632,(R Z7173 u16 16),(R Z589 u28 28)⟩,⟨Z1235,Z4740,Z1235,Z1235⟩,⟨Z1967,Z5196,Z1967,Z1967⟩,⟨(R u49 Z2688 49),Z5763,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z2777 126),Z5842,(R u1 Z9 1)⟩,⟨(R u109 Z660 109),Z3682,Z7210,(R u109 Z660 109)⟩,⟨Z1281,Z4770,Z1281,Z1281⟩,⟨Z1993,Z5228,Z1993,Z1993⟩⟩,⟨⟨Z173,(R u126 Z2989 126),Z6302,Z173⟩,⟨Z930,Z3984,(R Z7345 u16 16),Z930⟩,⟨(R u124 (R u92 Z1455 92) 124),Z4889,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5344,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z321,Z3322,(R Z6773 u16 16),Z321⟩,⟨Z1070,Z4196,Z7509,Z1070⟩,⟨Z1612,Z5001,Z1612,Z1612⟩,⟨(R u109 Z2316 109),Z5487,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3519,Z6951,(R u65 Z440 65)⟩,⟨Z1180,Z4516,Z1180,Z1180⟩,⟨Z1856,(R Z5119 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2523 49),Z5655,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2833,Z6050,(R u65 Z31 65)⟩,⟨Z752,Z3737,Z7266,Z752⟩,⟨(R (R Z1328 u28 28) u30 30),Z4794,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨Z2035,Z5251,Z2035,Z2035⟩⟩,⟨⟨Z194,(R u124 (R u92 Z3082 92) 124),Z6434,Z194⟩,⟨Z983,Z4064,(R Z7386 u16 16),Z983⟩,⟨(R u94 Z1496 94),Z4923,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2212 43),Z5377,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z348,Z3380,Z6823,Z348⟩,⟨Z1108,Z4256,Z7571,Z1108⟩,⟨(R u94 (R u92 Z1652 92) 94),Z5029,(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,⟨(R u45 Z2336 45),Z5532,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z501,Z3555,Z6988,Z501⟩,⟨Z1196,Z4568,Z1196,Z1196⟩,⟨Z1884,(R Z5141 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2555 113),Z5692,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 Z2850 56),Z6174,(R u65 Z64 65)⟩,⟨Z812,Z3816,(R Z7300 u16 16),Z812⟩,⟨(R u92 Z1348 92),Z4827,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u56 Z2057 56),Z5276,(R u56 Z2057 56),(R u56 Z2057 56)⟩⟩,⟨⟨Z249,(R u109 Z3143 109),Z6614,Z249⟩,⟨(R Z1011 u28 28),Z4101,Z7419,(R Z1011 u28 28)⟩,⟨(R u94 (R Z1566 u78 78) 94),Z4951,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u107 Z2239 107),Z5423,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z377 u16 16),Z3434,(R Z6885 u16 16),(R Z377 u16 16)⟩,⟨(R u94 Z1135 94),Z4352,Z7638,(R u94 Z1135 94)⟩,⟨Z1742,(R Z5065 u78 78),Z1742,Z1742⟩,⟨Z2435,Z5580,Z2435,Z2435⟩⟩,⟨⟨(R u107 Z547 107),Z3591,(R Z7060 u16 16),(R u107 Z547 107)⟩,⟨(R u56 Z1214 56),Z4648,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1939,(R Z5166 u78 78),Z1939,Z1939⟩,⟨Z2626,Z5733,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2937 113),(R Z6248 u16 16),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3866,(R Z7321 u16 16),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1390 92),Z4859,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2082,Z5316,Z2082,Z2082⟩⟩,⟨⟨Z286,Z3252,Z6725,Z286⟩,⟨(R u92 Z1032 92),(R Z4148 u78 78),Z7466,(R u92 Z1032 92)⟩,⟨Z1587,Z4978,Z1587,Z1587⟩,⟨(R u107 Z2275 107),Z5454,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z393,Z3488,(R Z6924 u16 16),Z393⟩,⟨Z1159,Z4442,Z7682,Z1159⟩,⟨Z1784,(R Z5097 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2506 113),Z5612,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u92 Z597 92),Z3639,(R Z7177 u16 16),(R u92 Z597 92)⟩,⟨Z1248,Z4750,Z1248,Z1248⟩,⟨Z1972,Z5208,Z1972,Z1972⟩,⟨(R u113 Z2712 113),Z5773,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2783 u120 120),(R Z5966 u16 16),(R u1 Z18 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z3688,Z7223,(R (R Z692 u16 16) u30 30)⟩,⟨Z1293,Z4774,Z1293,Z1293⟩,⟨Z2006,Z5235,Z2006,Z2006⟩⟩,⟨⟨Z178,(R u43 Z3018 43),Z6334,Z178⟩,⟨Z934,Z4000,(R Z7350 u16 16),Z934⟩,⟨(R u92 Z1460 92),(R Z4907 u78 78),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨Z2176,Z5352,Z2176,Z2176⟩⟩,⟨⟨Z329,Z3327,Z6780,Z329⟩,⟨Z1090,Z4212,Z7517,Z1090⟩,⟨Z1616,Z5006,Z1616,Z1616⟩,⟨(R u109 Z2322 109),Z5502,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z459,Z3525,Z6963,Z459⟩,⟨Z1184,Z4532,Z1184,Z1184⟩,⟨Z1862,(R Z5126 u78 78),Z1862,Z1862⟩,⟨(R u49 Z2527 49),Z5663,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2837 u120 120),Z6072,(R u1 Z36 1)⟩,⟨Z761,Z3759,Z7278,Z761⟩,⟨(R u92 Z1335 92),Z4801,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2044,Z5258,Z2044,Z2044⟩⟩,⟨⟨(R u1 Z213 1),(R u124 (R u92 Z3094 92) 124),Z6462,(R u1 Z213 1)⟩,⟨Z988,Z4080,(R Z7393 u16 16),Z988⟩,⟨(R u94 Z1500 94),Z4927,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2217 43),Z5389,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z352,Z3392,Z6833,Z352⟩,⟨(R Z1119 u30 30),Z4276,Z7575,(R Z1119 u30 30)⟩,⟨(R u92 Z1657 92),Z5036,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5541,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z509,Z3561,Z7027,Z509⟩,⟨Z1201,Z4572,Z1201,Z1201⟩,⟨Z1888,(R Z5148 u78 78),Z1888,Z1888⟩,⟨Z2575,Z5708,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 (R u56 Z2854 56) 64),Z6187,(R u65 Z68 65)⟩,⟨Z823,Z3827,(R Z7304 u16 16),Z823⟩,⟨Z1353,Z4831,Z1353,Z1353⟩,⟨Z2062,Z5286,Z2062,Z2062⟩⟩,⟨⟨Z261,(R u109 Z3151 109),Z6630,Z261⟩,⟨(R u92 Z1020 92),Z4118,Z7427,(R u92 Z1020 92)⟩,⟨Z1575,Z4955,Z1575,Z1575⟩,⟨(R u43 Z2243 43),Z5430,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z381,Z3451,Z6904,Z381⟩,⟨(R u94 Z1139 94),Z4380,Z7661,(R u94 Z1139 94)⟩,⟨Z1756,(R Z5072 u78 78),Z1756,Z1756⟩,⟨(R Z2482 u128 128),Z5593,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z3613,Z7087,(R u107 Z556 107)⟩,⟨Z1218,Z4676,Z1218,Z1218⟩,⟨Z1953,(R Z5173 u78 78),Z1953,Z1953⟩,⟨(R u124 Z2662 124),Z5746,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨Z139,Z2966,(R Z6264 u16 16),Z139⟩,⟨Z894,Z3881,(R Z7327 u16 16),Z894⟩,⟨(R u92 Z1395 92),Z4863,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2090,Z5321,Z2090,Z2090⟩⟩,⟨⟨(R Z297 u78 78),(R Z3261 u128 128),Z6742,(R Z297 u78 78)⟩,⟨Z1038,(R Z4156 u78 78),Z7477,Z1038⟩,⟨Z1591,Z4982,Z1591,Z1591⟩,⟨(R u45 Z2297 45),Z5463,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z397,Z3496,(R Z6928 u16 16),Z397⟩,⟨Z1164,Z4468,Z7719,Z1164⟩,⟨(R u107 Z1815 107),(R Z5104 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),Z5620,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u92 Z605 92),Z3654,(R Z7183 u16 16),(R u92 Z605 92)⟩,⟨(R Z1253 u120 120),(R Z4755 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1979,Z5213,Z1979,Z1979⟩,⟨(R u113 Z2719 113),Z5789,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z2797 56),Z6008,(R u65 Z22 65)⟩,⟨(R Z696 u30 30),Z3712,Z7232,(R Z696 u30 30)⟩,⟨Z1304,Z4779,Z1304,Z1304⟩,⟨Z2021,Z5240,Z2021,Z2021⟩⟩,⟨⟨Z185,(R u124 (R u107 Z3033 107) 124),Z6354,Z185⟩,⟨Z954,Z4012,(R Z7373 u16 16),Z954⟩,⟨Z1484,(R Z4911 u78 78),Z1484,Z1484⟩,⟨Z2199,Z5363,Z2199,Z2199⟩⟩,⟨⟨Z333,Z3352,Z6789,Z333⟩,⟨Z1095,Z4224,Z7542,Z1095⟩,⟨Z1620,Z5013,Z1620,Z1620⟩,⟨(R u109 Z2326 109),Z5515,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z475,Z3533,Z6969,Z475⟩,⟨Z1188,Z4552,Z1188,Z1188⟩,⟨Z1869,(R Z5130 u78 78),Z1869,Z1869⟩,⟨(R u49 Z2531 49),Z5667,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u56 Z2842 56) 64),Z6102,(R u1 Z40 1)⟩,⟨Z772,Z3765,Z7283,Z772⟩,⟨(R u94 Z1339 94),Z4813,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2049,Z5262,Z2049,Z2049⟩⟩,⟨⟨(R u65 Z227 65),(R u45 Z3119 45),Z6472,(R u65 Z227 65)⟩,⟨Z993,Z4084,Z7400,Z993⟩,⟨Z1507,Z4931,Z1507,Z1507⟩,⟨(R u43 Z2225 43),Z5403,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z357,Z3399,Z6859,Z357⟩,⟨(R u94 Z1126 94),Z4312,Z7608,(R u94 Z1126 94)⟩,⟨(R u94 Z1665 94),Z5046,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5545,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u43 Z516 43),Z3569,Z7041,(R u43 Z516 43)⟩,⟨(R u56 Z1205 56),Z4588,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 Z1899 45),(R Z5152 u78 78),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2591 49),Z5712,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨Z87,(R u64 (R u56 Z2858 56) 64),Z6218,Z87⟩,⟨(R Z827 u78 78),Z3832,(R Z7309 u16 16),(R Z827 u78 78)⟩,⟨Z1378,Z4839,Z1378,Z1378⟩,⟨(R u56 Z2066 56),Z5293,(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨Z265,(R u126 (R u94 Z3203 94) 126),Z6674,Z265⟩,⟨(R u92 Z1024 92),(R Z4128 u78 78),Z7431,(R u92 Z1024 92)⟩,⟨Z1579,Z4965,Z1579,Z1579⟩,⟨(R u43 Z2249 43),Z5435,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z385,Z3456,Z6911,Z385⟩,⟨Z1148,Z4392,Z7665,Z1148⟩,⟨Z1771,(R Z5078 u78 78),Z1771,Z1771⟩,⟨(R Z2486 u128 128),Z5600,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z565,Z3617,Z7112,Z565⟩,⟨Z1228,(R Z4733 u78 78),Z1228,Z1228⟩,⟨Z1962,(R Z5186 u78 78),Z1962,Z1962⟩,⟨(R u124 Z2674 124),Z5756,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩,⟨⟨⟨Z158,(R u126 (R u124 Z2973 124) 126),(R Z6274 u16 16),Z158⟩,⟨Z901,Z3885,(R Z7332 u16 16),Z901⟩,⟨(R u124 (R u92 Z1443 92) 124),Z4870,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R Z2098 u120 120),Z5328,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z304,(R u64 (R u56 Z3273 56) 64),Z6758,Z304⟩,⟨Z1050,(R Z4164 u78 78),Z7490,Z1050⟩,⟨Z1604,Z4986,Z1604,Z1604⟩,⟨(R u45 Z2306 45),Z5467,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z401,Z3503,Z6934,Z401⟩,⟨Z1170,Z4476,Z7808,Z1170⟩,⟨(R u107 Z1828 107),(R Z5108 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),Z5631,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z613,Z3665,Z7189,Z613⟩,⟨Z1258,(R Z4759 u78 78),Z1258,Z1258⟩,⟨Z1985,Z5217,Z1985,Z1985⟩,⟨Z2731,Z5802,Z2731,Z2731⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z2768 126),Z5823,(R u1 Z5 1)⟩,⟨(R u45 Z634 45),Z3677,Z7198,(R u45 Z634 45)⟩,⟨Z1276,(R Z4767 u78 78),Z1276,Z1276⟩,⟨Z1990,Z5225,Z1990,Z1990⟩⟩,⟨⟨Z164,(R u126 (R u124 Z2985 124) 126),(R Z6288 u16 16),Z164⟩,⟨Z908,(R Z3978 u78 78),(R Z7339 u16 16),Z908⟩,⟨(R u124 (R u92 Z1449 92) 124),Z4882,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5340,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z317,Z3318,(R Z6766 u16 16),Z317⟩,⟨Z1065,(R Z4186 u78 78),Z7506,Z1065⟩,⟨Z1609,Z4994,Z1609,Z1609⟩,⟨(R u109 Z2313 109),Z5476,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z429,Z3512,Z6942,Z429⟩,⟨Z1177,Z4510,Z1177,Z1177⟩,⟨Z1849,(R Z5116 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2520 113),Z5642,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2830,(R Z6038 u16 16),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z3724,Z7240,(R Z748 u16 16)⟩,⟨Z1316,Z4789,Z1316,Z1316⟩,⟨Z2029,Z5248,Z2029,Z2029⟩⟩,⟨⟨Z190,(R u107 Z3044 107),Z6422,Z190⟩,⟨Z962,(R Z4052 u78 78),(R Z7380 u16 16),Z962⟩,⟨(R u94 Z1493 94),(R Z4916 u78 78),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨Z2205,Z5374,Z2205,Z2205⟩⟩,⟨⟨Z343,Z3373,Z6812,Z343⟩,⟨Z1102,Z4236,Z7555,Z1102⟩,⟨Z1625,Z5022,Z1625,Z1625⟩,⟨(R u45 Z2331 45),Z5526,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z485,Z3542,Z6978,Z485⟩,⟨Z1193,Z4562,Z1193,Z1193⟩,⟨Z1879,(R Z5138 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2552 113),Z5682,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z2847 56),Z6146,(R u1 Z45 1)⟩,⟨Z808,Z3800,(R Z7295 u16 16),Z808⟩,⟨(R u94 (R u92 Z1345 92) 94),Z4821,(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,⟨Z2054,Z5270,Z2054,Z2054⟩⟩,⟨⟨(R u65 Z239 65),(R u126 (R u109 Z3137 109) 126),Z6486,(R u65 Z239 65)⟩,⟨Z1002,Z4098,Z7412,Z1002⟩,⟨(R u126 (R u94 Z1558 94) 126),Z4942,(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,⟨(R u107 Z2233 107),Z5420,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z366,Z3418,Z6871,Z366⟩,⟨(R u94 Z1132 94),Z4330,Z7628,(R u94 Z1132 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5061 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5567,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u43 Z532 43),Z3577,(R Z7055 u16 16),(R u43 Z532 43)⟩,⟨(R u56 Z1210 56),Z4626,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1925 109),(R Z5160 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z5726,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u49 Z2902 49),(R Z6242 u16 16),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3849,(R Z7317 u16 16),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1387 92),Z4853,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2077,Z5313,Z2077,Z2077⟩⟩,⟨⟨Z277,(R u64 Z3220 64),Z6716,Z277⟩,⟨(R u92 Z1029 92),(R Z4142 u78 78),Z7440,(R u92 Z1029 92)⟩,⟨Z1584,Z4971,Z1584,Z1584⟩,⟨(R u107 Z2272 107),Z5447,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z390,Z3464,(R Z6919 u16 16),Z390⟩,⟨Z1153,Z4420,Z7678,Z1153⟩,⟨Z1780,(R Z5089 u78 78),Z1780,Z1780⟩,⟨(R u49 Z2499 49),Z5609,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3633,(R Z7174 u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨Z1239,Z4741,Z1239,Z1239⟩,⟨Z1968,Z5198,Z1968,Z1968⟩,⟨(R u49 Z2694 49),Z5767,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z2778 126),Z5846,(R u1 Z12 1)⟩,⟨(R u109 Z663 109),Z3683,Z7211,(R u109 Z663 109)⟩,⟨Z1286,Z4771,Z1286,Z1286⟩,⟨Z1994,Z5229,Z1994,Z1994⟩⟩,⟨⟨Z174,(R u126 Z2990 126),Z6306,Z174⟩,⟨Z931,Z3986,(R Z7347 u16 16),Z931⟩,⟨(R u124 (R u92 Z1457 92) 124),Z4893,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5346,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z323,Z3324,(R Z6774 u16 16),Z323⟩,⟨Z1072,Z4200,Z7510,Z1072⟩,⟨Z1613,Z5002,Z1613,Z1613⟩,⟨(R u109 Z2317 109),Z5493,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3521,Z6953,(R u65 Z446 65)⟩,⟨Z1181,Z4520,Z1181,Z1181⟩,⟨Z1858,(R Z5120 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2524 49),Z5657,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2834 u120 120),Z6052,(R u65 Z32 65)⟩,⟨Z753,Z3739,Z7268,Z753⟩,⟨(R (R Z1330 u28 28) u30 30),Z4798,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2038,Z5252,Z2038,Z2038⟩⟩,⟨⟨(R u1 Z195 1),(R u124 (R u92 Z3087 92) 124),Z6436,(R u1 Z195 1)⟩,⟨Z984,Z4070,(R Z7388 u16 16),Z984⟩,⟨(R u94 Z1497 94),Z4924,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2213 43),Z5381,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z349,Z3382,Z6824,Z349⟩,⟨Z1111,Z4270,Z7572,Z1111⟩,⟨(R u94 Z1653 94),Z5030,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u45 Z2338 45),Z5534,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z506 u78 78),Z3557,Z7009,(R Z506 u78 78)⟩,⟨Z1197,Z4569,Z1197,Z1197⟩,⟨Z1885,(R Z5142 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2556 113),Z5693,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u56 Z2851 56) 64),Z6178,(R u65 Z65 65)⟩,⟨Z813,Z3817,(R Z7301 u16 16),Z813⟩,⟨(R u94 Z1350 94),Z4828,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2058,Z5279,Z2058,Z2058⟩⟩,⟨⟨Z251,(R u109 Z3145 109),Z6616,Z251⟩,⟨(R Z1014 u28 28),Z4102,Z7421,(R Z1014 u28 28)⟩,⟨Z1572,Z4952,Z1572,Z1572⟩,⟨(R u107 Z2240 107),Z5424,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z378 u16 16),Z3436,Z6889,(R Z378 u16 16)⟩,⟨(R u94 Z1136 94),Z4366,Z7639,(R u94 Z1136 94)⟩,⟨Z1743,(R Z5066 u78 78),Z1743,Z1743⟩,⟨(R Z2457 u16 16),Z5587,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u107 Z548 107),Z3593,(R Z7064 u16 16),(R u107 Z548 107)⟩,⟨Z1215,Z4652,Z1215,Z1215⟩,⟨Z1943,(R Z5167 u78 78),Z1943,Z1943⟩,⟨Z2628,Z5737,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2942,(R Z6250 u16 16),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3868,(R Z7324 u16 16),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1391 92),Z4860,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2084,Z5317,Z2084,Z2084⟩⟩,⟨⟨Z289,Z3255,Z6726,Z289⟩,⟨(R u92 Z1033 92),(R Z4150 u78 78),Z7474,(R u92 Z1033 92)⟩,⟨Z1588,Z4979,Z1588,Z1588⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5455,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z394,Z3491,(R Z6925 u16 16),Z394⟩,⟨Z1160,Z4444,Z7683,Z1160⟩,⟨(R u43 Z1789 43),(R Z5101 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),Z5616,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u92 Z599 92),Z3641,(R Z7180 u16 16),(R u92 Z599 92)⟩,⟨(R Z1249 u120 120),(R Z4751 u78 78),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1973,Z5209,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z5774,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2787,Z5970,(R u65 Z19 65)⟩,⟨(R Z693 u16 16),Z3707,Z7227,(R Z693 u16 16)⟩,⟨Z1299,Z4775,Z1299,Z1299⟩,⟨Z2017,Z5236,Z2017,Z2017⟩⟩,⟨⟨Z179,(R u43 Z3019 43),Z6336,Z179⟩,⟨Z936,Z4002,(R Z7351 u16 16),Z936⟩,⟨Z1466,(R Z4908 u78 78),Z1466,Z1466⟩,⟨Z2177,Z5353,Z2177,Z2177⟩⟩,⟨⟨Z330,Z3328,Z6781,Z330⟩,⟨Z1091,Z4214,Z7518,Z1091⟩,⟨Z1617,Z5007,Z1617,Z1617⟩,⟨(R u109 Z2323 109),Z5509,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z466,Z3527,Z6964,Z466⟩,⟨Z1185,Z4534,Z1185,Z1185⟩,⟨Z1863,(R Z5127 u78 78),Z1863,Z1863⟩,⟨(R u49 Z2528 49),Z5664,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2838 u120 120),Z6082,(R u1 Z37 1)⟩,⟨Z762,Z3760,Z7279,Z762⟩,⟨(R u92 Z1336 92),Z4802,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2046,Z5259,Z2046,Z2046⟩⟩,⟨⟨(R u65 Z221 65),(R u124 (R u92 Z3098 92) 124),Z6464,(R u65 Z221 65)⟩,⟨Z989,Z4081,(R Z7395 u16 16),Z989⟩,⟨(R u94 Z1501 94),Z4928,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u43 Z2222 43),Z5391,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z353,Z3393,Z6834,Z353⟩,⟨(R Z1121 u30 30),Z4294,Z7576,(R Z1121 u30 30)⟩,⟨Z1659,Z5037,Z1659,Z1659⟩,⟨(R u109 Z2360 109),Z5542,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z510 u78 78),Z3563,Z7028,(R Z510 u78 78)⟩,⟨Z1202,Z4585,Z1202,Z1202⟩,⟨Z1889,(R Z5149 u78 78),Z1889,Z1889⟩,⟨(R u49 Z2576 49),Z5709,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u56 Z2855 56) 64),Z6188,(R u65 Z69 65)⟩,⟨(R Z824 u78 78),Z3828,(R Z7305 u16 16),(R Z824 u78 78)⟩,⟨Z1360,Z4832,Z1360,Z1360⟩,⟨(R u56 Z2063 56),Z5287,(R u56 Z2063 56),(R u56 Z2063 56)⟩⟩,⟨⟨Z262,(R u126 (R u94 Z3191 94) 126),Z6638,Z262⟩,⟨Z1021,Z4120,Z7428,Z1021⟩,⟨Z1576,Z4956,Z1576,Z1576⟩,⟨(R u43 Z2244 43),Z5431,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z382,Z3452,Z6905,Z382⟩,⟨Z1140,Z4382,Z7662,Z1140⟩,⟨Z1768,(R Z5073 u78 78),Z1768,Z1768⟩,⟨Z2483,Z5597,Z2483,Z2483⟩⟩,⟨⟨(R u107 Z557 107),Z3614,Z7095,(R u107 Z557 107)⟩,⟨(R u56 Z1219 56),Z4692,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1955,(R Z5177 u78 78),Z1955,Z1955⟩,⟨(R u124 Z2663 124),Z5753,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z2968 u60 60) u62 62),(R Z6266 u16 16),Z141⟩,⟨Z895,Z3882,(R Z7328 u16 16),Z895⟩,⟨Z1400,Z4867,Z1400,Z1400⟩,⟨Z2093,Z5322,Z2093,Z2093⟩⟩,⟨⟨(R Z298 u78 78),(R Z3262 u128 128),(R Z6748 u16 16),(R Z298 u78 78)⟩,⟨Z1042,(R Z4158 u78 78),Z7479,Z1042⟩,⟨Z1592,Z4983,Z1592,Z1592⟩,⟨(R u45 Z2299 45),Z5464,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z398,Z3498,(R Z6930 u16 16),Z398⟩,⟨Z1165,Z4470,Z7721,Z1165⟩,⟨(R u107 Z1818 107),(R Z5105 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),Z5624,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u92 Z607 92),Z3656,(R Z7184 u16 16),(R u92 Z607 92)⟩,⟨Z1254,(R Z4756 u78 78),Z1254,Z1254⟩,⟨Z1981,Z5214,Z1981,Z1981⟩,⟨(R u113 Z2720 113),Z5790,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2807,Z6010,(R u65 Z23 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z3713,Z7233,(R (R Z697 u16 16) u30 30)⟩,⟨Z1305,Z4783,Z1305,Z1305⟩,⟨Z2022,Z5241,Z2022,Z2022⟩⟩,⟨⟨Z186,(R u124 (R u107 Z3035 107) 124),Z6358,Z186⟩,⟨Z957,Z4020,(R Z7374 u16 16),Z957⟩,⟨(R Z1487 u30 30),(R Z4912 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨Z2201,Z5365,Z2201,Z2201⟩⟩,⟨⟨Z334,Z3353,Z6794,Z334⟩,⟨Z1096,Z4228,Z7546,Z1096⟩,⟨Z1621,Z5014,Z1621,Z1621⟩,⟨(R u109 Z2327 109),Z5516,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z477,Z3536,Z6971,Z477⟩,⟨Z1189,Z4554,Z1189,Z1189⟩,⟨Z1870,(R Z5131 u78 78),Z1870,Z1870⟩,⟨(R u49 Z2532 49),Z5671,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z2843 56),(R Z6106 u16 16),(R u1 Z41 1)⟩,⟨Z773,Z3767,Z7287,Z773⟩,⟨(R u94 Z1340 94),Z4814,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2050,Z5263,Z2050,Z2050⟩⟩,⟨⟨(R u65 Z231 65),(R u45 Z3121 45),Z6474,(R u65 Z231 65)⟩,⟨Z995,Z4088,Z7405,Z995⟩,⟨Z1518,Z4932,Z1518,Z1518⟩,⟨(R u107 Z2226 107),Z5407,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z359,Z3401,Z6863,Z359⟩,⟨Z1127,Z4318,Z7614,Z1127⟩,⟨(R u92 Z1668 92),Z5050,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5546,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u43 Z519 43),Z3570,Z7042,(R u43 Z519 43)⟩,⟨Z1206,Z4590,Z1206,Z1206⟩,⟨(R u45 Z1905 45),(R Z5156 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2602 113),Z5716,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u56 Z2859 56),(R Z6234 u16 16),(R u1 Z89 1)⟩,⟨Z828,Z3842,(R Z7312 u16 16),Z828⟩,⟨(R Z1381 u28 28),Z4843,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2067,Z5297,Z2067,Z2067⟩⟩,⟨⟨Z267,(R u126 (R u94 Z3204 94) 126),Z6676,Z267⟩,⟨Z1025,(R Z4130 u78 78),Z7432,Z1025⟩,⟨Z1580,Z4966,Z1580,Z1580⟩,⟨(R u43 Z2251 43),Z5436,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z386,Z3458,Z6913,Z386⟩,⟨Z1149,Z4400,Z7667,Z1149⟩,⟨Z1774,(R Z5082 u78 78),Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z5602,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3618,Z7114,(R (R Z586 u16 16) u28 28)⟩,⟨Z1229,Z4737,Z1229,Z1229⟩,⟨Z1964,Z5193,Z1964,Z1964⟩,⟨(R Z2677 u120 120),Z5760,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨Z159,(R u124 Z2975 124),(R Z6278 u16 16),Z159⟩,⟨Z904,Z3886,(R Z7335 u16 16),Z904⟩,⟨(R u92 Z1445 92),Z4871,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2099 u120 120),Z5329,(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z307,(R u64 Z3274 64),Z6759,Z307⟩,⟨Z1056,(R Z4166 u78 78),Z7495,Z1056⟩,⟨Z1605,Z4990,Z1605,Z1605⟩,⟨(R u45 Z2309 45),Z5468,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z402,Z3505,Z6935,Z402⟩,⟨Z1172,Z4488,Z7809,Z1172⟩,⟨(R u107 Z1830 107),(R Z5109 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2515 113),Z5632,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z618,Z3671,Z7190,Z618⟩,⟨Z1260,(R Z4760 u78 78),Z1260,Z1260⟩,⟨Z1986,Z5221,Z1986,Z1986⟩,⟨Z2734,Z5806,Z2734,Z2734⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z2769 126),Z5827,(R u1 Z7 1)⟩,⟨(R u109 Z657 109),Z3679,Z7203,(R u109 Z657 109)⟩,⟨Z1278,Z4768,Z1278,Z1278⟩,⟨Z1991,Z5226,Z1991,Z1991⟩⟩,⟨⟨Z165,(R u124 Z2986 124),Z6298,Z165⟩,⟨Z921,(R Z3980 u78 78),(R Z7340 u16 16),Z921⟩,⟨(R u124 (R u92 Z1452 92) 124),Z4884,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5341,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z319,Z3319,(R Z6767 u16 16),Z319⟩,⟨Z1067,(R Z4188 u78 78),Z7507,Z1067⟩,⟨Z1610,Z4996,Z1610,Z1610⟩,⟨(R u109 Z2314 109),Z5480,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3514,Z6944,(R u65 Z434 65)⟩,⟨Z1178,Z4512,Z1178,Z1178⟩,⟨Z1850,(R Z5117 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z5646,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2831,Z6042,(R u65 Z29 65)⟩,⟨(R Z749 u16 16),Z3733,Z7242,(R Z749 u16 16)⟩,⟨Z1317,Z4792,Z1317,Z1317⟩,⟨Z2032,Z5249,Z2032,Z2032⟩⟩,⟨⟨Z192,(R u107 Z3045 107),Z6426,Z192⟩,⟨Z979,Z4056,(R Z7384 u16 16),Z979⟩,⟨(R u94 Z1494 94),(R Z4920 u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨Z2206,Z5375,Z2206,Z2206⟩⟩,⟨⟨Z346,Z3375,Z6814,Z346⟩,⟨Z1105,Z4252,Z7567,Z1105⟩,⟨(R u64 Z1634 64),Z5023,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 Z2333 45),Z5527,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z489,Z3543,Z6980,Z489⟩,⟨Z1194,Z4564,Z1194,Z1194⟩,⟨Z1880,(R Z5139 u78 78),Z1880,Z1880⟩,⟨(R u113 Z2553 113),Z5686,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u56 Z2848 56) 64),(R Z6170 u16 16),(R u65 Z62 65)⟩,⟨Z810,Z3810,(R Z7296 u16 16),Z810⟩,⟨(R u94 (R u92 Z1346 92) 94),Z4825,(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,⟨(R u56 Z2055 56),Z5271,(R u56 Z2055 56),(R u56 Z2055 56)⟩⟩,⟨⟨Z244,(R u126 (R u109 Z3139 109) 126),Z6510,Z244⟩,⟨Z1005,Z4099,Z7415,Z1005⟩,⟨(R u126 (R u94 Z1560 94) 126),Z4946,(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,⟨(R u107 Z2234 107),Z5421,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z369,Z3432,Z6872,Z369⟩,⟨Z1133,Z4332,Z7635,Z1133⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5063 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5572,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u107 Z542 107),Z3578,(R Z7056 u16 16),(R u107 Z542 107)⟩,⟨(R u56 Z1211 56),Z4628,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1930 109),(R Z5164 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),Z5727,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u113 Z2928 113),(R Z6244 u16 16),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3854,(R Z7318 u16 16),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1388 92),Z4854,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2079,Z5314,Z2079,Z2079⟩⟩,⟨⟨Z283,Z3237,Z6718,Z283⟩,⟨(R u92 Z1030 92),(R Z4144 u78 78),Z7463,(R u92 Z1030 92)⟩,⟨Z1585,Z4973,Z1585,Z1585⟩,⟨(R u107 Z2273 107),Z5449,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z391,Z3465,(R Z6920 u16 16),Z391⟩,⟨Z1154,Z4430,Z7679,Z1154⟩,⟨Z1781,(R Z5092 u78 78),Z1781,Z1781⟩,⟨(R u49 Z2503 49),Z5610,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3635,(R Z7175 u16 16),(R (R Z591 u16 16) u28 28)⟩,⟨Z1241,Z4745,Z1241,Z1241⟩,⟨Z1969,Z5203,Z1969,Z1969⟩,⟨(R u49 Z2700 49),Z5768,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2779,Z5856,(R u1 Z14 1)⟩,⟨(R u109 Z664 109),Z3684,Z7215,(R u109 Z664 109)⟩,⟨Z1287,Z4772,Z1287,Z1287⟩,⟨Z1995,Z5230,Z1995,Z1995⟩⟩,⟨⟨Z176,(R u126 Z2991 126),Z6326,Z176⟩,⟨Z932,Z3996,(R Z7348 u16 16),Z932⟩,⟨(R u124 (R u92 Z1458 92) 124),Z4897,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2155,Z5347,Z2155,Z2155⟩⟩,⟨⟨Z326,Z3325,(R Z6775 u16 16),Z326⟩,⟨Z1082,Z4202,Z7514,Z1082⟩,⟨Z1614,Z5003,Z1614,Z1614⟩,⟨(R u109 Z2319 109),Z5494,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z449 65),Z3522,Z6959,(R u65 Z449 65)⟩,⟨Z1182,Z4524,Z1182,Z1182⟩,⟨Z1859,(R Z5121 u78 78),Z1859,Z1859⟩,⟨(R u49 Z2525 49),Z5658,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2835 u120 120),Z6054,(R u65 Z34 65)⟩,⟨Z756,Z3756,Z7269,Z756⟩,⟨(R (R Z1333 u28 28) u30 30),Z4799,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2041,Z5253,Z2041,Z2041⟩⟩,⟨⟨(R u1 Z200 1),(R u124 Z3092 124),Z6438,(R u1 Z200 1)⟩,⟨Z985,Z4072,(R Z7389 u16 16),Z985⟩,⟨(R u94 Z1498 94),Z4925,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2214 43),Z5382,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z350,Z3385,Z6825,Z350⟩,⟨Z1114,Z4272,Z7573,Z1114⟩,⟨(R u94 Z1654 94),Z5031,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2356 109),Z5536,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z507 u78 78),Z3559,Z7010,(R Z507 u78 78)⟩,⟨Z1198,Z4570,Z1198,Z1198⟩,⟨Z1886,(R Z5143 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2557 113),Z5697,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u56 Z2852 56),Z6182,(R u65 Z66 65)⟩,⟨Z821,Z3823,(R Z7302 u16 16),Z821⟩,⟨(R u94 Z1351 94),Z4829,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u56 Z2059 56),Z5280,(R u56 Z2059 56),(R u56 Z2059 56)⟩⟩,⟨⟨Z255,(R u109 Z3147 109),Z6618,Z255⟩,⟨(R Z1015 u28 28),Z4103,Z7423,(R Z1015 u28 28)⟩,⟨Z1573,Z4953,Z1573,Z1573⟩,⟨(R u107 Z2241 107),Z5425,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z379 u16 16),Z3437,Z6895,(R Z379 u16 16)⟩,⟨Z1137,Z4368,Z7640,Z1137⟩,⟨Z1754,(R Z5067 u78 78),Z1754,Z1754⟩,⟨Z2476,Z5588,Z2476,Z2476⟩⟩,⟨⟨(R u107 Z551 107),Z3594,(R Z7065 u16 16),(R u107 Z551 107)⟩,⟨(R u56 Z1216 56),Z4656,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1949,(R Z5171 u78 78),Z1949,Z1949⟩,⟨(R u56 Z2647 56),Z5738,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2946,(R Z6252 u16 16),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3875,(R Z7325 u16 16),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1392 92),Z4861,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2086,Z5318,Z2086,Z2086⟩⟩,⟨⟨(R Z294 u78 78),(R Z3258 u128 128),Z6727,(R Z294 u78 78)⟩,⟨Z1034,(R Z4152 u78 78),Z7475,Z1034⟩,⟨Z1589,Z4980,Z1589,Z1589⟩,⟨(R u107 Z2277 107),Z5458,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z395,Z3493,(R Z6926 u16 16),Z395⟩,⟨Z1161,Z4450,Z7710,Z1161⟩,⟨(R u43 Z1792 43),(R Z5102 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2508 113),Z5617,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z602,Z3652,(R Z7181 u16 16),Z602⟩,⟨(R Z1251 u120 120),(R Z4753 u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1975,Z5210,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z5778,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u56 Z2795 56),Z5978,(R u65 Z20 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z3708,Z7230,(R (R Z694 u16 16) u30 30)⟩,⟨Z1301,Z4776,Z1301,Z1301⟩,⟨Z2018,Z5237,Z2018,Z2018⟩⟩,⟨⟨Z180,(R u124 (R u107 Z3028 107) 124),Z6338,Z180⟩,⟨Z941,Z4008,(R Z7371 u16 16),Z941⟩,⟨Z1477,(R Z4909 u78 78),Z1477,Z1477⟩,⟨Z2178,Z5358,Z2178,Z2178⟩⟩,⟨⟨Z331,Z3337,Z6787,Z331⟩,⟨Z1093,Z4216,Z7539,Z1093⟩,⟨Z1618,Z5011,Z1618,Z1618⟩,⟨(R u109 Z2324 109),Z5510,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z471,Z3528,Z6966,Z471⟩,⟨Z1186,Z4536,Z1186,Z1186⟩,⟨Z1864,(R Z5128 u78 78),Z1864,Z1864⟩,⟨(R u49 Z2529 49),Z5665,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2839,Z6086,(R u1 Z38 1)⟩,⟨Z764,Z3761,Z7280,Z764⟩,⟨(R u92 Z1337 92),Z4803,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2047,Z5260,Z2047,Z2047⟩⟩,⟨⟨(R u65 Z225 65),(R (R u124 Z3099 124) u128 128),Z6466,(R u65 Z225 65)⟩,⟨Z990,Z4082,Z7398,Z990⟩,⟨Z1503,Z4929,Z1503,Z1503⟩,⟨(R u43 Z2223 43),Z5392,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z354,Z3394,Z6857,Z354⟩,⟨(R u94 Z1123 94),Z4296,Z7580,(R u94 Z1123 94)⟩,⟨(R u94 (R u92 Z1662 92) 94),Z5041,(R u94 (R u92 Z1662 92) 94),(R u94 (R u92 Z1662 92) 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5543,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z511 u78 78),Z3564,Z7032,(R Z511 u78 78)⟩,⟨Z1203,Z4586,Z1203,Z1203⟩,⟨Z1890,(R Z5150 u78 78),Z1890,Z1890⟩,⟨(R u49 Z2579 49),Z5710,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u56 Z2856 56),Z6204,(R u65 Z70 65)⟩,⟨(R Z825 u78 78),Z3829,(R Z7307 u16 16),(R Z825 u78 78)⟩,⟨Z1371,Z4833,Z1371,Z1371⟩,⟨Z2064,Z5291,Z2064,Z2064⟩⟩,⟨⟨Z263,(R u126 (R u94 Z3193 94) 126),Z6658,Z263⟩,⟨Z1022,(R Z4122 u78 78),Z7429,Z1022⟩,⟨Z1577,Z4959,Z1577,Z1577⟩,⟨(R u43 Z2246 43),Z5433,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z383,Z3454,Z6906,Z383⟩,⟨(R u94 Z1141 94),Z4384,Z7663,(R u94 Z1141 94)⟩,⟨Z1769,(R Z5076 u78 78),Z1769,Z1769⟩,⟨(R Z2484 u128 128),Z5598,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z3615,Z7099,(R u107 Z558 107)⟩,⟨(R u56 Z1220 56),Z4706,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1956,(R Z5178 u78 78),Z1956,Z1956⟩,⟨(R u124 Z2668 124),Z5754,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨Z146,(R Z2970 u60 60),(R Z6270 u16 16),Z146⟩,⟨Z896,Z3883,(R Z7329 u16 16),Z896⟩,⟨Z1403,Z4868,Z1403,Z1403⟩,⟨(R Z2096 u120 120),Z5326,(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨(R Z299 u78 78),Z3263,Z6752,(R Z299 u78 78)⟩,⟨Z1044,(R Z4160 u78 78),Z7484,Z1044⟩,⟨Z1602,Z4984,Z1602,Z1602⟩,⟨(R u45 Z2300 45),Z5465,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z399,Z3500,Z6932,Z399⟩,⟨Z1166,Z4472,Z7723,Z1166⟩,⟨(R u107 Z1819 107),(R Z5106 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),Z5626,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u92 Z608 92),Z3658,(R Z7185 u16 16),(R u92 Z608 92)⟩,⟨Z1255,(R Z4757 u78 78),Z1255,Z1255⟩,⟨Z1982,Z5215,Z1982,Z1982⟩,⟨(R u113 Z2725 113),Z5791,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2827,Z6018,(R u65 Z24 65)⟩,⟨Z724,Z3715,Z7234,Z724⟩,⟨Z1306,Z4784,Z1306,Z1306⟩,⟨Z2025,Z5242,Z2025,Z2025⟩⟩,⟨⟨Z187,(R u107 Z3037 107),Z6402,Z187⟩,⟨Z958,Z4032,(R Z7375 u16 16),Z958⟩,⟨(R Z1488 u30 30),(R Z4913 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2202,Z5368,Z2202,Z2202⟩⟩,⟨⟨Z335,Z3357,Z6795,Z335⟩,⟨Z1098,Z4230,Z7552,Z1098⟩,⟨Z1622,Z5015,Z1622,Z1622⟩,⟨(R u109 Z2328 109),Z5520,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z478,Z3538,Z6975,Z478⟩,⟨Z1190,Z4556,Z1190,Z1190⟩,⟨Z1875,(R Z5132 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2549 113),Z5675,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z2844 56),(R Z6108 u16 16),(R u1 Z42 1)⟩,⟨Z774,Z3769,Z7288,Z774⟩,⟨Z1342,Z4815,Z1342,Z1342⟩,⟨Z2051,Z5267,Z2051,Z2051⟩⟩,⟨⟨(R u65 Z232 65),(R u45 Z3124 45),Z6476,(R u65 Z232 65)⟩,⟨Z996,Z4092,Z7406,Z996⟩,⟨(R u126 (R u94 Z1549 94) 126),Z4936,(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,⟨(R u107 Z2228 107),Z5411,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z360,Z3403,Z6864,Z360⟩,⟨(R u94 Z1129 94),Z4320,Z7620,(R u94 Z1129 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5057 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5550,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u43 Z521 43),Z3572,Z7045,(R u43 Z521 43)⟩,⟨Z1207,Z4598,Z1207,Z1207⟩,⟨Z1913,(R Z5157 u78 78),Z1913,Z1913⟩,⟨(R u113 Z2603 113),Z5718,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u56 Z2860 56) 64),(R Z6236 u16 16),(R u1 Z91 1)⟩,⟨(R Z829 u78 78),Z3845,(R Z7313 u16 16),(R Z829 u78 78)⟩,⟨(R Z1382 u28 28),Z4844,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u56 Z2068 56),Z5298,(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨Z270,(R (R u126 Z3205 126) u128 128),Z6694,Z270⟩,⟨(R u92 Z1026 92),(R Z4132 u78 78),Z7436,(R u92 Z1026 92)⟩,⟨Z1581,Z4967,Z1581,Z1581⟩,⟨(R u107 Z2269 107),Z5438,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z387,Z3460,Z6914,Z387⟩,⟨Z1150,Z4402,Z7669,Z1150⟩,⟨Z1775,(R Z5083 u78 78),Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z5603,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3619,Z7122,(R Z587 u16 16)⟩,⟨Z1230,Z4738,Z1230,Z1230⟩,⟨Z1965,Z5194,Z1965,Z1965⟩,⟨Z2681,Z5761,Z2681,Z2681⟩⟩⟩,⟨⟨⟨Z160,(R u126 Z2978 126),(R Z6280 u16 16),Z160⟩,⟨Z905,Z3889,(R Z7336 u16 16),Z905⟩,⟨(R u124 (R u92 Z1446 92) 124),Z4875,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R Z2100 u120 120),Z5330,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z308,(R u64 (R u56 Z3284 56) 64),Z6761,Z308⟩,⟨Z1057,(R Z4168 u78 78),Z7501,Z1057⟩,⟨Z1606,Z4991,Z1606,Z1606⟩,⟨(R u45 Z2310 45),Z5472,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z403,Z3506,Z6938,Z403⟩,⟨Z1173,Z4490,Z7835,Z1173⟩,⟨Z1833,(R Z5110 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z5633,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3672,Z7191,(R u45 Z622 45)⟩,⟨Z1266,(R Z4761 u78 78),Z1266,Z1266⟩,⟨Z1987,Z5222,Z1987,Z1987⟩,⟨(R u56 Z2746 56),Z5810,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38623 ok38623)
