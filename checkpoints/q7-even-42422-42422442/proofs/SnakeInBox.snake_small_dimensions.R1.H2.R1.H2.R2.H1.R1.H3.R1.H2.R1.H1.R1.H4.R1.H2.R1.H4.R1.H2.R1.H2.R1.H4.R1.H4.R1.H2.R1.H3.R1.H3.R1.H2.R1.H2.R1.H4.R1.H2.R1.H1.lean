import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s35034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186097745982) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 98966247473176) (lf 127005338443943) (lf 127005338443943)) (node (lf 138001260109995) (lf 950352988990685192) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 9445795896623801139220) (lf 843877) (lf 843877))) (node (node (lf 40134926082057) (lf 3440927) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 136350717116456) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371810785588483047582) (lf 7010402333927667777544) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8121032777) (lf 936842186350592042) (lf 8121032777) (lf 8121032777))) (node (node (lf 401423) (lf 3424599) (lf 401423) (lf 401423)) (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 9445777875628221857800) (lf 128106595131529) (lf 128106595131529)) (node (lf 8657952817) (lf 1071986461069115448) (lf 8657952817) (lf 8657952817))) (node (node (lf 972861642219094152) (lf 11678277678) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134702322573477) (lf 9371873823335123632168) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 8781415869095107444750) (lf 134704738771141) (lf 134704738771141)) (lf 17114783975))) (node (node (node (lf 1335431) (lf 8658083965) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 810742501127651352) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564735) (lf 950352991003951142) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 801730897383931940) (lf 1892547) (lf 1892547))) (node (node (lf 1812045835) (lf 3260715) (lf 1812045835) (lf 1812045835)) (node (lf 792728653582860428) (lf 102266258800686) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4362543153) (lf 6272640657369000624136) (lf 4362543153) (lf 4362543153)) (node (lf 7449976939) (lf 8781451916583824146480) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 1116987276192055326) (lf 106114751783081) (lf 106114751783081)) (node (lf 13624713357) (lf 8781289767206029213708) (lf 13624713357) (lf 13624713357)) (node (lf 8255332403) (lf 9445777915210640457808) (lf 8255332403) (lf 8255332403))) (node (node (lf 105014031999119) (lf 16644333688) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015642841239) (lf 1144019870012129344) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023641) (lf 8560145012202737745934) (lf 2023641) (lf 2023641)) (lf 136905775554793))) (node (node (node (lf 2483200005) (lf 141304224751809) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 9150404799263056248856) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216705567) (lf 1062965522348212272) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693605) (lf 7674728330355460833316) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3309881) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 139650057355316) (lf 61026049810471) (lf 61026049810471)) (node (lf 15369576645) (lf 7010555456314998652936) (lf 15369576645) (lf 15369576645)) (node (lf 139104127639725) (lf 9445669811227397324848) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617462112403) (lf 9150449838557864919070) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405666967755) (lf 1071933684510556172) (lf 131405666967755) (lf 131405666967755)) (lf 112434676557187076642734132)) (node (node (lf 1400995) (lf 864791194952532022) (lf 1400995) (lf 1400995)) (node (lf 35737953558553) (lf 9298023799943902789678) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777877) (lf 738671706507608084) (lf 1777877) (lf 1777877)) (lf 8523833451))) (node (node (node (lf 2617368583) (lf 3326217) (lf 2617368583) (lf 2617368583)) (node (lf 1044931881915957384) (lf 105563719991326) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 140200686117039) (lf 6051162634893771505672) (lf 140200686117039) (lf 140200686117039)) (node (lf 7449944167) (lf 9445525690541763067942) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955783) (lf 3375433) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318524477583) (lf 109964048269376) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259970569) (lf 1098953083654176776) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452495) (lf 8781505960878864318514) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893319) (lf 3473791) (lf 10268893319) (lf 10268893319)) (node (lf 31339638579237) (lf 6641611585233067819048) (lf 31339638579237) (lf 31339638579237)) (node (lf 663631) (lf 9445831921022773657612) (lf 663631) (lf 663631)) (lf 9298276040563618513108)) (node (node (lf 125905692565637) (lf 954873085252239432) (lf 125905692565637) (lf 125905692565637)) (node (lf 94300641436780481776877608) (lf 9150539923744552026166) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728715) (lf 9002812830075578630164) (lf 1728715) (lf 1728715)) (lf 8658067565)))) (node (node (node (node (lf 155655) (lf 141304358985919) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 109961363914776) (lf 127005875364007) (lf 127005875364007)) (node (lf 1126004372998013082) (lf 950373879711924232) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 747687701855387684) (lf 942183) (lf 942183))) (node (node (lf 110512261111943) (lf 3227941) (lf 110512261111943) (lf 110512261111943)) (node (lf 8633913990596238000266) (lf 12081004596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4362592305) (lf 8781289765007005958152) (lf 4362592305) (lf 4362592305)) (node (lf 108807751456828358694338600) (lf 9445588743135569625130) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288440841) (lf 3440987) (lf 3288440841) (lf 3288440841)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (node (lf 7969930299079227113608) (lf 9003083039456151584776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315726385) (lf 8781587032269226901566) (lf 7315726385) (lf 7315726385))) (node (node (lf 118757524668552) (lf 13087719478) (lf 118757524668552) (lf 118757524668552)) (node (lf 134152566751396) (lf 819750801236213806) (lf 134152566751396) (lf 134152566751396)) (node (lf 1098997070630109380) (lf 7674638246268285353998) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2039929))) (node (node (node (lf 1597579) (lf 8658083905) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 927836091439497240) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956091) (lf 116009885696042) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925283) (lf 8781451909986754379812) (lf 1925283) (lf 1925283))) (node (node (lf 2885902347) (lf 3522863) (lf 2885902347) (lf 2885902347)) (node (lf 1062944631225090188) (lf 116559910174766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 17181450430) (lf 7674593206973476683784) (lf 17181450430) (lf 17181450430)) (node (lf 16040960235) (lf 1062946276330897456) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 7084333437505344225310) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906513037) (lf 7674611223571009454092) (lf 15906513037) (lf 15906513037)) (node (lf 16846348531) (lf 9445804936808404729936) (lf 16846348531) (lf 16846348531))) (node (node (lf 104464276177038) (lf 16913031292) (lf 104464276177038) (lf 104464276177038)) (node (lf 105015642742935) (lf 6862999539014284247086) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728663) (lf 8781532962685419290638) (lf 1728663) (lf 1728663)) (lf 136905641238745))) (node (node (node (lf 10000343173) (lf 3162371) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 9150485864056349065240) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216607263) (lf 130856044576824) (lf 69823216607263) (lf 69823216607263)) (node (lf 15906709733) (lf 8707800041680603316260) (lf 15906709733) (lf 15906709733))) (node (node (lf 94567463469188) (lf 3277117) (lf 94567463469188) (lf 94567463469188)) (node (lf 34637770711055) (lf 113261912113206) (lf 34637770711055) (lf 34637770711055)) (node (lf 8412670170696942895236) (lf 8781442887394336833544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676909) (lf 9445777897618454413360) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283269) (lf 3449251) (lf 117110136283269) (lf 117110136283269)) (node (lf 133602810945683) (lf 7822347315643144585246) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405666967695) (lf 9445588726642895208460) (lf 131405666967695) (lf 131405666967695)) (lf 139104664576213)) (node (node (lf 10773132748219717271556) (lf 1144021519950659638) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 66524279136281) (lf 9298086850338686091310) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777865) (lf 9002749779680795328532) (lf 1777865) (lf 1777865)) (lf 16980599019))) (node (node (node (lf 13355786375) (lf 3326221) (lf 13355786375) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 136350046027806) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 140200551866551) (lf 630578718380752904) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577798375) (lf 1153012772662345766) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394254614662) (lf 3490121) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131403519221903) (lf 138551351017536) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135754491495030974873608) (lf 8781505937789120135176) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1144045712696983758) (lf 9445777898717966041138) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546503) (lf 13087473688) (lf 10671546503) (lf 10671546503)) (node (lf 7852171315) (lf 9371729708147047514152) (lf 7852171315) (lf 7852171315)) (node (lf 14027448521) (lf 7674584203072756809742) (lf 14027448521) (lf 14027448521)) (lf 9298262528114529304756)) (node (node (lf 8412490009117514285188) (lf 954876383787122766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 94300641436780481642561560) (lf 9371810782835944980538) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1663131) (lf 1044916484390191124) (lf 1663131) (lf 1663131)) (lf 141304224768245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310388927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 138548666662936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389140539) (lf 950352989259120652) (lf 8389140539) (lf 8389140539)) (node (lf 106994141370981130044981282) (lf 9445480653445977653284) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 756688309476966532) (lf 3162407) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577771) (lf 13423181896) (lf 130304007577771) (lf 130304007577771)) (node (lf 4362592313) (lf 6125057697579801018376) (lf 4362592313) (lf 4362592313)) (node (lf 136904835899561) (lf 8781587021274110623786) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219405) (lf 3342691) (lf 5436219405) (lf 5436219405)) (node (lf 4362477615) (lf 7084306415907579953182) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443753096) (lf 6124958620587021942796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8657903697) (lf 9445831948510564352062) (lf 8657903697) (lf 8657903697))) (node (node (lf 12550660251) (lf 13087801408) (lf 12550660251) (lf 12550660251)) (node (lf 1499191) (lf 864790096044884020) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 8560090969007209201678) (lf 729159) (lf 729159)) (lf 70926621024313))) (node (node (node (lf 1089541) (lf 8658034753) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 6715398552731947221016) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356146207) (lf 1044951123436044330) (lf 35738356146207) (lf 35738356146207)) (node (lf 8929278100447367282850) (lf 1044925280483213348) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3277107) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994347) (lf 100067638165556) (lf 34637904994347) (lf 34637904994347)) (node (lf 1614019) (lf 6494019600652427411464) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 9002866888664269963312) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439284441139) (lf 6863008537417445982238) (lf 32439284441139) (lf 32439284441139)) (node (lf 1062963874826322060) (lf 7231916387398939181068) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2007157) (lf 9445804950002544263272) (lf 2007157) (lf 2007157))) (node (node (lf 532511) (lf 1135014319085289502) (lf 532511) (lf 532511)) (node (lf 1107989974220161174) (lf 9371756733043346669614) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108004269683425430) (lf 8781695092272004923406) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1153058410315284696))) (node (node (node (lf 11074117765) (lf 3227907) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 9371900836136794882072) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691405495) (lf 1071972722945146948) (lf 106115691405495) (lf 106115691405495)) (node (lf 16443613413) (lf 8781695104366632828964) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301854223) (lf 3350935) (lf 5301854223) (lf 5301854223)) (node (lf 91277957943850287122169894) (lf 139650191573046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15503794375) (lf 7674647250169005228040) (lf 15503794375) (lf 15503794375)) (node (lf 7449960527) (lf 9445804919216218685488) (lf 7449960527) (lf 7449960527))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 133603213598867) (lf 9371900839435329765406) (lf 133603213598867) (lf 133603213598867)) (node (lf 1071971074416656582) (lf 8707800028486463782924) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 139104933028021)) (node (node (lf 10773348927598900822020) (lf 900827140743299136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 31339638497305) (lf 9150512901047276126260) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564270233) (lf 792714902036152340) (lf 14564270233) (lf 14564270233)) (lf 17114816699))) (node (node (node (lf 11208417415) (lf 3457297) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532267569981440010) (lf 95668786282536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 105015642808479) (lf 8707493781512778776584) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040911047) (lf 8707800042780114944038) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574514024582) (lf 3440975) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105904783) (lf 136352864600136) (lf 105015105904783) (lf 105015105904783)) (node (lf 110514274869385) (lf 8560226073697495678984) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712428351662) (lf 1153029265336860728) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1253401) (lf 1116999920173121560) (lf 1253401) (lf 1253401)) (node (lf 3825639445) (lf 9371765736944066543656) (lf 3825639445) (lf 3825639445)) (node (lf 1728707) (lf 6494001589552452780046) (lf 1728707) (lf 1728707)) (lf 8121147447)) (node (node (lf 30239724216359) (lf 1135023667417153620) (lf 30239724216359) (lf 30239724216359)) (node (lf 3959840811) (lf 9298086860234290741312) (lf 3959840811) (lf 3959840811)) (node (lf 778319) (lf 9445588731040941719572) (lf 778319) (lf 778319)) (lf 140754468946164)))) (node (node (node (node (lf 1335429) (lf 1153061708850118846) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 9371657641756916432920) (lf 1384489) (lf 1384489)) (node (lf 1423205656265441332) (lf 950352989795991572) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 1876163) (lf 7674638258362913259556) (lf 1876163) (lf 1876163))) (node (node (lf 900812294652502150) (lf 3457321) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318390243469) (lf 16912842876) (lf 97318390243469) (lf 97318390243469)) (node (lf 8657575993) (lf 7674584199774221926408) (lf 8657575993) (lf 8657575993)) (node (lf 1049465172316979368) (lf 801737494453698608) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 663601) (lf 3309929) (lf 663601) (lf 663601)) (node (lf 401449) (lf 9371702681051725103134) (lf 401449) (lf 401449)) (node (lf 14027415749) (lf 7010402336126691033100) (lf 14027415749) (lf 14027415749)) (node (lf 13577380159482652917808) (lf 9445804930211334963268) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1302559) (lf 13826023502) (lf 1302559) (lf 1302559)) (node (lf 34638307680295) (lf 864793394579767354) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 1062927584633225230) (lf 581655) (lf 581655)) (lf 113643491687329514818043960))) (node (node (node (lf 4630585349) (lf 17249067257) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 9150368770466037219352) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576148511) (lf 1153037514493132842) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258181) (lf 1153011673150717988) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3522871) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 113261777895476) (lf 26941189316623) (lf 26941189316623)) (node (lf 11953940559313576148996) (lf 7674611221371986198536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023324234301610) (lf 8560226095687728234544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645083369476) (lf 3195253) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 92487031319406406334308386) (lf 7084387480700872769566) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1695823) (lf 8560090967907697573900) (lf 1695823) (lf 1695823)) (lf 68727329169461)) (node (node (lf 352291) (lf 864786790463569966) (lf 352291) (lf 352291)) (node (lf 31339772813353) (lf 9150404811357684154414) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 9003083042754686468110) (lf 5973385241) (lf 5973385241)) (lf 2056315))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 95668115193886) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115691372719) (lf 1099005866588143720) (lf 106115691372719) (lf 106115691372719)) (node (lf 16443547813) (lf 9445795905419894161444) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3227973) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155307) (lf 116560715481146) (lf 105015240155307) (lf 105015240155307)) (node (lf 8486430125394151096454) (lf 936823494652919816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 1062947375842525234) (lf 7449731119) (lf 7449731119))) (node (node (lf 3691192343) (lf 3359103) (lf 3691192343) (lf 3691192343)) (node (lf 8929061900174174208146) (lf 783720904437121064) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071970524325265550) (lf 9003056020057410568204) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 139104664461525)) (node (node (lf 99517145063557) (lf 1116999922857476160) (lf 99517145063557) (lf 99517145063557)) (node (lf 66524816023593) (lf 9297996782744185028662) (lf 66524816023593) (lf 66524816023593)) (node (lf 679963) (lf 8781442893991406600212) (lf 679963) (lf 679963)) (lf 2072701))) (node (node (node (lf 4899020807) (lf 3227925) (lf 4899020807) (lf 4899020807)) (node (lf 102815948431499) (lf 105564391079976) (lf 102815948431499) (lf 102815948431499)) (node (lf 7084410014100092207262) (lf 6124958618387998687240) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076870068535266164902) (lf 9445804913718660546598) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435940877) (lf 3391829) (lf 5435940877) (lf 5435940877)) (node (lf 131404458746023) (lf 136353267253326) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 9445669789237164769288) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976881) (lf 1062977062656868408) (lf 7449976881) (lf 7449976881))) (node (node (lf 3825410057) (lf 11275624488) (lf 3825410057) (lf 3825410057)) (node (lf 3557072917) (lf 9298023796645367906344) (lf 3557072917) (lf 3557072917)) (node (lf 64327135043605) (lf 9445480641351349747726) (lf 64327135043605) (lf 64327135043605)) (lf 16712130791)) (node (node (lf 88859811120682653817520134) (lf 86871619387416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138001528610995) (lf 9150539933640156676168) (lf 138001528610995) (lf 138001528610995)) (node (lf 17181638864) (lf 8781695095570539806740) (lf 17181638864) (lf 17181638864)) (lf 2089087))))) (node (node (node (node (node (lf 90117) (lf 115457138711701987074490430) (lf 90117) (lf 90117)) (node (lf 100616656707719) (lf 100065759117336) (lf 100616656707719) (lf 100616656707719)) (node (lf 855786745484361882) (lf 74772361183240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876645) (lf 9445804903823055896596) (lf 876645) (lf 876645))) (node (node (lf 79791760605869319544422404) (lf 3490079) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6862972516324592599178) (lf 138549740404776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9371806279240076607646) (lf 7674485120582419595272) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8121032745) (lf 1044928579018096682) (lf 8121032745) (lf 8121032745))) (node (node (lf 663567) (lf 3473751) (lf 663567) (lf 663567)) (node (lf 8781442908838841073806) (lf 139652204838996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668971721) (lf 8781713103371979554824) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449747505) (lf 1153055653616320568) (lf 7449747505) (lf 7449747505))) (node (node (lf 118757524684948) (lf 12080930868) (lf 118757524684948) (lf 118757524684948)) (node (lf 134702322573461) (lf 9150539916047970631720) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 792711603501269006) (lf 119311307415701) (lf 119311307415701)) (lf 17114783927))) (node (node (node (lf 1597575) (lf 70927023841345) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 819749700382408728) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356244535) (lf 1071972720931880998) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892515) (lf 7010564478907416199204) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 3309867) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693907620) (lf 105564793733166) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8657575993) (lf 6494001586253917896712) (lf 8657575993) (lf 8657575993)) (node (lf 8255283307) (lf 855780690384846896) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403094675) (lf 3260781) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766697) (lf 1144008873956327454) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906463885) (lf 8559955859918876213260) (lf 15906463885) (lf 15906463885)) (node (lf 16577896691) (lf 8781713142954398154832) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421510402190) (lf 16643981379) (lf 87421510402190) (lf 87421510402190)) (node (lf 135802505322675) (lf 1135043457082949752) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777815) (lf 8781505941087655018510) (lf 1777815) (lf 1777815)) (lf 141303956300009))) (node (node (node (lf 4630683653) (lf 17249050817) (lf 4630683653) (lf 4630683653)) (node (lf 89464347826477860678565896) (lf 9371765728147973521432) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 34638307647519) (lf 1071972721602969648) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852564549) (lf 8781532974780047196196) (lf 7852564549) (lf 7852564549))) (node (node (lf 147335430619140) (lf 3178813) (lf 147335430619140) (lf 147335430619140)) (node (lf 34637770743823) (lf 102266795671606) (lf 34637770743823) (lf 34637770743823)) (node (lf 13490495621) (lf 7674638242969750470664) (lf 13490495621) (lf 13490495621)) (node (lf 15906726061) (lf 8707908134668730171440) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190661) (lf 3375481) (lf 99516071190661) (lf 99516071190661)) (node (lf 133602945179827) (lf 9371810767442782191646) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858300559) (lf 1152998479011184652) (lf 114912858300559) (lf 114912858300559)) (lf 139104933028083)) (node (node (lf 1466531) (lf 878307492667850806) (lf 1466531) (lf 1466531)) (node (lf 66524816023607) (lf 9371810776238875213870) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 7010501419716539875348) (lf 14564368585) (lf 14564368585)) (lf 8523833403))) (node (node (node (lf 9597689991) (lf 3178765) (lf 9597689991) (lf 9597689991)) (node (lf 1044931881915941000) (lf 109961766567966) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 140200686117023) (lf 6124949611188743929864) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047274535) (lf 855775192826708006) (lf 7047274535) (lf 7047274535))) (node (node (lf 113811198697607) (lf 3408201) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403519221927) (lf 113262583201856) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874249) (lf 1152996279987929096) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452463) (lf 9002866889763781591090) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282175639) (lf 3506559) (lf 12282175639) (lf 12282175639)) (node (lf 31339638579221) (lf 6715398561528040243240) (lf 31339638579221) (lf 31339638579221)) (node (lf 663625) (lf 8781316789903305113614) (lf 663625) (lf 663625)) (lf 9298276040563618513076)) (node (node (lf 125906229436549) (lf 1117002671837872200) (lf 125906229436549) (lf 125906229436549)) (node (lf 94300641436780481776877592) (lf 9371900852629469298742) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 2056403) (lf 9445534687845413175316) (lf 2056403) (lf 2056403)) (lf 8389566573)))) (node (node (node (node (lf 548871) (lf 141304358953199) (lf 548871) (lf 548871)) (node (lf 127005338427527) (lf 113259898847256) (lf 127005338427527) (lf 127005338427527)) (node (lf 1126002723126591642) (lf 1044951121154342920) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843843) (lf 7010510435711887654948) (lf 843843) (lf 843843))) (node (node (lf 92919001325701) (lf 3260709) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633913991695749628042) (lf 12215222326) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 532543) (lf 666607515399782408) (lf 532543) (lf 532543)) (node (lf 136904835915977) (lf 9445615764733333897258) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435924489) (lf 3318163) (lf 5435924489) (lf 5435924489)) (node (lf 3288719401) (lf 6420223629252828135454) (lf 3288719401) (lf 3288719401)) (node (lf 8560226109437932765320) (lf 9445804897225986129928) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8657936465) (lf 8781695118660283990078) (lf 8657936465) (lf 8657936465))) (node (node (lf 3959676955) (lf 12483584058) (lf 3959676955) (lf 3959676955)) (node (lf 134152566751380) (lf 837765199745728558) (lf 134152566751380) (lf 134152566751380)) (node (lf 972894631594852500) (lf 8560081961807954444302) (lf 972894631594852500) (lf 972894631594852500)) (lf 70926621122665))) (node (node (node (lf 1335443) (lf 8658067577) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 954857689203769368) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356211759) (lf 950363986388828202) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990851) (lf 9002812838871671652388) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3162419) (lf 5033517067) (lf 5033517067)) (node (lf 1062946280693858444) (lf 136351119769646) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 140750441922736) (lf 8560036922513145774088) (lf 140750441922736) (lf 140750441922736)) (node (lf 16846266603) (lf 1071953475719856176) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013756563) (lf 3375473) (lf 12013756563) (lf 12013756563)) (node (lf 105564995961000) (lf 7600842271570151194654) (lf 105564995961000) (lf 105564995961000)) (node (lf 15906414733) (lf 8560054939110678544396) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 8781713156148537688168) (lf 16577880243) (lf 16577880243))) (node (node (lf 855771350710796430) (lf 17046986878) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 135802505322663) (lf 7084360467899201519662) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023623) (lf 8560226076996030562318) (lf 2023623) (lf 2023623)) (lf 141303956185305))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 7822347312344609701912) (lf 97318121824393) (lf 97318121824393)) (node (lf 96111964126363120197550110) (lf 1044951124778221630) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16443580645) (lf 8781587017975575740452) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3326269) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 116560447045686) (lf 61027123585063) (lf 61027123585063)) (node (lf 1630279) (lf 9002803816279254106120) (lf 1630279) (lf 1630279)) (node (lf 16980484269) (lf 8781713125362212110384) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 3473785) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 102816619585683) (lf 9150512888952648220702) (lf 102816619585683) (lf 102816619585683)) (node (lf 113813078204559) (lf 8560172032700990390284) (lf 113813078204559) (lf 113813078204559)) (lf 139104664576181)) (node (node (lf 10773348927599102173218) (lf 864793393975787578) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 35737953542185) (lf 9298276001523035996206) (lf 35737953542185) (lf 35737953542185)) (node (lf 2040025) (lf 9445480644649884631060) (lf 2040025) (lf 2040025)) (lf 16980598971))) (node (node (node (lf 10134610055) (lf 3162383) (lf 10134610055) (lf 10134610055)) (node (lf 10994736881380318601250) (lf 138549069316126) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 105015911243935) (lf 7010393326728413020168) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257863) (lf 8560145025396877279270) (lf 15638257863) (lf 15638257863))) (node (node (lf 927837190347636870) (lf 3539273) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105015105904807) (lf 139650862661696) (lf 105015105904807) (lf 105015105904807)) (node (lf 99135754527527676485877768) (lf 9445588724443871952904) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1144045712696983726) (lf 8781713126461723738162) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12282224791) (lf 878297595049787416) (lf 12282224791) (lf 12282224791)) (node (lf 29140480991253) (lf 7084369471799921393704) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712329) (lf 8560027918612425900046) (lf 1712329) (lf 1712329)) (lf 9298276040562678857908)) (node (node (lf 8412526037914533249156) (lf 1117005970372755534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1531963) (lf 7600959383852160712768) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 1098959680723943444) (lf 2056347) (lf 2056347)) (lf 139105067245805)))) (node (node (node (node (lf 1106053) (lf 1153061709118619886) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 139648178307096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8389091381) (lf 1071972719187050508) (lf 8389091381) (lf 8389091381)) (node (lf 1892581) (lf 9445498667844487168036) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 3211559) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 13825835086) (lf 95119232770189) (lf 95119232770189)) (node (lf 70922862583865) (lf 6493992579054663139336) (lf 70922862583865) (lf 70922862583865)) (node (lf 128108474212521) (lf 9445777894319919530026) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 401417) (lf 3178857) (lf 401417) (lf 401417)) (node (lf 401455) (lf 7379454321087469649950) (lf 401455) (lf 401455)) (node (lf 1695947) (lf 6272532573176966791180) (lf 1695947) (lf 1695947)) (node (lf 8657903665) (lf 8707800059272789360708) (lf 8657903665) (lf 8657903665))) (node (node (lf 12550627475) (lf 13423108168) (lf 12550627475) (lf 12550627475)) (node (lf 34638441930803) (lf 837769597792239670) (lf 34638441930803) (lf 34638441930803)) (node (lf 974937) (lf 855761998687174670) (lf 974937) (lf 974937)) (lf 113643749955258445950943320))) (node (node (node (lf 872488965) (lf 141304359002361) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 7084333434206809341976) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956079) (lf 1062965521945559082) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876069) (lf 1062939679261130788) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3359031) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349391) (lf 102266661453876) (lf 26941189349391) (lf 26941189349391)) (node (lf 1630403) (lf 765686707202113544) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 8560172052492199690288) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 63225610018867) (lf 7084369466302363254814) (lf 63225610018867) (lf 63225610018867)) (node (lf 129756332376204) (lf 7674638245168773726220) (lf 129756332376204) (lf 129756332376204)) (node (lf 68727597867093) (lf 9445831971600308535400) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 532505) (lf 878297596123529256) (lf 532505) (lf 532505)) (node (lf 1107986125593821334) (lf 6863008546213539004462) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 9445777878926756741134) (lf 1777753) (lf 1777753)) (lf 1121531563521933528))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 9372062965723380514840) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691405487) (lf 1044951125986181200) (lf 106115691405487) (lf 106115691405487)) (node (lf 15906676933) (lf 9003056033251550101540) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301985295) (lf 3547567) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 105565599039546) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15503843527) (lf 8560090965708674318344) (lf 15503843527) (lf 15503843527)) (node (lf 7449960495) (lf 855781789896474674) (lf 7449960495) (lf 7449960495))) (node (node (lf 954862087049461892) (lf 3391869) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6863008549520194945170) (lf 9298275992726942973982) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 936862535504150670) (lf 8781587004781436207116) (lf 936862535504150670) (lf 936862535504150670)) (lf 136905641205973)) (node (node (lf 99517413531813) (lf 927847087293972544) (lf 99517413531813) (lf 99517413531813)) (node (lf 66524279119913) (lf 9371873829932193398836) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711884953) (lf 7674638249566820237332) (lf 16711884953) (lf 16711884953)) (lf 16846315707))) (node (node (node (lf 13356032135) (lf 3522833) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 98967321215016) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551833775) (lf 8781280757807751200776) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911015) (lf 8781587019075087368230) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739465) (lf 3457359) (lf 1006739465) (lf 1006739465)) (node (lf 131404458746027) (lf 138551887888456) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107132035271) (lf 8707800026287440527368) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976937) (lf 1044949469739221048) (lf 7449976937) (lf 7449976937))) (node (node (lf 1677893641) (lf 1135014318682636312) (lf 1677893641) (lf 1677893641)) (node (lf 7852204085) (lf 9371783751342576058408) (lf 7852204085) (lf 7852204085)) (node (lf 1990867) (lf 7010510423617259749390) (lf 1990867) (lf 1990867)) (lf 8523800631)) (node (node (lf 88858040197222780681601030) (lf 1144030866671910996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576115755) (lf 9371873836529263165504) (lf 34638576115755) (lf 34638576115755)) (node (lf 1040479) (lf 8560226080294565445652) (lf 1040479) (lf 1040479)) (lf 140754468946156)))) (node (node (node (node (lf 1597573) (lf 1148555360443678910) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 6420223625954293252120) (lf 26940786663461) (lf 26940786663461)) (node (lf 173731159212090) (lf 950352990869733412) (lf 173731159212090) (lf 173731159212090)) (node (lf 1876131) (lf 8560081973902582349860) (lf 1876131) (lf 1876131))) (node (node (lf 900812294652502148) (lf 3162411) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577765) (lf 17047060606) (lf 130304007577765) (lf 130304007577765)) (node (lf 532529) (lf 8560027915313891016712) (lf 532529) (lf 532529)) (node (lf 1117020816129196200) (lf 7674647272159237783600) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10035389090457404407816) (lf 3342697) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 532529) (lf 783720903766032414) (lf 532529) (lf 532529)) (node (lf 15906513099) (lf 7674485122781442850828) (lf 15906513099) (lf 15906513099)) (node (lf 13577380158383141290032) (lf 8707908152260916215888) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 4228112399) (lf 14228414548) (lf 4228112399) (lf 4228112399)) (node (lf 93696104730989123407855638) (lf 927843789363068986) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 1071934784022183950) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 113643749955258445145505848))) (node (node (node (lf 1409392645) (lf 141304358969537) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 9297942723055982067736) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216705591) (lf 116010288349232) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258149) (lf 8560145024297365651492) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3178809) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060967) (lf 116560312827956) (lf 61026184060967) (lf 61026184060967)) (node (lf 97926681115941660810297348) (lf 8560054936911655288840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 8707800048277673082928) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645284720644) (lf 3228021) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 92487031301390908245950482) (lf 9371783745845017919518) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465414) (lf 9002812825677532119052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 112434676557187077582389300)) (node (node (lf 417827) (lf 878307492130979886) (lf 417827) (lf 417827)) (node (lf 31339772813337) (lf 9297978763947629002798) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901705) (lf 9445804900524521013262) (lf 8120901705) (lf 8120901705)) (lf 8523849851))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 1044931881915957412) (lf 98966650126366) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 106115691372703) (lf 1153049056546455635) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369543845) (lf 9445804912619148918820) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 3260741) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510351) (lf 136351925076026) (lf 97318524510351) (lf 97318524510351)) (node (lf 1646665) (lf 1044909887320424456) (lf 1646665) (lf 1646665)) (node (lf 69826438094895) (lf 1071954575231483954) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691241495) (lf 3383707) (lf 3691241495) (lf 3691241495)) (node (lf 8929061901273685835922) (lf 810742502201393192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712209) (lf 9445777877827245113356) (lf 1712209) (lf 1712209)) (lf 139104664461493)) (node (node (lf 125906229469349) (lf 1135014321366990912) (lf 125906229469349) (lf 125906229469349)) (node (lf 66524816023577) (lf 9371783759039157452854) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007691) (lf 801722101290909716) (lf 1007691) (lf 1007691)) (lf 8389615733))) (node (node (node (lf 2751668233) (lf 3277077) (lf 2751668233) (lf 2751668233)) (node (lf 129205167038635) (lf 109962437656616) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371810785588751548590) (lf 6272532570977943535624) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1908841) (lf 792726996664057898) (lf 1908841) (lf 1908841))) (node (node (lf 122889) (lf 3424597) (lf 122889) (lf 122889)) (node (lf 131403384938639) (lf 138552290541646) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 8707908112678497615880) (lf 114912455598217) (lf 114912455598217)) (node (lf 8657952873) (lf 1071984262045827128) (lf 8657952873) (lf 8657952873))) (node (node (lf 84122774184073) (lf 13087604776) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852171301) (lf 7822320299542938452008) (lf 7852171301) (lf 7852171301)) (node (lf 102762974726248130400632900) (lf 6494019603950962294798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743)) (node (node (lf 88859811120685952352403462) (lf 92369177608216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015911211163) (lf 9150539936938691559502) (lf 105015911211163) (lf 105015911211163)) (node (lf 1769680) (lf 9003056024455457079316) (lf 1769680) (lf 1769680)) (lf 70927023726655))))) (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 102264782405656) (lf 127005875314855) (lf 127005875314855)) (node (lf 1126004372998078634) (lf 116007603994632) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942181) (lf 9445831925420820168724) (lf 942181) (lf 942181))) (node (node (lf 92919001325703) (lf 3178789) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633913991695816810658) (lf 139649252048936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1581121) (lf 8559928836122088685576) (lf 1581121) (lf 1581121)) (node (lf 7047028777) (lf 1062942977796014122) (lf 7047028777) (lf 7047028777))) (node (node (lf 5436219407) (lf 3490135) (lf 5436219407) (lf 5436219407)) (node (lf 8781505959783715618958) (lf 138555109113976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 9003074032256896827400) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657936489) (lf 8560226103384309628990) (lf 8657936489) (lf 8657936489))) (node (node (lf 972861642219094152) (lf 12215148598) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134702322458773) (lf 9372062974519473537064) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 7010555459613533536270) (lf 134704738771093) (lf 134704738771093)) (lf 16577781943))) (node (node (node (lf 1204363) (lf 8658083961) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 837764098891923480) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356244527) (lf 950356289807319082) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990891) (lf 7674647265562168016932) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3326251) (lf 5033271307) (lf 5033271307)) (node (lf 8707655931444491223180) (lf 109962840309806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 141300197744817) (lf 747672308692598792) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742763) (lf 936845484885475376) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544936) (lf 6715398556030482104350) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906513093) (lf 7674584201973245181964) (lf 15906513093) (lf 15906513093)) (node (lf 16846332147) (lf 9003074071839315427408) (lf 16846332147) (lf 16846332147))) (node (node (lf 104464276209814) (lf 16644595832) (lf 104464276209814) (lf 104464276209814)) (node (lf 100617327796375) (lf 1144050656337707128) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728711) (lf 9445588727742406836238) (lf 1728711) (lf 1728711)) (lf 141303956283625))) (node (node (node (lf 4630814725) (lf 17249018049) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 7379562404179991855128) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216672815) (lf 1098994319367241776) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852564517) (lf 9445615761434799013924) (lf 7852564517) (lf 7852564517))) (node (node (lf 11610988683) (lf 3195197) (lf 11610988683) (lf 11610988683)) (node (lf 61027123585067) (lf 105565330604086) (lf 61027123585067) (lf 61027123585067)) (node (lf 15369674949) (lf 8560081958509419560968) (lf 15369674949) (lf 15369674949)) (node (lf 16980484325) (lf 8781695110963702595632) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108257235077) (lf 3408249) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816485367955) (lf 7822320294045380313118) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967751) (lf 7674701295563557027852) (lf 131405666967751) (lf 131405666967751)) (lf 136905641320661)) (node (node (lf 1351717) (lf 954870335600754742) (lf 1351717) (lf 1351717)) (node (lf 31339772715033) (lf 7600959373956556062766) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885013) (lf 7674584206371291693076) (lf 16711885013) (lf 16711885013)) (lf 17114833147))) (node (node (node (lf 10134560903) (lf 3244301) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 113260301500446) (lf 1400875) (lf 1400875)) (node (lf 105015911309487) (lf 6272523563778688778248) (lf 105015911309487) (lf 105015911309487)) (node (lf 7449927719) (lf 936839987327336486) (lf 7449927719) (lf 7449927719))) (node (node (lf 113811198828687) (lf 3424585) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155279) (lf 116561118134336) (lf 105015240155279) (lf 105015240155279)) (node (lf 99135754527527676485877828) (lf 7674701293364533772296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143362735) (lf 8707908135768241799218) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 3557187621) (lf 6862972514117985091624) (lf 3557187621) (lf 3557187621)) (node (lf 14027448521) (lf 6493992582353198022670) (lf 14027448521) (lf 14027448521)) (lf 9298276040563618382004)) (node (node (lf 6641602578041397330052) (lf 1135017070347386952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 94300641405253634983526424) (lf 9372080996614564446262) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1728667) (lf 855765297222058004) (lf 1728667) (lf 1728667)) (lf 8389501021)))) (node (node (node (node (lf 155659) (lf 141304358887615) (lf 155659) (lf 155659)) (node (lf 127005875298439) (lf 116558433779736) (lf 127005875298439) (lf 127005875298439)) (node (lf 9224227823600260169882) (lf 1071972718918615048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 7674593222366639472676) (lf 942187) (lf 942187))) (node (node (lf 110511187370117) (lf 3309861) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292645) (lf 12483657786) (lf 97318390292645) (lf 97318390292645)) (node (lf 8657575999) (lf 7674512142180183867400) (lf 8657575999) (lf 8657575999)) (node (lf 136904835915945) (lf 8560226092389193351210) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 401421) (lf 3514795) (lf 401421) (lf 401421)) (node (lf 3288719401) (lf 6715371534432717832222) (lf 3288719401) (lf 3288719401)) (node (lf 8560262138234951729288) (lf 9445831918823750402056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8657936433) (lf 9445795919713545322558) (lf 8657936433) (lf 8657936433))) (node (node (lf 10671579283) (lf 13087752250) (lf 10671579283) (lf 10671579283)) (node (lf 1098977826827436180) (lf 864786797510000686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098997070630109332) (lf 8707655914397899292686) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 70926621122617))) (node (node (node (lf 1597587) (lf 70926889590849) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 1116987275789402136) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356211743) (lf 950367284923760682) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990819) (lf 855774093315080228) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3195187) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 17181450416) (lf 8781397851398063046664) (lf 17181450416) (lf 17181450416)) (node (lf 15906726059) (lf 1098975073886732336) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944616) (lf 7822203200455068467230) (lf 105564995944616) (lf 105564995944616)) (node (lf 129756332376260) (lf 792710503989641228) (lf 129756332376260) (lf 129756332376260)) (node (lf 16846315699) (lf 9445795942803289505896) (lf 16846315699) (lf 16846315699))) (node (node (lf 253977) (lf 17047249022) (lf 253977) (lf 253977)) (node (lf 855784546461073558) (lf 9150395804158429397038) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1630359) (lf 8781587005880947834894) (lf 1630359) (lf 1630359)) (lf 9445854497302812360920))) (node (node (node (lf 13221568645) (lf 3195139) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 9150539907251877609496) (lf 128104984289447) (lf 128104984289447)) (node (lf 96114251527134608856891438) (lf 1062965523287736382) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15638241477) (lf 9002947946860493013028) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154239499) (lf 3162431) (lf 3154239499) (lf 3154239499)) (node (lf 61026049777679) (lf 136351656640566) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302198343) (lf 9445525674049088651272) (lf 5302198343) (lf 5302198343)) (node (lf 1135037413930598572) (lf 9003074054247129382960) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954846693886673028) (lf 3506553) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133603213631667) (lf 9150539910550412492830) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 8781532961585907662860) (lf 131405532717199) (lf 131405532717199)) (lf 139104933028069)) (node (node (lf 10773348921001831055364) (lf 878307492936286266) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35737953542169) (lf 9150485879449511854132) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777817) (lf 9445498659048394145812) (lf 1777817) (lf 1777817)) (lf 17114816755))) (node (node (node (lf 11208351879) (lf 3375377) (lf 11208351879) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 139648580960286) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 140200551866543) (lf 7674476113383164837896) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257831) (lf 8781505954281794551846) (lf 15638257831) (lf 15638257831))) (node (node (lf 927837191354310794) (lf 3359055) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 96218744414351) (lf 113263120072776) (lf 96218744414351) (lf 96218744414351)) (node (lf 99135754527527676485861384) (lf 7674728314962298044424) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1076488969238724782) (lf 1044939574134423608) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12282159239) (lf 878301993096364056) (lf 12282159239) (lf 12282159239)) (node (lf 64324987412517) (lf 7822239234749645635624) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 8781388847497343172622) (lf 696403) (lf 696403)) (lf 2023543)) (node (node (lf 8412526040113556504708) (lf 1135020368882270286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341811) (lf 9150485886046581620800) (lf 4228341811) (lf 4228341811)) (node (lf 137453047988378) (lf 1153002877057695764) (lf 137453047988378) (lf 137453047988378)) (lf 141304224719085)))) (node (node (node (node (lf 1138821) (lf 1153061709118619838) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 6198817661073102192664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8389140533) (lf 950352989393338382) (lf 8389140533) (lf 8389140533)) (node (lf 1925349) (lf 792723698129174564) (lf 1925349) (lf 1925349))) (node (node (lf 900812293645844612) (lf 3227943) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739125925) (lf 14228488276) (lf 130303739125925) (lf 130303739125925)) (node (lf 4362543153) (lf 738665109437841416) (lf 4362543153) (lf 4362543153)) (node (lf 1117020816129425608) (lf 9445795908718429044778) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 663561) (lf 3211625) (lf 663561) (lf 663561)) (node (lf 4362477609) (lf 7600815249972386922526) (lf 4362477609) (lf 4362477609)) (node (lf 1925323) (lf 6493893502061884063756) (lf 1925323) (lf 1925323)) (node (lf 7047094321) (lf 8781587035567761784900) (lf 7047094321) (lf 7047094321))) (node (node (lf 12550627467) (lf 13423370312) (lf 12550627467) (lf 12550627467)) (node (lf 31339772796967) (lf 864791195556511798) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 936826793187803150) (lf 729111) (lf 729111)) (lf 113643749955258445950943288))) (node (node (node (lf 1409359877) (lf 17249067261) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 7379481339386699038744) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823350956063) (lf 1071972721200316458) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315726437) (lf 1071946878650089508) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3424567) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060971) (lf 105565196386356) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663171) (lf 7010528434717234380808) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 8707746005082144538672) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182836929063844724740) (lf 3506545) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 63225878470707) (lf 9150404802561591132190) (lf 63225878470707) (lf 63225878470707)) (node (lf 129755929673868) (lf 8560081960708442816524) (lf 129755929673868) (lf 129755929673868)) (node (lf 68727597867061) (lf 9445804952201567518828) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 303139) (lf 878300895061114926) (lf 303139) (lf 303139)) (node (lf 1107989974220062870) (lf 7084369475098456277038) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 8781713106670514438158) (lf 5973385289) (lf 5973385289)) (lf 1153058410315186392))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 92369580261406) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691405471) (lf 1062977069569114216) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676901) (lf 9445777891021384646692) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863667727) (lf 3178821) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 109963645616186) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165191) (lf 855758700152291336) (lf 13893165191) (lf 13893165191)) (node (lf 8523735119) (lf 936846584397103154) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087250813060) (lf 3416479) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8929061901273753084066) (lf 9372062969021915398174) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071971074416656526) (lf 8707908114877520871436) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 136905641205941)) (node (node (lf 95119098552453) (lf 927847081589628992) (lf 95119098552453) (lf 95119098552453)) (node (lf 66524279119897) (lf 9372062981116543303732) (lf 66524279119897) (lf 66524279119897)) (node (lf 680011) (lf 8560081965106489327636) (lf 680011) (lf 680011)) (lf 16846250171))) (node (node (node (lf 7305658333200028598407) (lf 3178773) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 100066832859176) (lf 96218878664843) (lf 96218878664843)) (node (lf 140200551833759) (lf 9445363544462503018504) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577781927) (lf 8781695105466144456742) (lf 16577781927) (lf 16577781927))) (node (node (lf 122893) (lf 3490127) (lf 122893) (lf 122893)) (node (lf 131403384971407) (lf 139651399532616) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614601) (lf 8781587002582412951560) (lf 114912455614601) (lf 114912455614601)) (node (lf 8657952877) (lf 1062963868517138488) (lf 8657952877) (lf 8657952877))) (node (node (lf 3825410069) (lf 10940039198) (lf 3825410069) (lf 3825410069)) (node (lf 31339638464533) (lf 7379562412976084877352) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 7674593210272011567118) (lf 1728659) (lf 1728659)) (lf 16712130803)) (node (node (lf 88859811120685952419553314) (lf 1135043458626453624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015911276715) (lf 9372062987713613070400) (lf 105015911276715) (lf 105015911276715)) (node (lf 778271) (lf 8781587009179482718228) (lf 778271) (lf 778271)) (lf 139105000128748)))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 7084306412609045069848) (lf 31338833174565) (lf 31338833174565)) (node (lf 173731159162932) (lf 116009483042852) (lf 173731159162932) (lf 173731159162932)) (node (lf 1925351) (lf 8781442902787499622436) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3195179) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 98967723868206) (lf 130304007577741) (lf 130304007577741)) (node (lf 8657575985) (lf 8781388844198808289288) (lf 8657575985) (lf 8657575985)) (node (lf 1117020815994978472) (lf 8560090987698906873904) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 900814494077878302) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027415693) (lf 8559928838321111941132) (lf 14027415693) (lf 14027415693)) (node (lf 1990771) (lf 8781695128555888640080) (lf 1990771) (lf 1990771))) (node (node (lf 86441664369572064459407374) (lf 14228676692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 93696104730989123407757334) (lf 1116994973712973882) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 1152999578522812430) (lf 1777875) (lf 1777875)) (lf 113643749955257345633878072))) (node (node (node (lf 2483134469) (lf 17249067201) (lf 2483134469) (lf 2483134469)) (node (lf 57728186064937) (lf 7600878297068635340824) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638576082975) (lf 950373882396278832) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852630117) (lf 9002866882067200196644) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3211577) (lf 13624500363) (lf 13624500363)) (node (lf 34637770743847) (lf 136351522422836) (lf 34637770743847) (lf 34637770743847)) (node (lf 11953940565910645915652) (lf 8781415865796572561416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441399517284) (lf 8781587024572645507120) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 99516071190675) (lf 3277173) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031319405306755432466) (lf 7379562407478526738462) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465358) (lf 936825693676175372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 112434528969722038816768052)) (node (node (lf 1351843) (lf 1116988376039227438) (lf 1351843) (lf 1351843)) (node (lf 66524279136309) (lf 7084387489496965791790) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973286937) (lf 9445831922122285285390) (lf 5973286937) (lf 5973286937)) (lf 8389615675))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 100066161770526) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200686117047) (lf 1071986467847127148) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003074085041038983332) (lf 792724797640802342) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113811198697611) (lf 3293509) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403519221931) (lf 138550948364346) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874309) (lf 1062924286098341896) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773485263) (lf 1098976173398360114) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 837764099965665320) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 8781713105571002810380) (lf 5436465225) (lf 5436465225)) (lf 139104664330421)) (node (node (lf 99517413499013) (lf 1144019869408149568) (lf 99517413499013) (lf 99517413499013)) (node (lf 66524279021593) (lf 7600923349557583544374) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007643) (lf 7010564470111323176980) (lf 1007643) (lf 1007643)) (lf 8389615725))) (node (node (node (lf 4899151881) (lf 3293461) (lf 4899151881) (lf 4899151881)) (node (lf 129204227498123) (lf 113260972589096) (lf 129204227498123) (lf 129204227498123)) (node (lf 9371810785588751548574) (lf 6493893499862860808200) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047274569) (lf 8781442906086034505770) (lf 7047274569) (lf 7047274569))) (node (node (lf 3288457225) (lf 3473749) (lf 3288457225) (lf 3288457225)) (node (lf 131404458745999) (lf 139651802185806) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668906181) (lf 8781695088973470040072) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944145) (lf 1099005860212703288) (lf 7449944145) (lf 7449944145))) (node (node (lf 119307280490633) (lf 1409187) (lf 119307280490633) (lf 119307280490633)) (node (lf 7852171285) (lf 9150485872852442087464) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632852) (lf 7674611224670521081870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783987)) (node (node (lf 100617059377319) (lf 11543969816) (lf 100617059377319) (lf 100617059377319)) (node (lf 138001528610987) (lf 9298276022413756923988) (lf 138001528610987) (lf 138001528610987)) (node (lf 2097368) (lf 9445777882225291624468) (lf 2097368) (lf 2097368)) (lf 115457138711704186634747998))))) (node (node (node (node (node (lf 90119) (lf 141304358985967) (lf 90119) (lf 90119)) (node (lf 127004935774343) (lf 105563317338136) (lf 127004935774343) (lf 127004935774343)) (node (lf 1126004372998078618) (lf 74773166489608) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 6494001601647080685604) (lf 876647) (lf 876647))) (node (node (lf 110511187370119) (lf 3195173) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 11678351406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4362592313) (lf 8707502788712033533960) (lf 4362592313) (lf 4362592313)) (node (lf 66527500509225) (lf 1071950177184972842) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 106505) (lf 3391835) (lf 106505) (lf 106505)) (node (lf 8781505959233624260750) (lf 139654620758136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769540) (lf 9445795890026731372552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726417) (lf 8707800055974254477374) (lf 7315726417) (lf 7315726417))) (node (node (lf 118757524684936) (lf 12214362166) (lf 118757524684936) (lf 118757524684936)) (node (lf 99517749035156) (lf 810743601981456430) (lf 99517749035156) (lf 99517749035156)) (node (lf 134704470204565) (lf 7231916388498450808846) (lf 134704470204565) (lf 134704470204565)) (lf 9372063017957968363702))) (node (node (node (lf 1335435) (lf 70927023808577) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 864785696656195608) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356244511) (lf 950357389318963242) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925315) (lf 8707664933691781955620) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3457327) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693907596) (lf 113261375242286) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12953567408) (lf 7010510420318724866056) (lf 12953567408) (lf 12953567408)) (node (lf 7449960491) (lf 1044931877552980016) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409704) (lf 6862972508620426952734) (lf 97318457409704) (lf 97318457409704)) (node (lf 14027366541) (lf 8560036924712169029644) (lf 14027366541) (lf 14027366541)) (node (lf 16443662515) (lf 9003083079038570184784) (lf 16443662515) (lf 16443662515))) (node (node (lf 104464276209806) (lf 16912769148) (lf 104464276209806) (lf 104464276209806)) (node (lf 135801968418983) (lf 6715425586424339398702) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023635) (lf 8560172033800502018062) (lf 2023635) (lf 2023635)) (lf 141303956283609))) (node (node (node (lf 9463472261) (lf 1157564759124410560) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 7822320290746845429784) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216672799) (lf 116011227922488) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778560549) (lf 8560226089090658467876) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988677) (lf 3244349) (lf 11610988677) (lf 11610988677)) (node (lf 61026049810447) (lf 109963377180726) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295801989) (lf 8707655911099364409352) (lf 14295801989) (lf 14295801989)) (node (lf 139104127590573) (lf 9003056039848619868208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (node (lf 133603213615283) (lf 9150485867354883948574) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858267791) (lf 8560145011103226118156) (lf 114912858267791) (lf 114912858267791)) (lf 136905641320629)) (node (node (lf 55528894308389) (lf 1135014320695902262) (lf 55528894308389) (lf 55528894308389)) (node (lf 66524279136297) (lf 9150512897748741242926) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368537) (lf 8560027921910960783380) (lf 14564368537) (lf 14564368537)) (lf 16980599027))) (node (node (node (lf 11208302727) (lf 3293453) (lf 11208302727) (lf 11208302727)) (node (lf 58827831861259) (lf 116558836432926) (lf 58827831861259) (lf 58827831861259)) (node (lf 105015911309471) (lf 6493884492663606050824) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040927463) (lf 1044926379994841126) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 3457353) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458762415) (lf 136352327729216) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135164195684672269221896) (lf 8560145008904202862600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203773255855) (lf 8781695112063214223410) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282159251) (lf 10939990040) (lf 12282159251) (lf 12282159251)) (node (lf 3557187605) (lf 7379481348182792060968) (lf 3557187605) (lf 3557187605)) (node (lf 1712335) (lf 7010501416418004992014) (lf 1712335) (lf 1712335)) (lf 9150688575524852891828)) (node (node (lf 8412526040113757855906) (lf 1144024269602144328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 94300641436780481776779288) (lf 7600923351756606799930) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2056395) (lf 936830091722686484) (lf 2056395) (lf 2056395)) (lf 114852675792889672658419804)))) (node (node (node (node (lf 548875) (lf 140204578824383) (lf 548875) (lf 548875)) (node (lf 6715398561535624495238) (lf 136349643374616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362559541) (lf 1153037512211431432) (lf 4362559541) (lf 4362559541)) (node (lf 942147) (lf 8560036937906308562980) (lf 942147) (lf 942147))) (node (node (lf 110512261243017) (lf 3326245) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292621) (lf 12886310976) (lf 97318390292621) (lf 97318390292621)) (node (lf 35738356228145) (lf 9445399573259522048008) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108608430249) (lf 8707800044979138199594) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 663565) (lf 3162467) (lf 663565) (lf 663565)) (node (lf 4362477615) (lf 6862945487022662680606) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443769480) (lf 6051171644292049518604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315529777) (lf 9445804926912800079934) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671579275) (lf 12886237248) (lf 10671579275) (lf 10671579275)) (node (lf 134152566636692) (lf 837768498280611892) (lf 134152566636692) (lf 134152566636692)) (node (lf 1098995421161226388) (lf 8781442890692871716878) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528306077753))) (node (node (node (lf 7158066364012550996100) (lf 8658067521) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 1144008873553674264) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823350956087) (lf 950373881993625642) (lf 69823350956087) (lf 69823350956087)) (node (lf 1597603) (lf 936838887815708708) (lf 1597603) (lf 1597603))) (node (node (lf 10403029131) (lf 3227955) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 139649654702126) (lf 26941189349415) (lf 26941189349415)) (node (lf 565315) (lf 9445480638052814864392) (lf 565315) (lf 565315)) (node (lf 16846282987) (lf 1153018270220484656) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 9150368773764572102686) (lf 1466419) (lf 1466419)) (node (lf 114362766885004) (lf 7010555458514021908492) (lf 114362766885004) (lf 114362766885004)) (node (lf 9224480056519836713138) (lf 9003083092232709718120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362330137) (lf 954870333990141982) (lf 4362330137) (lf 4362330137)) (node (lf 1107989974220161190) (lf 9297969756748374245422) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023575) (lf 8707908115977032499214) (lf 2023575) (lf 2023575)) (lf 1153058410315284712))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 9298113859841822457880) (lf 128104447402121) (lf 128104447402121)) (node (lf 96114251527134608588390430) (lf 1071972722542493758) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15638241445) (lf 9445669804630327558180) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154370575) (lf 3211583) (lf 3154370575) (lf 3154370575)) (node (lf 61027123585039) (lf 138550679928886) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893181639) (lf 801715504221143048) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 9445795912016963928112) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813074) (lf 3187075) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 133602945163411) (lf 9298113863140357341214) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532684431) (lf 8560226075896518934540) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028053)) (node (node (lf 88255274414891845003001860) (lf 900825489529700416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66524816023605) (lf 9371846808334429126708) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885001) (lf 6567833605142233874452) (lf 16711885001) (lf 16711885001)) (lf 17114816747))) (node (node (node (lf 13355835527) (lf 3408145) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 11544100904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 140200551866527) (lf 8559919828922833928200) (lf 140200551866527) (lf 140200551866527)) (node (lf 16577847527) (lf 8560226090190170095654) (lf 16577847527) (lf 16577847527))) (node (node (lf 927837191354310790) (lf 3408207) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403384971431) (lf 116561655005256) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147973) (lf 8781532959386884407304) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696787118) (lf 1071961172301299768) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 6715326495144419672198) (lf 878307490654584856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639461) (lf 9297978760649094119464) (lf 3825639461) (lf 3825639461)) (node (lf 1745107) (lf 9445471634152094990350) (lf 1745107) (lf 1745107)) (lf 8523817079)) (node (node (lf 1368103) (lf 1117009268907638868) (lf 1368103) (lf 1368103)) (node (lf 4228341803) (lf 9150512907644345892928) (lf 4228341803) (lf 4228341803)) (node (lf 8389369941) (lf 8781505944386189901844) (lf 8389369941) (lf 8389369941)) (lf 1153060609606975724)))) (node (node (node (node (lf 1204357) (lf 1153061709118554302) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 7379409281792660979736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 173727132631092) (lf 1071972719321268238) (lf 173727132631092) (lf 173727132631092)) (node (lf 1990885) (lf 7231916400593078714404) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 3260711) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 16644407416) (lf 130303739125901) (lf 130303739125901)) (node (lf 532537) (lf 7010501413119470108680) (lf 532537) (lf 532537)) (node (lf 1117020816129425576) (lf 9445804915917683802154) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5436219401) (lf 3260777) (lf 5436219401) (lf 5436219401)) (node (lf 4362477609) (lf 9150341752166807830558) (lf 4362477609) (lf 4362477609)) (node (lf 1663115) (lf 639588116658765836) (lf 1663115) (lf 1663115)) (node (lf 13577380159482921353264) (lf 9445795923012080205892) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 837756402512576650) (lf 13825761358) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638441930791) (lf 1116992774689718326) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 1044913185855307790) (lf 974919) (lf 974919)) (lf 113643749955258445950812216))) (node (node (node (lf 2483101701) (lf 141304359002305) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 7600842268271616311320) (lf 57728185999397) (lf 57728185999397)) (node (lf 34638576148527) (lf 1098994318964588586) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852597349) (lf 1098968476816965668) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3506487) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 109963242962996) (lf 34637904994343) (lf 34637904994343)) (node (lf 1613893) (lf 7231889363602151653384) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 8781532981377116962864) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840614172431630340) (lf 3178869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92484965266054652776169490) (lf 9371765731446508404766) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 129756332327052) (lf 8781442889593360089100) (lf 129756332327052) (lf 129756332327052)) (lf 66528305913909)) (node (node (lf 319523) (lf 864786796906020910) (lf 319523) (lf 319523)) (node (lf 35737953558581) (lf 7600878309163263246382) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 9445795893325266255886) (lf 8120901717) (lf 8120901717)) (lf 1153058410180968664))) (node (node (node (lf 13221666949) (lf 3293443) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289417) (lf 11544018974) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200686117051) (lf 1071984268823871592) (lf 140200686117051) (lf 140200686117051)) (node (lf 16443547845) (lf 8781713118765142343716) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723245044522893318) (lf 3195205) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524510375) (lf 113262180548666) (lf 97318524510375) (lf 97318524510375)) (node (lf 15503777927) (lf 882780298319167496) (lf 15503777927) (lf 15503777927)) (node (lf 8523735087) (lf 1044932977064607794) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 8929043885775664726162) (lf 9372080983420424912926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071971074416623758) (lf 8781695091172493295628) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 136905641074869)) (node (node (lf 125905692598437) (lf 954870336271843392) (lf 125905692598437) (lf 125905692598437)) (node (lf 35737953443865) (lf 7084387493895012302902) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007699) (lf 8707655917696434176020) (lf 1007699) (lf 1007699)) (lf 9372081034555501134010))) (node (node (node (lf 1122313) (lf 3195157) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 102265856147496) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551768223) (lf 6051171642093026263048) (lf 140200551768223) (lf 140200551768223)) (node (lf 15503777959) (lf 9445795906519405789222) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288457229) (lf 3539279) (lf 3288457229) (lf 3288457229)) (node (lf 105015105872015) (lf 116562057658446) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147913) (lf 9002947931467330224136) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976913) (lf 1071971067906097208) (lf 7449976913) (lf 7449976913))) (node (node (lf 31337759285257) (lf 13087522846) (lf 31337759285257) (lf 31337759285257)) (node (lf 64325255864357) (lf 9150449844055423057960) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 8560036925811680657422) (lf 1744981) (lf 1744981)) (lf 17114800375)) (node (node (lf 88859811084653856798556166) (lf 1144052856904466556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911276699) (lf 9298086864632337252424) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248755921) (lf 8707908119275567382548) (lf 17248755921) (lf 17248755921)) (lf 140754468897004)))) (node (node (node (node (lf 1204359) (lf 70927023841401) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 7822176175558769311768) (lf 22542605918217) (lf 22542605918217)) (node (lf 173731159212084) (lf 1071972720797663268) (lf 173731159212084) (lf 173731159212084)) (node (lf 1990887) (lf 9445525689442251440164) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3244331) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 100067235512366) (lf 130303739076749) (lf 130303739076749)) (node (lf 1056833) (lf 9445471630853560107016) (lf 1056833) (lf 1056833)) (node (lf 1925227) (lf 8707664940288851722288) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 3195245) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 927836091842150430) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906463941) (lf 8707502790911056789516) (lf 15906463941) (lf 15906463941)) (node (lf 7852679219) (lf 9003056057440805912656) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014032031887) (lf 16643981347) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015642841255) (lf 1116998272247857216) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 7674701296663068655630) (lf 1777863) (lf 1777863)) (lf 141303956300021))) (node (node (node (lf 4630618117) (lf 17249050873) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 7822239225953552613400) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216705583) (lf 1044951123838697520) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315693637) (lf 9445588739837034741796) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 138550545711156) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295834821) (lf 792708304966385672) (lf 14295834821) (lf 14295834821)) (node (lf 16980484331) (lf 9002947953457562779696) (lf 16980484331) (lf 16980484331))) (node (node (lf 117108257235091) (lf 3342709) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816619602099) (lf 7600923336363444011038) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929432590) (lf 1044912086343680012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 112434676543674628493180980)) (node (node (lf 1368227) (lf 1135014320159031342) (lf 1368227) (lf 1368227)) (node (lf 35737953558569) (lf 7600923345159537033262) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901657) (lf 6567779561946705330196) (lf 8120901657) (lf 8120901657)) (lf 8523833459))) (node (node (node (lf 4764803079) (lf 3293449) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 102265185058846) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115691307167) (lf 5239505895649074839560) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892455) (lf 8560081975002093977638) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 3342661) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015240155303) (lf 139650460008506) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535120437257) (lf 1071931485487300616) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 1153019369732112434) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 3825639475) (lf 864785697729937448) (lf 3825639475) (lf 3825639475)) (node (lf 5436465225) (lf 9445795892225754628108) (lf 5436465225) (lf 5436465225)) (lf 134705544077493)) (node (node (lf 125906229502117) (lf 1144021520621748288) (lf 125906229502117) (lf 125906229502117)) (node (lf 94298575369917379513745432) (lf 9371810780636921724982) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 104576584825608356753915930) (lf 7674647256766074994708) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8658067573))) (node (node (node (lf 4899282953) (lf 3326229) (lf 4899282953) (lf 4899282953)) (node (lf 102816082649227) (lf 116559507521576) (lf 102816082649227) (lf 102816082649227)) (node (lf 9371810785588751483038) (lf 639585917635510280) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047258185) (lf 9002803834970951778346) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435940873) (lf 3490133) (lf 5435940873) (lf 5435940873)) (node (lf 7010555477762724118670) (lf 136353669906516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502109321) (lf 9003056017858387312648) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944113) (lf 1153049056546455608) (lf 7449944113) (lf 7449944113))) (node (node (lf 84122707067016) (lf 1597612) (lf 84122707067016) (lf 84122707067016)) (node (lf 99517816152213) (lf 9371846801737359360040) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974708232082422267924) (lf 8560054940210190172174) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577880247)) (node (node (lf 96218610196615) (lf 95667712540696) (lf 96218610196615) (lf 96218610196615)) (node (lf 102816351084699) (lf 9372062998708729348180) (lf 102816351084699) (lf 102816351084699)) (node (lf 2097360) (lf 8781713109969049321492) (lf 2097360) (lf 2097360)) (lf 115457138711704186634616894))))))
set_option maxRecDepth 524288 in
private def p35034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d41f288bd109e235c49c84bb10fa1d021f2c3e519b121f629887d910fa23063f18cf290fb195436686a90d5a32da42cc4af0c6e2162192c0b3191a14c466c8fa119da12bc32180430af23eb4678878f064a2244425885991aa12f2192ccd90456198c0db81f50a220ab40048324826f3cfc09b4325991a3364192848507c23cfc460813710b221f22c7c0b3191a31b467685790c861cc429881bd0b1d3eb62988fa1037a193c0f480510a6e14c47d08ced016632342bc864f1f7a33440de81e703d2014463680150c861cc42c7cc090b1e32e40518fac9f87253c44d458f8d5a0a2419f858f15953efe32184af19b233e43ef878d0e8224f442a88db09793ef60db80b3191a14c466c811f0e3e0e5419d88ab1096235449b8fbd1f4233b42578643008615e439e84bb0f121e3c26d869b19e13ef666c8395036e1c7c0598c8d023e0cec455884b117608641298cf10f1e0f9679f83e4816714c466c81bd00aa02cc679865503d207b410c824504a60d741bf8385195233c46688cf7036e198c1ca86370e3e3efc3ec86cd0d521ab467a8cb905820fc40fa833910cf224c4a888ac816701542988cd9037a219c63680b306ba0dfc1c28cd119ee1f8c0dd871f0c7a3efc0f486130c2a193c678878f0e7624dc425889111563ef46548fc306720fac1f88cb901620a227e1c3910726084416f8ce49f7b06ec11583951f793efe38f81bb1f7e3362059c86718da015429881bd03da196c0594fc182a6052c0b185c7030d02ce35d80c9016614b2492c6f319e9219e492853119b20d741bf838519a233dc3f181bb0e3e18f44338fa11f7f08641228253195233c41ca878f0e7624dc425889111563ef62888fbb80120cea433c0c110cd3ec61098fa9803a0a1a492c0c10d76015429881bd03da196c29b48678d7614da298c1bd05360a641468cf318da32e435280a31f5214c4676865b1f6207ac1228253064632a466c8cf110ce323449281530c6a15dc2c38cf70fc60dcc3c7874112763ee642989210d7924960dc811d024a33441f8839504de227c4a0835f115e0cda433ccf10c6a3364636803b06e2028c35281b90186218c433884b10b2226c492826f0d7a104455a4fb1853633cc14c8c6d051a32e405186a51f6232347d78cd1070233dc31e8cf70fc6323401d8fb781461a947dac6bd018624947d9c90b10cd3ebe01d80a303723eba7d8c35d0d4a06e41bf838519b2334467b83f10c7a1f8c38f826f1136227c4258853118624dc45784190e760f0c19c4531853231b41468cb901460a6c67986a5037218fc01f85311f5a33447d7c3f104de3eae7d5889a9f5b00fc257837f0702323467b8579018612f44328f8992822362298c29918da00fc14d8cf30c7e12bc1468cb91f52028c35281b9037a14c40f586170cb233dc3f186bd123a248442588531136236413784bd07d60fc42bc8cd11f123232298c29918da00fc14d828d1972028c0de8219063a09141298ca919e2198c2988fab9096218c061453199e631b431f84b7095e028c35281b91122226c4878dc704da09bc3088c8305820fac1f8871d19ea33441ac801f004a03ac2a685309f53028c35281b9037a005c018805903ba01546768c8d095e18fc061886310ca212c429889b11b209bc25e83eb07e215e46688cf71f4f1c9c1ac4fa385b20a0a0f1c055191a01446368031002e005425781bd0c2a185c319864f0caa19640f18cf119e633dc2bc84bd11aa236442588531122243c4328fa319723e9605180c29f470a1c15682dd05b60b5c67a8c8319521a843308061036e18440fd871f07220d5c6684fa1837a016432d81e89f3f028c636809d05323e7602880c89f370e5466c4f9992423e5e4a088889f2b190402081d09f2732347c8c37119b13e3e3938359002e07b27c6ccd91f170dcc67b4f89824a0d627c3c70919e53e166418cf5016e1acc1434f8386a60d5400b861703d93e062e085fa9b8f06e403082bf03ed2206326869481df166c4408949120103b6076801d01dd32d639383810ecd32c667c849919b132861bd837d1b8d0abe1578ca119620adc65a42af855e329c1588ca2855f0af41578cc09eff098412c864f0d293df605e85ec9ef71c9c32587608f173dec671878b19c13dee3c8878f1a192d1e05b86ad05151a7634e8b130d062d1a7bcc94b11cf24cc4734f779952330c1578cb8996f32dc1608cf509ba33ba65bccb909ba32da34ec6850d022c5a34dc69d0c261a6a7bac56f0b8216c27b9c5671ee3144c2a94f6f85de3daa7b6c4fd09de16c27b5c6b30dd93da61fa835b0c4a0a2a7b3c6b5050d3d967b287150e1e3be27b2cea70e0e3aa27b1c6b10dd13d862058f5f8faa1f4c3184f4f9e9e06ac7aec18f005d144633181f88a1714442cf850a8d631ac435785ec9eb717440c34f5992aa23e247ac1bd037e097a42ec85d11e93d4e26785131ea53d5e3e58f5584e610227a9c5690aa53d463e888168de31f2c3fa46ef8d660a2a202c6f10c3a1bba0c4c5d3030d05fe0c485a302fd100e20285eb08053d3e0b2818d03553d3636e86df01d53d2e17d82169e93192c34a46bf8d7e1b143184f478d821b1c3184f45832206927a1c33107353d062df83c90f2d3cfe646817519b13cf667a8cf30df2330a057c0af016617b279dc1b9058a0fbc1354f39824a0d5a79bc1b50399) (ReplayFast.packedGroup 6 0x52a24ec0b3198612743b1400b923e32e40598a230b1e227442788931136212c46a83911f22002c6464f9f908e33e2005ccf303ae08640598cc306e633dc384870d1e7a33c467c866704921e946548f49196a07cc0fa84db0aee161c000800b0c023e3e25d8cec996f233c22687090dfe1fe46798cf50d521baa511ccb91446330a510cf91191a0d745104a239eee0ac41cf8ce4944304940de835300aa3f0248fcf91191a04941ae81bd123e24e67d38f8c923f075c1fa840107fe09e413d891f0e4e3e3248fc35d10f9245e1b98cd890fb06f479c812500aa30241068875896a17b2106c631005e0834318802f0f0a21360b683b49093009413c83588e7b1c9c3b1449d8fb21fb420d849d19f1163e0f1826b18da1a9414f8cf28a6309243848cf087cb1c3467c41e3814609a2078c6a919e502ce66c80b3191a0dc407841379126254444e40f18a6206f40788245122e32e409b8ce505be163c0f48013041e0e7c66883f10a6203c448b8cb9048a04dc67282df037a163c0f48013042619cc67a86a7041e0e7c668805118da028c1c888750166323419288af10a6227c137413781e221d412281e307ca04da2c7c0b3191a196467b853101e209147d0864f0a1621f466c8cf10f1e18cc3098917197221d46768043095e06f4108821300b601b464180a7109a0fbc672839f19a2047c38f80110e7a163c424484d872202cc646865919ee14c407882451f42193c285887d19b233c43c7863310ea078c09b8ce5073e213248bc245037a0b5c30781e90c2618547d84875848a078c29881bd037206ec65c8cd105ae183c0f486130c2a084419f83e28c1f004c00a82130c3a0a1a1f2c2450a6206f41f583ef19720b5c1f182830c2a00540f443e385ae0a120f1c5311f4233b40de81e703c6079209bc0b3191a14c407882451f4233b43078cf70af2190c66c81bd026e005400e809d03d2184c3278655042633c467982ad05ae1e3c65c86a504e2226c42589370fc61d0209bc0b30a6203c41228fa119da183c67b8cd9037a04dc02881e90c9e19546788cf30f1e0f941f1484d99a21c7c192873d1156163e4a7893687c732342bc864319b2121c3f187411272213c45e8f3f07c50f9632a8cf30c26183c67b80f1048a33640de8391042a084403682ad05ae320c65c80a7090e1f8c1f28418826f14c407882451f4233640de8c6d026e0e4424385370caa07a4009820f055a0b5c2888cb8826f02cc29880f1048a3e84676860f19ee04dc2c78536826f323467b85790086334408f83251156212c43a81368c1f03c412280b3191a14c466c81bd0cb2079c1c08cd1023e0fb41c98487066e245c4554325823e0cda164c2bd059232e2078c0f119ca0c9467b86590a6206f430783eb07da33441c08f8e8c1f06f42988ca901e233943078cb9059233642438397036e213416e82db19ea320c332806103f6224448bc84b1186105a426c1bd19ca2a1c164c2ad05960b247c2460f8a6233640788ce5090e32a41cb832519ee19640db80b3191a06f415e83ef0a2231b402881e903da0864129838119e23344331811f03ea219c19b45118146105c1f2c26903433f0c46140f187ca245c1928cf707ca33cc0788cb90d4a196465481b7016632342988cd9037a07b41c08cd1023e0e541f88337115e214c44f8f9f04dd03c61928cf707ca196465481b7016632342988cd9037a0b6448b81e903da0864129838119e2334408f839501e2027405b80b1190631b4030803b0a22224c427884d115a0044307833a81e33234668811f0cc606dc60482870506189c35b86b307d60fec67a8337115a213c44981f50a220b3402d8c83005e04b42d681a10aa203c248bc05100b214da3f5cf3f02690f962988ca9064a33dc1f28cb10cb206f4604891719721ab416c86cd050a0a1c3f583fb1ef9245e1928cf7195202cc2988cd9122e3cfc0bf8a21070233441ca83f1144611445124917864a33dc654853119b22e4446283811906334415f839507e22e345ca846517310f9632c81b70a6233640de84a50fda1b3434f86a90d5a33d465c86650582231464180a700c209b444e884f1126371c0fd8219072a079c1c08cd0864b32a40598c8d0a6233640de8325072e33941f28cf104a6193c7d081e919da00c42bc8fbf094a0cb246dcfc310c50f962988cd9072e33940db866304560f943ec87e30fbe33cc67c8655094a1b3434f86a90d5a33d465c82c1118a320c0538dc71126213c44e826c918b0b9419443e599b21e3c31b80b3191a08ac33183e50d12136c43e8741127a215446d8731016632344628ced095e010c25e48c58166302425880590cb632da43ec5770af233b442cc4b100b2196c26443e58a6233643c786370166323448989151096213c4488877118a247c49c87410e7615e43068ced07ca1af467943e58a5631b420f803b19b208ac33181b7090a0f0409a800903ee0ab41944325995202cc6468cd9064a08641298cf10c6e1e3c33188590aee15e467684b100b2196c26484db0d12245c42a88bf07c92166654832504a633c43318cd90f1e18dc10c873101663234604885919da12c402c865b10fa1a2426d8cb7899217042c6487d836e244c48a884b109e224443b85110002002409c48598166323402184b7095e0c941298cf10cc633643c78637043206dc42c884b1122)) (q (ReplayFast.packedGroup 6 0x27415b80b31eee32a465c81b903ce086406e80b919e60a9c35280ad04da320c44f8fbd1b8d02e606e81e703a60f9404e8025056e02cc7bb8ca9197206e410c81bd18120a7c6368fd303ea371c1c88c8306a60d5c05c80b51fe13f4e15b8cb9037202cc6618893109e22742c7826d07de1a9c6728cf505fa3f9206ec3e5013a0adc0598f77195232e40dc8cc30c0e197c332826d19ea22744278cd9119e12547e98cf3053e1aa463680f71906037417e86e919ca1fe41f7839708993f4e15b80b319861aec7e982a69753043463643e599b2079c1f281d3056e02cc7bb8ca91972002c6618fe919a20e545d383f1092a2ea45d5845108053fa60f383e503a6075c04e8025056e02cc7bb8ca9197206e410c81bd1fde3fd41a983590722187c0fa8893109e22747f4826d1fef1a9c67a4ff583ce074c04e8025056e02cc7bb8ca9197206e410c81bd18120fac0ca8269113a213c44981f51b8e0e44641835701723fc63e985ec9fdf079c1f281d303ae0adc0598f771952197c3328fe919e93fb679f83de9fd3009415b8cb9001602cc66181bd092a2eac7f48ba906a60d641f7862519ca11743754fe9805200940ca8f5f081211447ebc45706ae3e1631286ea936b0dfc7cd8cd087cb02cc15b8f77150d0aee0808cc2856f02cc6618cd9092a02cc6618fd7056e3fb465442b7856e33941f28cd9016606f415d839519a20fd47f4828305120bcc298c6ad1e790aee0598cc31fae06dc15b8ce519b2079c10c80b305760bcc1788c831fbe224442588c3136a3cf215dc2b719ca0f940598cc3037a0a0c14386b319ea0aec5c6845117110ade1f28cd903ce08640598cc3037a14c442588911fde32a40db82b7072e3f740fa81f30cca01847c24fef9fd23fb60f3824919e20f940598cc3037a1c2437f8cf319ea1ab417782868a6314c47f4c0b319863f5e05880b71fdd14c646180b3136a3f5c0f3853103b20f940598cc3037a0a1c79e82f501923fba7d8c0f718d926d60f3853103b60f940de86ad05123ec4366453187ca33640f382190166330c0de8531136a09243278ca903da01447f382f505e233942478fdd11223cf442586ad11861b347f68fb18fb2002c1f58418936b14c40f380b3198633c413082ef1fb514c61f280b3037a14c414386ad1fad14c67d883e58166330c1498c6d07ca02dc7f243e58166330c14a8cf303ce0f942988ca887cb3fa40598cc3052a33cc0f381bd03de09847f886b30dde26d415b8ce507ca24e63338938936b33640f381d7052a074c7f480b303de09847f886b30cce330c24a800b037a26d45d586311fea33441ca8ba708a21dfc1d74ff587ea0d346728397174d3fce0db839506713fc60598f3c9fd302cc14a8fe905ea3cf27f7cfe518d93f7e1568fdd00c233947ef81f69f6300540588fb09fdb00541444feb8e4e33da7f4c2931fcf31b40598cc31fcb03dc6414fe39282231a7f0c1b7055a07d40fb839900c233941788c829fbf19941798cf49fbb0ab40db839703ea07cc332806119ea0bd46414fdb8dfe33d27ecc7d90d993f5e3598f3c9fab25044904fd3815a3f460808c829f9f15e42958cec9f9b12bc32185790979147e28f85ec9157253c455448989123f2e1f7841683cf079c66c4fc58bce14ca7d6c611123a253c48741e783ce3e4e63680b3021a330a7c8c06f0b613e3603985b092732034375491f8cce1a5a42ac9291279079e0598cc3092a014448f829f03ce33dc67987e30c7a0a4c65c86a500161af449188551192107a48fc0b3198606f448f81e883cf24e432c80b303ce0a547e24f8380da084a43cc20f0422007430e828a8c1f19b467841e79272196400580b3198606f47d081e703d20e141c08015006201446468cd919a212540dd8f83082e21e446182ad1096183c4558ca9072a0c927c1c1bd07d60a24356853690f306ec08f84171186231c4258853115621e4192813507260f146728b5916ba114c5af49398cb2002c0598cc3037a32e40dc89391f06079c0f4838100a233646688c6d092a0fc42884f838cb202cc7e28cb90cb206f47c183eb07e233441c08fa7002e07aa7c1c29f18da24e465c81b9001602cc7c18cc2927332e40598cc31eee0acc49c806d19053e0e288849519b124e665c80b3198606f41568f77056a084c3398cf4924f06f47c1400b80163eb243ec85b124d002e00581251f25002e43e800b07d60d740de89389f17253c448487d86ba06f40dc81bb197233447c68cd91f16075c1b88373191a33dc0928fa70e4e09e413d83f508020ffc43e4f8b99b20d740de8f91191a01540f686591f153e360dc8cb906ba06f47c68655052a079a005c35d001606f47e5865503d601547c94fcb80163e327e4c1bd00b2196c0f54fc78c7a12bc01f84bd0e721af27c6cf8d016619647e2ccf319861c243868f3d19e233e47e0c6671f7f1e9434b4fbd90a622527d8c1bd03da196c32a85369223184442d89108017002c7d6ccd114430d7c66c454f896601bc2a7867109b1002e1ae80b3198606f47c88c8d00aa002c0f6891f8c9e19547c38cf0893b1a94135400b801633621f3c7130dd6203467c400b9f2232341ae81bd00163ce43938f8a8017288448f8cb903ae3e44646812500aa08641ae80b319860e441a68a230b1e226c42588bb1186002c1b9849519ee12743c483e702e2) (ReplayFast.packedGroup 6 0x32e466883f1019203c615880f119c903260f380c903b602cc66180b919b212541248cf1056e32e40dc800b04d6226c42588c308321bfc38487d919ea33cc35486cc81e302e415b8cb90166330c15a8cf50ce60ab40f3824919e21c2407883e683b306540c9802e819302cc66180b919b2125415b8cb9001606f45c880c919a20fc45c7840308a2114c06e8b86819302cc66181e70172336424a824919e20adc65c81b90016032467282b107de09ac44d884b1186106437f870919ea33cc32a86a91fb1032605c82b71972002c0598cc3037a03241cf80dd856a0acc67a8c830ce601b47a540b9856e02cc7bb8ca9197206e40f382190016336406e80b919a20e540fa8893109e227445683f11fe6183413540b981ba336415b80b31eee32a465c81b903ce086405c8ce5072e07d4449884f113a07641f7858e83b3079c10c82b7197206e465480b31eee037466c80b919ca0e5c0fa8893109e2274448884b1186330c24782610c9e002c1f7826b093a106434f8fd919e503261f28b908173099c0f38cd90172002c1a481d901922e420ecc0b3056e3ddc0f38267001602e41f280c983b203247c945118372224444d81f70943001c13643e5970e11642298926869302cc24a8cc284cf099c0598cc31e7a0a7c5d4426783ce0374059826119b20adc7bb8ca9197206e410c866704ce0e440fa8893109e22742c783eb0692320c053826d0d4a33cc14f8fe686930e440f381d3056e02cc7bb800b198606f417e851109422eac00f845d1f0a0d62133c1e70166098415b8f77197206e4305858f07ca099c1a443e583ce074c15b80b31eee32e40dc860b04c2199c66c8cc304da1a94679829f18da125405c82b701663ddc0058cc3037a03dc1f28c828c17079c05982610cce074c06e8cd901720adc7bb8ca9197208640058cc3037a227442788931b8e320c24a83e481bb02cc66c8cc3092a03721a4c1e703a60adc65c81b9001606f42c7826d07d6028c053835518da320c3128727053e0bf467b8cf312721f8c3fb8bae81bb336465480dd072e33941ca8cd10722079c1a481d30cca33d432f80b9056e02cc7bb800b198606f47e883e585fa2eac1f2801f01ce118c22a86eb0c4a0d521f2cfd706a503760f3834903a632a43328cf50c1202cc1308cd9056e3ddc65c81b90432002c66181bd01ba001c00680a3014e07cc6368c8311260a7c4278cf3113a22b42c7833b07d60fbc668870d19ca33e417e85111272007c312835881bb079c1a481d303aa32a43328cf50cbe182c303860119b202e415b80b31eee32e40dc82190016330c0de80dd04da334444d889d1096213c45d88d5112607cc000805b00c2320c2888ce5091e0f941f083df191a1e240b8812502a23dfc017857709b612c47c7451181720adc0598f770016330c17e8ba709422eac22d80e687cb04bc15b80b31eee32e40dc81e70432181c136889b109622ec66c800b1986123c7f643499952199467a865f0c16181c30081e7016609843278cd9056e3ddc65c81b90432002c66183490062014402c805503b231b47f38ced191a2e1c05182fd01ba09b46728cd11136123c1cb884b117623541f087891efe136c25d85770af232d467b43498692079c0598ca90cca33d43038cd9056e3ddc65c81b90432002c661849507ca09ac13683ef000e029c67281f319060bf44488b8d1712212c22d88bb163612260d683de87cb02cc6618cd9092a0d240de81e704c2193c0f68ca9056e3ddc65c81b90432002c44d889d1096213c45d889307be07cc00380dd19a20dfc79f4349837a079c05982610c9e07b4654866519ea197c66c8c09072a33441f2802d069204ac358863087cb0adc0598f7719b2079c130864f0c02181c3048ca90cca33d40de81ed136a32341ca8cd1070233dc1f283eb198612541cb8ce5072232e40dc835b0c4a1224425889b04da029c64182fd127212b45c64489816633640de81e704c2193c0f68ca9072a33441c08cf70722230c7f443e58166330c24a82b7197206e4005851104d631b444d884b118624dc20c8fcf118102e67dd86091f36334405c83e5002a02cc65481e7198606f4130864f03da0dfc1c08c8d19ee3f9444d884b1186247449b8fef1f7618043328cf50912320c07b8c6d1f9e33cc7f8c7e30d793f3e00586a91f9e3f6439f4fe98166330c24a800b037a105c20f83eb0fc60d6c67986251fb1122615b8cb9001602cc66182fd091233927ddc1e7056e08647dd8ca91fd232e27f7c1e71f760adc6548cb90432181c7f4cdc7190602b47c94fe59f760f9404e82b701663ddc6548cb90372079c10c826904da0fbc30386a719ca371c7e9ccf505fa320a7ddcf9b19a202e404e8015056e02cc7bb8cb90372002c0de88911126212c4278937113a09b4301860d0d3e1a94679865503da0dfc1c08c8d19ee3f647c98fcf0e7d3e6e04e82b701663ddc65c81b91f36224c427889d07e209a27cdc09d01ba0adc0598f771f35037615b80b31eee32a465c81b903ce086400586070c1209b444e889f109e214c66c8893115e3eea05cc2b701663ddc6548cb90372079c10c800b0172334406e889d113e213c4298893115e3f4c3048cd91f770e547dd81f29fa70adc0598f770172334406e889d109e224c7cdcca9197206e40f382191f3607d206ec2b7197206e41f8858e8173))) (q (q (ReplayFast.packedGroup 6 0x72c445892910f618940e18fe707d60d6c7f4c11d024a1faa288c6650a211fae0058c99191a010466c836f0fd53f9e0058c99036a3364320836f043a072c442894f1122226c48b8ce5111225044638ba71fca33e465887e108313f96252832a922f0e5c48b4f9f99b2002c64c8fbb18da0dbc14e8cf30c821a7c30e873f197206d47cf81d11f2a072c0188003191a08640928fdb19ca121c1f7826f1136253c46184190fc633dc1c1814a9fb7070c16f839f04213e7e34f800b193206d4442894f11363e7c13783eb1f9d3e7e4448941118e221c4a888bd110a253c44d8cd9001632641b7829d19e618740e1809d014e320c03682e10426085c10c832307220e7c67284870f6e0fbc20c83e119ea1f643f087891e9a3e7a7e7c69f001632640da826f04da0fbc1568fc719c93eee34f873f197233640058c99036a00f40518fbb19e61aa467a836f056e22144a7889b04de09b43db83eb055a0b046728ca91f8f0e7c42942b799b2002c64c81b503a2072431d821d19e20adc6544fbb8e7e002c06086bb05511cfe66c81c3001632640da8291051e33cc636836f0c8200f40e888851112222c4a7894112522244490887b1f763f5c39f8c8d1f8e3efc1ad8355004a04741c7828b0dde04e430a869f19ea15dc35e87d90fc21bcc3b08cf90f4a33c27e3c00b193206d4320803d19b20dbc0e88889128221940e186251f8e0a2a7dfc28f18da002c64c81b5052233cc320803d19b20dbc0e88889128221947df8fc7813a030a7dfc391051e31b466c800b193206d41488cf30c8200f41b781d1110a253c4488fd7111624a443d888712a222f40e1828b0dde185430e869f19ea3f1c3f187e119ee33e47e78ce5090e3f6c10c82371f7e33c27edcfed19b13f3e1c88c8d0016326401e8cd9036a0e7c654821d0cca07e400487ea9f8f002c64c81b50c8200f466c836f03a23ee67dc88888e7f33640058c99036a0a446798641051e31b401e836f03a23eec44489411242070c7e3838319ee1f8c7e7873e927b070c1cf835b1ed2187c00e82168e7f1f8c092800b193206d4320803d19b20dbc0e8888b125224f44448941124205342bb873f1fb3183435e42cb836a087416581f49faf002c64c82d705b232a4672821d1fb93f3e0058c990c82005435e869f0d420a2c16e8cf49f8f04941488cf3051e31b47dd800b193206d4320803d19b20dbc0e8888b125224f40e183591f4e185c30f86250e3a33dc3f1873f0e7615dc3c4878f02a233c400a828b063a1a5a7ddc00b193206d4320803d19b20dbc0e888891282231c1f583f519ca121c20b4f9b9122226c48b4f93801632640da87b704d233d405382e919053e3e30381fa897b12bc25e4f878336112a7c2cfc311093cee48588dc996f191467b4ba99f1622125d3c00b193206d415682e71fee09aa5c7c5230bd92e1e1108ca8944304944dac04f029524fe29085ec924f01840fd4917857a0fbc13582690c0e001c0fd48d58d4a1af2460c6690c61216e37681990a72035a429c1c30c3a189410b884f803e0d6a425ccf519ca1ede3538f3a8567070c15682b30693007401282170c3e0d6a159c2ad03861edc10b801f00da0d6c641862505660d223dbc2ad0c3a19cc1458cf5056a32e23d7c00b193200c4022804119da32342c3812502a5182e0058c99008a00f4676852b18d914260da864506f6072a1f2c89b112209ac1348607000e07da1a4c28b19710326051800b193233940da80c907de09a2064c89f10a622bc0648ca9113a213c44988850016326401e8ce5001632640da83491e6e18040fa839719b10d260058c9904cf087466c40c991aa22140058c99007a33940df80c919e219b41338cd1056e0d741a48f370c1633b43d78cf307ca33b410c87270a111ea6661822f19b1142632484af0d2e1a643d484db0a1212ec25985771e8e1da23d7c4af00163264442803d1e6e086448e88d50d4a3f1c25c8cf709b6192c34c460b86ba002c64c891719ee33641ba8c8d024a163e02b858702a50f9667b837719b10d261ae800b193218cc32086450c8e33cc67b8ced0e4e12c47a387690b0e33641ba8c8c856f19b40df800b193206d460481d1039218cc3228647043233dc67686970d321e847b683a500e20852133c8850016326401e81b507e628840e8860503cf0ce40edc39319b103c61b08cd8819322140058c99007a18ec79b823719b102e6039821481671c9c79c400b837a02cc66181e7056e32e40dc80b904923364678800b01e212540648ce507de163c44e884f0dfe1c2467a8cf30ce60a7c63680f7190601b417d8f4b072232da064c0b31986079c05c800b049233c40648c6d053e3e1a064c0b31986079c05c800b049233c415b80c1054e1bfc67a867305f21aa41f3400b856e32e406486a519e6195434f860d0c06079c05c824919e2336400580b3198612540ed8ce507de1c4c3668cf90fb21fb420c8cf711961e3c39d885b127d076e05c82b7197203243538cf50ce61a7c0f3824919e202cc66182f907cd03c615b8cb9016603c466140dd8f5e16843db40c983ce02e41248cf10166330c0ed826719ca0e7c06e80c907d63f6c05c839f03ce092467880b3198606f417c8673042e007c1ad862507cd037605c82b7197202cc66181bd01b9099e15b8cb90166330c15883ef0191076e0598cc3056e) (ReplayFast.packedGroup 6 0x12643f0841e819333640058c9906de035c0b88c09019232a410e8fef1fea3e7c6418885110e0b944a78951117a0adc191825f0e7e33d4333853919620f7c1c88ff310961a7c37586ed101e15342f6484b8192002c15b825f1952336464c821d06de3e7c442894f0e7e33d429c8cf901ae05c44438951117a32c41f4878d19ee192c39383df0722199c44489411242226c13281c3036a212c63682a901461aa4137863107d600b41ad484b8016326414e8cf30c821f8435e473f8d4e144229cc2b7064633640058c9906de0324654821d1f3e221c4a888bd1fde3fd464182e501ae05c46048cb7092e0f7c1c88ff30d610ade66c800b19320dbc0648ca9043a3e7c4438951117a3fbc7fa8c8305ca035c0b882b7058233d429c8fe519f114e60058c9906de12641f487890f1a1e4467b8cf10c96247a15bccd9001632641b7821d1f3e221c4a888bd110a253c7f78ff519060b9429c851119ea3f9467c8cb1056e0fa44128b688a73002c64c81b519b208741b78f9f110a253c1f283eb110e254445e88911fde3fd464182e50d3e181c35381f519ea0e4415b847b0dd61214252866707d233e43c88cf0856f33640058c9906de3e7c4448941118e221c4a888bd101a33e465883e91056107a064ccd9001632641b781c3036a14e439f823719e219b44278fdb1906339405382c3090e0fbc134889f113625044a788891186032415b841918da011402087d9053a33b46468cf30c9a1f843f18cf919ee1e9439383830ec51cfe66c800b19320dbc06b81711f3e2214443894f12a2226c45e873f10d60b7c171884a90d7070c0058c99036a3fac108801f00da187c339835b190633d41f580a70d4e0b1c138453999b2002c64c836f036a086418e8f9f110a253c44d85390ce63fa442dccf519061e2e35382c7014e09b229cc0d702e2086466c800b19320dbc7cf888712a222f439f8885129e21ac44d824d19e20c7419181c3036a085c00f805b00da01cc64180a71756339442d82c719ea1e2c1f5826f0d3e14e23c5ccd9001632641b781c306b611ec1a98727101a0e3c67c878b1ff1216e053800b193206d4134826d07d61a7c353847910b633d25d5c0a708420b0c7ff473f99b2002c64c836f07220e7c1ef848719c9183e7f4821681af070c5d58ca901ae01b4170860f0e7e32e466c800b19320dbc7cf88891282231c7f48217073e33942438fca9fd301b47f5860f19b2002c64c836f1f3e222c494887b110a253c44d861f0c4208143398cf50d4e3fa40e1800b193206d41ad83eb04de027400680a3005e31b402787ea9fd7183c66c800b19320dbc7cf8885129e226c0e18213041e19cc1cf884a909f0b84336824d1f05183e66c81c30016326410c82370c1e084a06bcbab1952213c39f8cb90386320c06b82ad05860b1c6728cf5073e3dc6339821700e614e67b886ec81af1cfc65c80a7175632a44278cd90386002c64c81b506de3fac7ff82df073e3e7c442894f113621ac13682690d4e0fac67a86730dda3f6c10b85390646016c06b819908f13e7e0058c99036a3e7a7ffc00b193206d467283ef04d2227c44d8941129e222406481cb18da190414e8cf29fd733640058c9906de2eac654884f0e7e32e40e181b5043208dc678866d1fb6339424383ef04d2227c44d8941129e222446180c9056e10646368045053a33b467984b10c9a1f8c7f5863097571cfc65c8cd90016326410e8fef1756320c7fec36f1feb018415f81b51fea07dc300860703963e147f64ff5836a2244449894f12a2221444e81cb0c063fb27f7c00b193208740da8ce5072e0dbc7cd894f110a3e7e0e581c90c82182c6794b6196c62d8419f8b64975733640058c99043a07bc427873f19723fbc5d58ff519ea32dc67c82e5109e33640058c99036a32c41b78f9f19e2199c3758ffd053a33cc32087e10396221c4448951128222f4463841907d63f9a7fec00b193233641b78f9f19e20b94427873f038631b4154803d0c920adc4438951117a0f843c68cf70e4e18c40118029138611d40734ff599b2002c64c821d036a1a9c16086650a2207d44a78893110a254444e826d00060dbc15b4cb785ca32da5d5c2e51fde07bc427800b1fea2eac67a8cb79272097c7f24bab99b2002c64c821d0e7e32e435382c10a22253c4428bab092e28ca5d5ccd9001632640da83bb07823cfc0e58bab070632da7fdc06b0b613fd667c8fef072233640058c99043a070c2518ff507760f2479f8ff907d63fec67b872707063ce27fdc5090fbe222c20c88c9925223227fcc1250386002c64c835b0e3a1c9c67b86450a121f7c44588550e753fd666c84a3140d3fce1fb819f08f13fbe25285fe9fcf33640e183e107be1e3479f8cf71f7704941c18fa69f3f06d431d879103960f8444389511179213e66c800b19323eec636829d19e63e7c654821d109e0e447f34fed814e0afc1364fe7801632640da864119b20dbc0e5888712a222f424b83df1e7e04940278f810299213e39f8cb90d3e3e7c6548cd90016326410e81b51f7631b414e8cf30c820dbc0e58885129e144467a88911136245c67288891282231c31281c31fce0c8c18e8f4d07d60d6c23c847b004a04ac094884f03453d3666c8497001632641b78416909f18940e1846f109e3d32288c2c10a213f9e0058c99036a3364320836f043a)) (q (ReplayFast.packedGroup 6 0x2312193c37719e6035c19082b71f3e221c4a888bd110a253c05981c3124a0c9c67a86a70a2232a41cf806d0c1d0c9e0568321056e035c05980c900161aa41938329090a129467c8fe70722289407384630dd619cc513c66704bd28960e1801f06b6185c39687270fe21b32492c37719e6035c19082b71f3e22144a7889b0166070c0058c99036a320c0538ff519520e7c7e7878b19ea19cc10b86ed00e6148c2a9434983860d22462c00b193206d415682e504da029c64143778d4a002c64c864101ae0c8415b8f9f111225044908885129e226c05980c9036a1af43f08cf9094a231464180a704de1044547432181ae02cc0648cd9001632641f583f519720dbc7cf88851112253c4a0889b12422e9c1908cf30c821a9435e87e119f21294194432181660fdc1fc8c09171d035e0598cd90016326410e82371952035c67840b399b2002c64c836f01650b2615682d71f2632e2059c32101660cfc0648a8881670b24242832107d603241bb8219124a02ca1f1cfe3111102ce5448cd90386002c0598c9886ef0b24242832107d603241bb83e3124b0d742a68f9e87c733640e1800b193202cc5ad437787d633640e1800b1932302410e8237195233c43368211042a0b5c00f807300e232e41f1889b129e230c1bb83570c2e1cac34c86970f5f173c2d84377890a0fac1ae8416859333940648cd90386002c64c8c0905920ddc2438b9516be0f141cb83c7046e289c6548b9f19e2174c3368211042a0b8c039807119ea16c43d1877719f21fec5d043e399b2070c0058c99036a087411b8ca919e219b4427821119060ab4053826886ef0c8467280c919b20cfc167848717210b3e66c800b06de3262164c32107d633940648cd90386002c64c81b504320b3c65c837719520e5c16483e5129e22141f1833f06de002c64c81b50396072432287af19ed0f8e66c849117290dde10c82cf19720c841f58cd90386002c64c81b5049a33c431d83e3055a07f41718cf50d4e09ac44f89411112072c1ae80b386ea0ddc64680b319ed0f8e0058c9919e218ec1678cb9064233940648cd907c60cfc248836f17210f8e1f58ce519b2070c0058c99036a0f8c10b867319ea1a9c162826b171a2e2444f83b7128222240e543e399ca33640368c830586121c5c642cf864233940648cd90386002c64c840106de121c7cf8b91110a0cfc4a78b9511220e5c7eb8ca9171a11145d083e319ea206c16786751fd50f8e33986b31f52085a190cce506420adc10c81c31f3e22244a088c719b2121c0058a2504be03241f18cf316363f2c65c43e3856e08647cf88891282231c1f18cb907de3d321f1c00b144a097c67880c903860f8c359892496bb03241944b1b8d5a0f8a512c219049a32a40e180c9059233641cb82b7001632640da8f9f110a253c4488f9b03ea32e43328fdd19ea1acc1424321864233940648cd90386002c64c81b51636087411b8b8b195233c465c884f19060b0c053848707de289413483c5113a25444678f86963733940648b1b19720fbc5ae4b1b99ca0adc0648cd903862c6c7eb8891129e22147cf4b1b96b20a0c14282c9003a18741098ca886430adc6728321163632e47f48b8b819233640e1800b1932087411b8ca919e219b45d54b1b8386336424380c9001632640da8c0907de2d7410e8237195233c4336884f19060b0c0538269113a25444678b1b07223e1a58dcb5d03862e4c10a83c7003e01cc0388b9d06b6174c39585b086432e640e18cd919ca121c0b882b7019208641908f9f110a221c4a789511122226c45e83df16360e441cb8cb919520fbc3db8b8b19ea0b0c7f7c6731fd7320c7dfc06d042d2e6666c8ce5090e0adc0648b9907de32e47df82191fd33e7c4428887129e254444888bd16353efe66c84870192070c5cc83ef1972002c64c8b5f1f7e08741428ca90c3a2eaa7dfc487001632645af8b99043a0fbc65482d719713eee3248cb78cda093434b4bab85ae0a0c00e8212963705c415b8ce5019233640e18fd705060a1400e8015004a00a405b86250d660d6c6418cf50722058c16783df1e9e2e2c2138b1a856f33640058c9906ea0ddc646884b19ed035e0e1839f0cda093416f8210819333640058c99036a0dbc0648cb905220a3c6798c6d0c8200f40e888891282248415b8cf50d42035c7f88cf6901f22244a088c70839035e393800b193206d466c836f019232e41488cf30c820a3c636803d03a2222c494887b01ae05c40e18cb7101e121c67283f5175532de393800b193206d466c836f019232e41488cf30c820a3c636803d03a2222c494887b01ae05c40e183eb1757212c6468fbf026a04741ad484b83863eea407ccd9019232e40058c99036a0dbc1488cf30c820a3c636803d03a215364448941118e105a29cc6570ec50ade0648cb90d6633640058c99036a0dbc1488cf30c820a3c636803d03a222144a788911fae22244a088c7056e33e429c8ce5090e153467b87e3083d15360648cb9052233cc1478c6d19b2002c64c81b506de190401e81d111122504463854d07d6105a2a6c72719b2032465c800b193206d41b7829119e619041478c6d007a0744442894f11223f5c0e1828b004a21241ad83831f7d14e635981c307ea203414586eb080a02dc05e86710aa50ade0058c99036a33641b78641007a07444448941118e) (q (ReplayFast.packedGroup 6 0x3c6078833881af035c67982b5051233d215ac0b319ca0ab40078cd1001632640da82dd05c60ba465c8ca919060ad41cc8061113e3ef40fd428981ae33cc0598ce5055a003c668800b19320a244a88887113a0ad465c82d7195233640078cd1001632641b0821d1f3d0ad60da83f309390ace0598ce5055a003c66883931fae124c65c83f308990a2606b8cf305121bd467c4289912602cc672800b19320a24678864b0f4a33641658cb719510a2644980d719e633640598ce5055a003c668800b193206d41b08fd7046e32e41f9849d1f0a072a06bc60b001e33440058c9906ca02cc67283ed055a06d40e88885129e224444d826b059232e465482db0732249c64140c983f6001c13840b38166002c64c87a90166002c64c82df04ce32a2059c00f19a2002c64c81b5019232a417582f905ee32e467a8c830f16227c4a08889016503260078cd1001632641b280c91972002c64c8f9f1fea2214641894f05fa1cfc67a40c9801e33441798cf50cca3f84448894f110a003c668800b193202ce0788f9e801f002c64c81b519b202cc661822f01ae22144a78891001e32a414482b319ca032465c82f11fbe320a064c2b319ca0a240078ca901920adc06b8885129e33640058c990166330c117873f1fea3f4a159c289055a003c65480d7110a253c44d889119b2002c64c80b3198608bc0da83971fba07d40f98cb90c0e1282144c00b001e32a406b8885129e226c4488cd9193206d41bb8cb90512245c6724289801e32a406b8885129e33640058c990166330c117837719721cfc67a82591eee26cc5ac8891038606d415186a9051207dc32f86630dd633c440688110c9218c434b86990e4e173c3d842898512320c66c800b193202cc661822f001e09641bb8f7716b2035c15080ad1366222c494887b0386016c00487eb024a013c0174289801e32a406482b701ae22144a7889119b2002c64c80b3198608bc0e181b505723fd40308cb903ee199467a86ef01620e9c636400f8192035c442894f113602cc0e1800b193206d40078ce5073e0a244298349056a0a2c6418cb90f163dc467a4289801e339406b8885129e226c0058c99036a0bac17c82f710b632e2007c0c901ae22144a7889b001632640598cc3038606d4007839105660a2463680f719060ad417d82ed19ea32e435380a304d90ad603682b504c6083a144c28906ee32e40598cc30192003c1c882b301ae22144a7889b0386002c64c81b507de21ac1348263014e0ad4641428981ae22144a7889b051232e415d8c8305f61edc67a42bb81660aea144c0c90166070c1778288801f02cc06481c3074a003c65c82ed05de320c1d38c6d05130a2479e43a7816603dc66142898d5a02c414b8288801f0e941568cd90166330c24780c9056e002c64c822f01ae2214443888d129e2544485889b117a23741f08789001e0bec7e8400f9986002c64c81b519ea3cf435386ff04da33c4001800f014619b43248c6d0d2a136c2958ced0c8e12e21d2ccd90166330c24780c9056e002c64c822f036a0ddc65c82b101ae2214443894f12a2226c45e83e10f120f9c1d28cf51e7a1a9c3c586ff04da320c67880a300da03ac336864918da1a5426785230aa10e961f38cd9001632640598cc3045e0ddc65c82b1091e032415b80d7110e254445e83e10f12223448588dd110a253c466889b038606d4604867307ca33cc32087090d4a33c41368003001e029c641806d056a039c1d283a70332113c3fc86eb0c2a1a5426d8f6d097233b21f2c6730166330c1bb8cb905623364247800b193208bc06482b701ae221c4a888bd07be22144a788cd0d520f921f3c0b319860ddc65c82b119b2123c0058c99045e032415b80d7110e254445e83df110a253c466889b036a0274136869f0d4e33d433983e58dd61fe40d6844e86ef02cc661837719060f940588fb087cb032405981c30dde14c41454377819202cc0e180b7168e1bbc79e40c999b2002c64c80b319860fac0648ce5091e0dbc2a680d685970e5c33282ca856b19b47df40d799b2002c64c80b3198608bc1b78f9e81930fac66c800b193202cc661822f036a0fd41fc83f719720dbc7cf8885129e226c0648cf5056a1a9c13540c999b2002c64c80b3198608bc1b78cb91f3e22144a781b501920ab417c83e51951032666c800b19320dbc0598cc3197212541178f9f1112250446384190fb222144a7889b1812035c3528cf301920c865c782a081af02cc0058c991972070c0da826f04d6029c7bb8a231fdd03260598cc30d3e1a9467986cd0c2619241f38cf0816733640058c9906de002c64c832118da00f406b80b3036a03241fa8cb90392028c4448941064f219406140c981ae3e7c4428887129e254444888bd019232e41bb8cf919620c9c1c88fe6864f035c0e18f9f110a253c44880c919720ddc67c888b125221ec66c83270f1a33dc393884b06b604743f5432781ae3e7c442894f110e254444880c919720ddc67c88bd1ff20c9a064c0d7016603240e1800b193206d416c8283050a009405b86250d660d6c49e8c8319ea0e4465482cd00c207ca1bbc0b301ae3e7c442894f11360ddc05984a516b9128e05d85ec864f336479f84a307d10c8605981c301920c842888327197114460588fa2864f035c19082b71f3e22144a7889b01660c9c1bbc2e71fee) (ReplayFast.packedGroup 6 0x119c5c64b5d88ba2d72427c1bf109d3f5e0ae81809fab17242fe4fd389a216c27e8c5130a653f3e0c8846b034d3f2e49d87969f7f192c3b08fb18c3e1a5a164c78105913ea63e281c69f4716bc0c144f789ee16c27cfc46702d60ec265bc5690bf5255e18c871891b33f5446c48e5996e239247fc8ff12ad3e6e40e85fc9f27193c34c4f8f82c606127c3c56b0bf53e162898f778ace14b27b8c14716b53d363e487c70c613d0e2f587f492b7252447249598f36250c4ad85f312b21ffa457c941115d3cfe3bd87510f613cf63e185f308761dcc3ff4cf7906a234a67ac3c719e71dc43cd48cd8b8e23320e3c475038d33b64958718998713342754cb98e36251c65bc949125d16362e2858c996306f41c44cad8f6a19ac2d848578022242c42b48cd8eba2332654c1950a2e17b2646c56d025e15f25ccc79b0daa2e644a548ff921a23fa469c5cd0bf921ce4698872990701bc0754c6d99fa32741108cac91db256c4764c098cce1ba25d3c5f30ede2e9a246c1c109192eae2228b92974f1b5c38c880317431224495458d8ade16322cac5950b260e722c4c56f0b1107d62b781f4973f1a1c2dd807f099a157c2754b998e3224c64998930972b11bc144458d8e9e1632454c8d311512e4e0f8839c97232584453c933114d2e3e4a98796828305240a0802e971b05ac5c5c19103552e2634084ea96bf144c2f648f98bd214d21d7c5ef11f10eb61d685af075d23e63dd876f0ada16dc39988f8915b22b43c94b5d8f062c6a5adc16316b3171c0c14b1b906e245a512c56d0e6615f2511c54901d926ce2e387ea91f315f447c88ff12aa24344a2895d12ae1e4c3fe86f30fcd254e7ac8944927b1eec1fc48b392b622ca36fc6df0ef924ee24489428efb1df43c08630924f17242fc492592c223ce49988f2922f1f1440a48fb8ee20ef47a148e3908617f246ec46f1e89233e41a85fc919b15bc0a3858c918b16ec340879a8a6317cc2248530917315cc2f648b58cda1a62057c0af005d22c63e387f0915b165c275489d88b6227403181a8913b116c2888267031a00ba44dc4551e8922560178891831e068a444c9491169220e3bc87750c6121ae3e587f090cf250449d485b88c620542f581a490a71f3c3e686308ff71f44237881a8fd715bc2c64589897e16223d4c56f0b11026e092835281330264009809a8f1b1b7c37186308eab1d1c3aa86308e7f172c41c85fc8c1f0cfc201460b867e101a2a6c5d3030514c636b88008a470eec1cd451188b605ac0d244a18ba60aea249c81d05e5123e46988b885ef0bdc47c448d8d5a0a1a244c95b12b1113e19f83b0889b17cc3b9842f0ffd112e0c88f45080e05940b5835687f317cc3b984470ffd0f962e283e487e7133c28743e792aa254a1f2c8450bf90e9e42282f2874b23e44aa88e28733174c1654377929223ea1a4c46702d63d1217bc95512b90ace2e582b285e7172c2fe42cb82be060a164c66710250aee0b18182856f1d0c3a68630856b243444142b3907e17f2144c15f1e8909c62e287b084cf063c0d241cd808a07320fac4bf0b15079e33b86750b61076e35986ea838f1e0c40a40b9837e19dc05c40c98c4a18a40958358816709dc3184005859e03240028cc301663394156800f19a2002c64c8cd9072608bc2478f9f110a221c4a78951119a22f4244844a81e322ac44240d78c961a5a064c00f19a202cc1f68ce4800b02cc67282ad001e33440058c99036a035c67b836d0c8a1c7c06483f319720b6c16b82dd190632a467a8061073219940fd88911126253c4a88885115a0cec0028267039d03260078cd101ae33dc38f800b19320db40598ce5055a06d40788cb9019232a417081db1906029c138889f128222bc0f340c981e232e40078cd101ae33dc38f800b19320db40598ce5055a06d41cc8339116224a444b88a1038e320c1748cf50d4e199406441c7814e01847c7827081e3003c66880d719ee1c7c0058c9906da02cc67282ad036a0b6c16b82dd190632a467a839900c2199419c886703f5035e0598ce5055a003c668800b193206d407880d70c6618043208cf3038e0b6c16b82910d5a320c65486cd073201843ec87ed03f633e444883ed06ca12344a788c30831071e07880d701663394156800f19a2002c64c8cb907e60a2464182e1195207d41cc889f1282071a0fac0b319ca003c66883f3055a3e4a0e3c6050c0206d444a88af03ea071c19c4289816633940078cd119720fcc1448cf50016326407880d70c7633c43208cf3055a06d406580a7060e09c47dd889f113a1e944a0895119b233e444a88cf0ff60aca144c0f101ae18040598ce5055a003c668800b193206d416e82e305d232e46548c8307e60e6403080a703f604dc13840f181663394156800f19a2002c64c81b50c0e076c654839901e233d416e82e91972320c1f9806103f6224c4a8889d1f2503c60078cd1016633941f682ad001632640da81db1952181c0078cd1016633941cc86a719720b6c641806103f6224c4a888ad0c1a03c20edc2d705c63fdc65c40d7816633940078cd101ae076c0598ce5055a003c668800b193206d41448cf505ba0b8c1748cb91952320c1f98061014e09c444f8941112a099c0f942898c1202cc67282ad001e33440058c99036a199465482d705c232e464183f3014e09c444f8941115e))))) (q (q (q (ReplayFast.packedGroup 6 0x85a0fac5c303e943d602780530b1543ce0ff82fe9ebb439c0d481a702d23d72878c77d103142ee02890ba902f02b407546df902a1b7c40b50ef8c2e0d52876c5e70a5943ae0c881a6a1d318943b348fb9e7a123c47d50e7831a05940d2439b8ee60e6a872c6e109713fce0c68ff2a1c711540d350e184e60a9a86fc6cb0fe5437642f8918a1b709cc2014f1190563c4286cc5e7102d435e0c98356a1ab1cb41ab500782d2401a869c5b70b76291a867c83d219d42d63b890b4a1a31dc43b78ad0a19f17f42d085a310b52146428879a8b3717c4266859aa19b03940d350cb9f2e21925f2c7710ede2f92864c5a30bf905be090816ea18f187c3b350c580aa07b632c81eca1871a0449950b5904a42d2281c93b0f3513ce28184f30b61430633586690b6142fe2a982fd0aa142ae32590aaa17b072c1f1c3e3083d42ee32a829f03d93f2e3dd8fcb0ffd2f8e3b7877117c5123614b848ca1730c8c155496584f618c2247c48f12c923ee21d88fa9e833d0485bc93b1e7942d67e58f3c82ab023c0b18f5a829f055400b814ea16719b410b50b18dae200a857c3130dae1c62856c0b7005d42ae32487f69ecf02dc7b350a981620a1a853c6590ec140763dd87332039429621f9030a147168c2d08451089d42860fe825a8d271a3c3498630a13f1aa4318509d8fa2101a84dc2fb0dd942661ee86830f39425e0e886e191be223a36ec6e10dba18c284ac18f01b6068a849c4e521233de43c9508f89b216c2846c5cd030541fe36c871692a7254c3c9494d92b62404275815720fd2146428894ca117192c7a490898c3e1d8a843c5170a6942163928762a107058404a50818fa2206a83fc077030d41f62678550a0f7058c0c35079810a05840c05077920a256c7f1507585ea3daa839c5e90a6541c6029906f8cae1322836c4c90ca614ca835c0d901be00ba483c06d120d41a63438cf4a0cf41143fa4fad9f5a1af2832c7771025418e29f80fd0e3141863b99002a0bf1a4431848ad92b62414456505d870e3dec1c7505b8b5e061a82cc15f030d415e24488ed0f761b543fe85970a7d4156033825a9f5320d47d450538b561562828c4750349413e2f387f4971f2e3c2be504d89ae3dd247fc8ff0fcd412e2f981590ee621444b187fca09314ec49287fca08f17242fd50458bce14d2821c2050f0a19e2820c04d012540fe3c18475103540f60318092a07720ac3dd902f8ede40ba81ac46f206940e60499037803e052a81ac7d1102940ce7a685ec991b1cc464650318dae2002817c6d50ff940b62968053099140ae24488e0a05311c47f450278a2a14b2812c77f06861cba811c5db0ff909fe13f84088b37166c47384eaa04317042fc501f8f761dbc3fe4401880217b280ec3f912763d0280dc04901254066012814aa02f011c29750158c963d24809c61f0ec10e9627683a50af5404635d871699e70f2467948ad8e661a04456500f8a2a17b24a0c16d128140362e5883f0bf1402e29f89251001217642e8934a01313345c4500782ca00ba802c76f20071eec3ff50018346064423d4fff8cf61eca7fcc5130aa11dae266853e8ecb1dac30b87649fef18ec79b4ff382ca04b27f7c673042d3fb635886ec9fd71f0c3ff400f801e002c1c44fe5906a3f927f4c1fd07692136101884c9fc73f8c3c94fe780b2196c0f64fe58f06245a7f1c59709c93e563e288129ed30dfc12483b29e970cfc1d64bab8dae11144014ba783fa0eb24aac51b0bd914c63dd853092a31dec3d9494f809201342c5494980d216c24a3c4c50f5125060b3802e926720945d3489d82d62272494c77317550ebe41283ae923706b4503490f83863da20e6c647039921e60e08878921b06dc7f6490b8c7e12f2424c2e71fc90c960138848837706ec19241e38372078a24ec1b9093924260da8f9483e706dc0f94907837e3d2a19dc1bb06750ce60dd8338867b06ec19e433783760cda0fbc1b703ed07ee0db81fa84db06e41364269837209a2137c1b904dd09ae0dc826a897312bc25c44bb895e12ea2bfc56d0afd072e0da81ca83a306d40e8457d8ada15f22bdc56d0af51ffe2f987fe833b17d40ce48018be620023fec5f30ff920162f988048a7f17c429f453b8be214ea29ec5f10a79073e0da81ce839306d40e44851921a2142474c90d11d100464a0801091af254446b487792a221da443c951110d21c64998870913324cc44c490192922402482c949128d240e4aa890291a3234448d48df91a2237a42fc90b10bd22fe49488be90f724a443d4611929e243c30845df9212177a481c9070bbd166e481859a920324042cd4851920a166a008c85100213f8633181f9836e07e22c4c5c30b113f7e0af81a4900717cc4014f418ee23d0204dc1c301353f360218fcc8f1706e43c54f83837e3e0a5a3c1c1168d32d632c8cb49f4f070c7d34f6f8ce63dba7b3c1c11ecd1bbe0e086ee83db06f40f641eb837a07aa264c4b109911cbe2b9872e825b15d409641e9837a07a20f2c1bd03c908560df8214842f06fc10b428383820a0a109c1bf042508460df8210841f06fc107458b8ade162a26cc4b309b10a2e0e0828a850b0704142428783820a1a64cc00b193133460078cd086b3070c1ac435b83860d6a1abc1c306ad0d4e0e1835286ab070c1aa4f3983863ce27eec16303113e1e2e48f86971b) (ReplayFast.packedGroup 6 0x31566208c550dfe31728f5c1d304b147a625985710b613f5e2e3813f1fad479e17182df1035479616c82d70769478e1a2812d82ba04b288bc59d0b52060a7d1c5a11f4501d60b080749d47070c0df83b28937125c245849b1d453bc67818ded0af23bc259bc427166d266e4cd899d005d26264c48985005d2e6634091168f3b1dbc5cc47958f2a164c3ce48ff8b6e23fa8f0c4730f06058c7f451df871e0e1c393835aa3bb05840438180a3b711ac7a250c9a19206a28ecc76f0f861b548244cb78b9232da8ebc42908462b428eac16b08e206a289ac59f0bf52cde2118429166d3d967b29134a1f31dbc87c50579042415a84cc5bf213146460df9190a2d710bc8b54fc18c963f028a6c23722992eae3b98baa82cb05940d14531904214c2679c5bf19e5246e0d8891a9eef209c7bb48238cae208a226c7bb0899452e032914aa1a716fc869505182d641420e6c1b50399242e01f890a875f17cc1d751d382be226a8e4c5c10b1547162e688e2a18b0e148624f778f8610a471a4e7582c64232728c6d50a76200271ac76f0ffd36f61c783870e4e1d824fac191237927ae0c881a293c7210c88745f59cea12c43158619074e17d43b087630b82278c2c545f5874e39d431380290c42008c0cc85f501d226944d4882b13d626640688dbd107a27d44d64c6d907a234a4fac6e90daa36e22fac5f513db12c425a8f7693d712c44f48733133927a62e087a893cf31b47288241047238d22fac3a70be922b6258862b0c32171c2c587a9028e1d8a2fad1c50bea186473a86271f0e1b3425888d30b9a207441e89ad0b1617ec2ad856713ce05fc4d2801b004601dc04a8323094e1084802895f132a26744f588ac8beb39d430c84b10c5627b441e85f50b821ea43b189e3828e47122fac12f0c3218847c386950036189c01685f5029a17342fd85670dd2279c4f189ad134a1a044f449e78c42189c37480290332008c07486190d2a279a4f7c7d70bd927b600d802d11a6443c0a649e793ea27dc4f689e50d0247224f1c9e113ce0ebc4f149eb8b6a16ec4f749e98052066401180e90bea47244f583af13d123fe39988fea3a305ec2d851cf85160a828e1c08f23853c7678d8eb90df23c728e6c6eb0ab1472e12881e8a3931b540688db0a38f11442544e759086234c8e24e5199fa39d410f8e50a38b06b44b451c3896212cc2e8850c87f70fec2f651c1a26e0a8a8dfc7cb0fe546de3c191b6a37b1f2c2f651a184a646828ddc5c50b1546e62e9857109661dec8dbc1630b6146d60b583b4a367074c19182629c5338a41af83651c6938a6714836f1db544ae0e9838891cb157466188e50e3523fe2f788ff0af9328e651912b236638c411d8c9aa36744ac70d51b183fa11941da48238b0e1322226c8230899417e346905ea35f199c3578630a28b02dc3599144a16f16fc85b8cf2a35b11fc0fe83b2a35719b4122864f03d2004c109448d816212328d4c1c30382102a8d3c6b90c6103c6078833ca34b019c048511f80a2447a8d1c61503d14686327919f80a207a28cec6a704d5466e3368210a333193c12a804b03d1462e127918aa32f217c446516d84ee09d48c8916d042946562828094a327116425351918c42082c017518f80ce018c1815169a2d22d0a8c6c44117ad462e336806704294626352826ca30f19cc108518580da083a8c1c0d1177d46060248094a2ff019c109517d80ce083a8bdc06722f319b410951778646129a586cb0d1632110c5b84b0d889211145865175863e129a8b9c7a50ec10b365d482cca2e3191438f873aa2df10d42178429166145b60118630a2d7111c21d8b38a2bf01748af516988722fa28b3c67304250b0e16180a704d9459602e81f8a2c7018c07542cd80c20b348af516180ce00ba5b2cb6516d21104585515f8cca07da8aec6c30c61456e05680e8a2b302dc3774b6f872a2dba8abc06301d145563398f82a2a700f40e451518d060c341e38ea6a29f174c3da514d846608e465f514b82f605ba8a4ccc519fa1be467d509b8d5219cc2a4909aa28f00f479b514585ea0a1a6edd1451bb60de4710514586ce0d946e051438db620028a0c76f104a1ff289fc72706ad377e6ef8de71c5e0dac76a4e258c3e1d147a44ddfa27e377c1ba8e24a27f0d841b18dc4a00b207c802513d8a02193402684c8a277048c05a802ea14b1f0c85251398b761a0483b5137850a0a2c05882aaa26b3bd475287091de544ce3408994a26307c42228e628f2f1dbc3cb512f863e12aa896d12b1c62383c1148c9aa25744ac10e8235195544ae66d821f1ccd44a626d8694a24f194c32b87f6a22f1a0c53d4ca3994608cc113823f1921328e88b82390442328a88bd117192544961c79123824a0d6a890c013003e053288fc65503d144762b385f8a23742ac34b51198d660a1288bc22d1c0d2c6e58d85a111c544560128152a2271ea40a95111809e054a483c673120d443e2e085fca21b19a43c34feb8ede3faa06dc0e101b600ba885c05500b2162a884c6210c4e1bb2883c61b003218b40a587630fd5176e30a86ec8a77176c29d5101835217a42d68558a1ff170487f87271e7244027b3cf67080d44162e090fd8f5243f43f551039e8e1fca880c7630cae162a87fc7eb0f52049487ec057029543ee1008678a1f3207c3dd87978f2e24ec3fe50f783ce)) (q (ReplayFast.packedGroup 6 0x1c9c1aa418b8316056c21c819ca47b0e1491e41418282499276ec01501d51e6639987989c6f38dc715836f1db938de1af83651c6d4c163bd91b08a7b23b4244853ca607116c2545301907a443a97fc1f105a94bf62a8855509aa039a97dc76923761d8a15cc061057207da113ce151c62089c704508f83ce423a97cc7c5106a1fc297bc1230295408e2b785730ed11ffe21990b08bbb057c80086348bb31dc41e38b928a7b14fc29e8597204503be07787ff12be258c48082b50bb20672077c5dd0bae03bc0ce463582be06a2162c6a7058a09aa019c0330c6a4bd627084b8a5e7029c13452f186a60d5400f861f042d37066f5837b1b814bbe0d98a8e8d6f1adc14352ed875a4bae1d8878525d5429e853838aa5d7061c25380670496084a974c83d09514b9e0a39264a5cb4124964c5d512992fa60b1877b1d452cee36a8be8928f008401380e68ea71d4c2e28946966f2cec59b522d83264b228eec5d123b905960c68164a2db1adc916494d8b762532883c1bf22d9418e2b09062a0ef00ac88350538b7641da1d2c5b50749112e94b844a9033414c40c46b98a2a1ae2665c7e319953c261c08f078e4e1da25e3c0d1019e2f1a782cf091e0e1bcc78252e388620c3c06782d4a5c30934195508188da420296fc6590ed14b763bc87b4a5b701fc3428d00a453417c1314b7b80fa2dea1a6c34d245136262698ff89a37346c0848d88a5b315d42b983569ca3200c2cb8e50a5af1eec40052d5878a24a23f5c5c50fd533ae0798ceaa5a710f45eb529ba5361d2c318875b253521d62b88874a14f429c1c352d18ce21bb2967c6190c561d9a966c0851f1d4b2e2b98766a5930d2c09651f1838647c2963c6cb0fe94b1629b85330b0e413a961c5750ae60d6a960c6d91d794afe263858aa56b07d44258588922b080412d48d791ae2452808c5130aca4ad429986cf202116662cc853ea57b0c6403f8cc4a5770c643418d8aa5731ccc3c952b780fe13aa95ac5130aca41f245cc6311ebe22e2959ccf11c8e087c737495392a615f2057c5a902c202ba958c275054d4abe1868932a55b1f0c4ac427f83b209fc01752ab8d0633d2954c6d515c54a9e00c802b029523d692888f4a54b171c83c858b098e00ba0e5c64103953d2616487efa4be3d243f7482380ae208a951c55b1f012ece1e183db140510b62168bb2a543167c2a9505b8b42416a7b4c2611ed2096294fc16308f94a76213843515bd25663b78958a537409435f87f4a3c704f48f14b3b886a2cea940c33f25014a6646785a1122d0c5e34183170e314a5e0e181c108054a563ae87f4a52713947bc88c49727056c2218b92a5231b6442e528f809e0532428c5bf07921dc4428528d83a609cc1514a2592be24143c942f7a00a0bdc5124ffb80de3fea945c063005d41a62dd9068a5131a0450451e38326478a836d06d0a5d4a1e045814302fd468e02880b10526468c14351ada35a0ec25d9c43117654a1631d81d0a507191c0e8528188ca436a93fc06d01cd49f60fe878308e60ed2512c5ef144949ee42388d2a26b159c89a8ff8a4f3159c2fd52778ace49d62e685faa4e713144f442818a2a0a0435c485d8e32217429f45398b1614e43f552718a9e16c290ec68124394636223918ca4df1a0c3408b749fa71e147e944698f0611a4840457b8b7615ea936c75b0e9618c27f1cb9105a523f62e485690bf115ee2bd88fd1eb2239c4a28fe2a4d71a0c3ca526992b61392933c68119e549962e087eaa4c71e0c239881aa4c319ec12f525f8c921a5292ec38f0ca236f292dc61b0c5a1d8a92cc051240942263099088a4af0de471b525583ce0852929c6210c561e1c8f452518c36188c34a524f8c32188434a524da1821a528e6c6210966189c25a91cca497186c3118696a493186c31181bf037a1a5412d4b8f8b6e2e3a923c2eb04b549161da83ad0efe0d62921c07f143d4906341876f0f8611044ac511b8592446a91fc6150c3a1a5a91ec05503d548ee282869a968f0bc45a3523983a60e3a892d125071148de09283589c6b1dbc91b8e34811341540448262a46f1a0c281521f8d02487a91ac7230ec6184c3c35233841e084403881e6a4633bb40cd8d96a45f1be477b522d817a0a2a915c1bd03820a82349c2630d262db2914c1c306960832913c8370fe548960e982a0a44720dc9004edf86ce3b7a910c3671d312db613182590cda3d2251fca3f07ba0f245b651f7907a47da90fc313126548763418b7aa43724ec4624f0183a642e2512c5b714493bd67548f010e063bd290cc5430bd9485e32a81eaa42b0c8c2565193863e464a909c7e31e5928fe50f83c7147d484630a86250ec5421639287d70c2a42125b8c7710ede2dc2907c6150c4a1d828cfc6590532467a0b3c3ad076a059c1ac4ef99d523be437f8f00a41b0e8c1d085b0a4171c9c8f941739bda05cc67145df8d5a0a121bbc3770bbd482613c8408a40f081413052058cb207aa901c6510ec148063e287f2a3ff0a8c3e49136a3fb09cc1805055a0aa098a8fdc1dd055547e68d981d320ab415404951f788ae12a28fac067012947ce32c8762a1d3185487451f1837a0e1a8b7c46116352f6e4a78180967710b42138bda966f45bc59b8b3aa3df17242b483f2997332e43cd4fe588e63f9248bc835122d47b62fd859f0aad3a1674283f11db1) (q (ReplayFast.packedGroup 6 0x10cc58e82b305622a5a15ec84308b64322158c76f07b6486c9af4283950e1b5c3fc87ef163a0d24159828303662a3c421845b0bfe47bc7878e97087e0ac415e8b9d1da239e4340884f1e613a0e21992ac8a47123c0ac83310a451fae99f834b26851f060a387ea8f7f1efc3e08fac9ca3122447686d50ac23942733c15f011e06225d1c73125cd2c860728fce963b3e1c54847ef963a1fbc4128a9a963b124c54b4a2d82d61dec81447ef89261fbc5168ba3151d28b68678493163a2c847cd85cd035a28b258ed38d0fdf1fbc9ce8a8f274645bc54390cf16361f1440e8e83163a17f42d08f9522321fcc354856701da1bb43398e66963b20747ea939d151e47148678493163a4e9e0d689fca74b4c0454741eda21607b23f7c493103a1f141648fd50fdd3a0e249939d151e47145ae8e8313f94e8e40e85fe9d072a5c1e48a8a963b2c843408b1c9ccf399c6cb82bf1d054e860d989fca73b124c9ce539f837e06f412d539d90622a5a847cf8d211d15f62f7857ca62f1c9c98b539b82c2061a9ccc45922fd4b560ac92d4a073012481c4639807218e29cbc5c50f690b1e66f8cb3058e31fa119ce67046639722bec5b50af94e5617c9186916f22dc15a818aa72708448c387811f294e461089185041e18840098f5ca71f00a4016819710e94e364158a98974720bc4188ba2a5fb2074469419f833e02d497e80eca2cf0b8c8b3538b87d60d6a9c4c5c70f5124de7c5893683770e4c0dd48b5849a22d2430c8df10c2020a8e5c04b23954e1e3128768a1bb1a2486e8082a70b136c0495383a0d63d3a8d8c16323614e0618e82a0a4ff0b8493f46e18dc207329bfc4cd11ed4df682885eb207d4dee80385b0a6f31e0c1da5377899a402e2af853e91ef1b6c80548a9915223da9bac8890b293f2e399876f1f95315e37c870918ad31163f18c448597173416550d988d60a22812c7c72049100636591be87ff0ffc2004819a1b220623f5c7570fd514be2b3852ea6e7210c2ff5371811606129b7c4030812064c89f536da1821a629b5c15d0a994bee21f86db0f862012833c6cb20cd47be2a4840496e747bc2024b0f961e10f421f8b18961f2c3c2248b72a47b196491e840307021c9c7e492fa9907057c64153698cb248f29b3c37f01354d960e181bf07594bd653b8a8514e211242228a55069229d231cc63925e9371e0c887d108de1022003c00d000e0e5419d8d518c1207e20fbc6650d4e0b040fb4d259a4a392414c8d509a4b0a7414d8d248c0f3e2c7e18dc70c0e24329b1d3631c1a08b49595363838a08e495953619b6236a42708c889e33342c79884e11e314d7e413876f10054d7623b80e51036179c2f585590b5a06aa9adc08f1eb54bfe18592fea6b3057409e854c92af1a0c4ab53578ac21e729aac021004e03aa9a9c6a50146030c46d826ca6a315cc1ac534f8d36095c0bf534d82c60ed40c381832303019c8c052919ef22e7a69bc15f03452cc60699290964b34dc0838cc8885b10b49a68b31084a2c929a6c42308562c9a9a5c0fb01ea319a9a4cd35020e3312968c161129110b6213842c89eb13d403484d8a4af31f40838d1488732ef4594843917691ac62d886b125a102be0ae80aea433067c90c47af8ac61a0475c46978d321a5c3bd87aea427484c7995097808a425c25c511b8f8a446a6e0cdc106fa495a710c37b1c414d1e1b48e369e73049479c845106b12c6e22b8b1aa41300bc0ec9208a2cb11743c185b10bc6205241cc83911a5235e01a863709c215e425d88d70d112ea601b916517523cda789c641228d39067898e490c7e3902789c6470c823c4a9a2c15f13d54d0e3bd83b0a683114419f84031e960b5c253533f89423f7499ec04902a54cee3b487b2a6730f2446252278f8a1b2c913533788be129a986d30d03514cd604c8c8ea6673e1c26450318f7640c2996c19126594cc60e9905f04b54cbe8078630a65b11ac7ab52ad8622430a641c5cd107720ec31a48a38b9a05ac3c1847520a218d413385e50bf616c42a38c82889f1dec227421380e6084a3d8c7f101ba1ec43348f4c90af215c45152438c920372306c7bb10421ff2135c0c5018e00ba134c43f255903c6134826b00060034301860d01e207428d3c80d05fa10125bdc5710ae617842f191a6948f291c03d8b7a948f490c523532b8c9a1322161c6a50585137e26f84b889e713cc34d53298aee1d9a993c0a3264b1a9413750018cda02e410a80710b610b3616681ce9c5740042404de19c560de41bd83651bc138ae992836706fa38aa992cdbf06d23722991c64103a222147e186a512190e36391872b07194c8631d81cea63f08740e741f783ee001c13650cd88be433298ec463163514f624488ed0daa14f40cd8e50a637018c40b50838306420c0bf5319823e04d2730c21f0462398298bc3831e71442600f802501d5241e17d89070ce603b488484050dda071c30a8852a62b1bfc3848f34a627048c0cb445388a645d2988c6d50a794c3e0de81bf04b1485e15187f50de21f24145513b816e0a2a42dc26304b6019c10b41e5a42e0a9c0f2483ba27606923bbc15f10761ddc42d530d8ba644ee0c3818300c6012489d530b80964c2632781ea850702dc1414f218aea15bc0a94ec19e423b2437e8ec09e431c0c37f8f20a60f057c031818697b7171c0a28bda833b) (ReplayFast.packedGroup 6 0x20bc2199030904f0c7494647978dce4d722fac5d320b116ce0e9905c87b716cc4c881b107b517c62d08f948b6717d41edc797131a25dc1a4899910a225dc2d985a303222fcc1ed90cf21c6032c4d48f870bfa20744d689950daa24021edc99110a2324c1ed897703222fcc41385f1090a1e2442384b1003618ac0168619221e05344ce87611de1209e4bb87d110e917c6416882713ed16ce4bb88dd0b650f6e1ed83c312d916ce4bb819117e6324c428878924a616cc2e085f111363d144b789db1386275c4ef842116cd2406266901f12c223cc80545f190a21e244bb92530b8217242d9819117e6324c4cc91db1e8a10842f8882d120227144b689c907b63f2a480c421135a0f0c416801b005a00a40118fcb133517c62f8897313e2271c4df8be513ca27dc2b681590db61334480895f26bd324e4bb88510f12057c7bb903b0b9a324a81dc977172a3dde3cb898c9c0b23c44af853a99270d2492948038db610cc4014c5b8ff62f0e2d788dc90a321444bb81b117852fce25a857123792f2e36a8829100521465e18797131a21448f44bc99ca233b25e1cbf313492eee11e8237192527ce36a87730ff927863428cc29363064487149af8db611146d148518052008c9a290d901d51e5e5e489a510a21e5c1f5882b104a26a45dd89ac8f2f21445e48999003600b401480230f2e26bc4b485bf13364ae498089a9096227a439885c1135a1dbc81d895f120a17ec3c9856b226526be8e288ad13e226bc4f986d52076257c4b0895b11e624c47c38ba313c126be86789ae8f2f26c44b485770c562f2430c8bcb0fb21d8439987bd003600b44d8814d0b6e21444cc8c5b178620f44d686d502ea1e5a62dc733075e381441e89ac979726c44288bc91352210c5e1c9690036008c7ea924f132a44cc90d49b190a247144cc8bc3136227dc5e586d5205e257c4b0895b11e624c47c38ba313c926c68e290cf0bea26c25e1c85118da26b41d7812f0bea42340af897697774c7488c4851977621444c88999082226a48f48561063620c467b89ad0852394436a892b12ae1c644bd867b23852eee5e489a4931320a45dd4851979226444cc8f7725322f0c4d28831249e0fac2f8801b005a00a401187c5106a4e3c0e38995226625a44c484cd18b6056442852b98962006c01691c913d24ab63ae814aa533104467b89a89eef2f244d2899113323ddc4d6521b812601f46804f779eee258449888f312be256c36a8831174626528f4c1b312d144be39989d6a2331f149c74ba38ac216ec34084cd174543be17d80ea9e130fc47504e6d88c244ba71bce6d072a3bba710ce371c420dcc71b49af8bea26ba5e4cbc917e70e9c4c84bcb8f861ef44fb4bc985662f0e20889a8977710a4400c7c30daa20025dbc77b176d2ee62e3858a90eb064443a4bb78b9647a25d7c255261528ee2f185b0946f2fcc36c8bc2946319647844841908212b250dca1b08be3e1c5524a1b88be118c5578a1b08be20844128bcb14360acc22f88251555286e51b90ef08b6117c2108a1b14622eec51d83a7177128ee802876f1276418a518c5630b6a136c15991c510862ee451885ff1fd61a0403e895f120a256c6618567176d286e8778f3d12be24143b98a1b26722eba51cc5670bfd286e8778f3d12be256c4828a370b6a117c88c8a390d0241a450d91c50b9a416403b8563198649e45e44a1b9476286c4219215150d28e690d8a39056628ea90dd1c517970e9c5e55119a1de3cf44af89050ee628dc8318baf88be2eba831c5b50d024ae25d7c3a715552e8e8318cc2946f28dc22f8aa8946f117c2318aaf221e20742e088e307ca43bc22d845f08421f0c51b8bbb17961dcc79e85bb0d02257c4ac8905077a0f243c98baf174628ea51bd0ef0f860f9422d845f084228dc22f8aaa946f443c40e8f810ab6170480285bb0ede1a044af8959120a256c3c9873113d212dc27284ed099a01dc82c8a3700fa28c251bc3c90ace28da877c45508be2a825e2c15300263b725b3c81f07923f2a51aca35143601f45b34a3580f601fc51a4b59828e2d625dbcbb724ce2f12864c81f1f9524460db8665122142ce87781eaa05317340c3430d861a397a7f2c2592166098a7e7c2171efd3d261a4843f151939e621d87730a463cf25cdc8e30b46226a4bfc46f2531166e340895885072a644bf82830b360acc41a8e7915362c744218a8f0fde10bc54b83c30b761a045cd8959268a1f0c5464b9b963a16ec3f7831b0d022e749ab8959150e1f0c86c80e5173539e64218ba5a7422a3a2cdca9912fe0a0c1598e79151e17fc2ad88e30b66443c58e90cf174a234c2b38a9713fa2a54549815900fa15b4340859a9cf3234c9d04ba58ee61dc45d2428385062a2a4bfca9912fe471454781b114ad25fe9d38a5685072a64141897f1cf22a6c5ae8835151e1e2454387ef06222c7426d86811e920ca47644f498f8a3d224bfcfe515350a0e54c897f05053cfe41f85cb1e7d14ee266855d0daa14ec8a0497f92fe3f3c0d98a8f204b210c9814fcf857a25fe4bf89fc9f5b08747534f0f8e9640924bfd1c5151e06c44bf897d14ae3a0e2388c8285072a641418f0f13fa2a1c8e28a8f0b9a2c742fd855b1d053c3e54c8e7985662a5a5cec5631d050a0e54c8283057b06b452b42b181a64dfa141ca870fde1b5c14182bd151e)))) (q (q (ReplayFast.packedGroup 6 0x308446e85a50bc215644278c31046e0cd41258c010c221b46194829d112d184660085e50bc617842d4859d094a061c4b7817914310cd62f285e30b4e461419584a50a22206c58c41b5946623743088791180208d43688791180208d451986110da61b3c46e80071842178c2d3881b094a06d4618919b207e2c2c36c8b14836b1e446008235006e28cc46e836f036a18ec9908885092e0cd23c8ca330c221b4c36788dd000e30842f185a722fe45f43368c31046e1b4440d903f094a125c58846d38d9e23740038c210bc6169c2ce8c3910261b4c8bf866d18621ed411b879117091b4e36785e30b4e204c46e8c01046a1b465c086d916d118460038c21049a30c430886618df630e2308c00718420934618821906de092c60080372642221431d8a330d9e23740da85e50bc617842d385a90b3a061c24b8179066a129440d896f14310cd633086cf0bc615cc2ba85a7146e206c3698bbf13722ca4368861108ea371c5da835b066a2ef2369c6cf0b4e178c40d85730aea1b4c36c89d5167e184423a8dc717ba0d6c5f38335866a309a54cc17907bd28ce54c88dd000e30842d4859d0656125c1258c01030e05e436b8a32963f20742ce85fc95332a64615859d094a17f254cc6cf11ba17942f185a9084210240d28a99087e2c7c36a8b2a963f23740038c210bc216942ac884f186208dc5858323150d2a6636b8b2691bb001c61082df05c230ac60a819b000e30842f282df11ba0c7c2d482e1035616942f082e30ab22c7c46e831f0b52001c61082e10bca0b7c0d585a70bc6479c591800718420b8c36a8c3491bb001c61082df1856121c2f285e30b520b840d58c150b4a17841718559186a169c8f3819b167e1b545a148d19856121c2d385a9184e0ec41f6839317ad225e0838c10912730dc2d3859d18621ecc3c78a808e23043460844e38a96040460a441989c2138c6168527185d0ce60038c210dfe03f461a82fb18290b362708b7c806303ec60a40098bc214d2003c36f0ade001c32386410c7630b46198c310a5644f41cb8c10800f00c4446885f1116232445f821d038a15cc2ba85a90b3a0ce46168045000e30443888391072a309c0e1835b06ae0fac004854b180201740c3849702f2020c1f484e10f1230c42b7857508321f64947905c801308740188339185a011460a82cd186a002438883911126040461248938b5216742fe82e7094a2034715488782263002388c007182200c444588bf043a15bc2ba84970e220f7c60c8171251d001e0188339185a01144468fb3111622fc44288ab1f1608741cb8007184e221c1c8856f092e1c441ef8c1902e201247784887843a00c44428f8b115622347d98339185a01144458007184e23242b9857506b60fac24b84168e23125c46e44918ade15d4024838302a5001e00380c28673223c468821d038a0ce46088491072e15cc2b7913d1862198c4438c2f1126136c34487110e0e1e243c78c39186630dc3f69202912717842b7906c910f178c2b784fb20de149461b8c3305521fd4300c7e3153112460268397820e300219cc88d10be08742b780530a4e30bc19c8c31227a4cac60084db006e01740bc8082867314ac3838c3280631674018931f008a00f46168c110a4e17ea018c21d072d002610e81ef0b4e16a41da83390012224c4438031072f191c3208c2d186614ac8a98c108063002444b88bf1126221c2d385a903de0ed419c8c2b072e08742b78575263e00c40208c1909220f7c0b8814c8013169c2d481ef076a0ce46158397043a15bc00488ab110a407c7f081f91862180498f8045006e30b489e8c00a03f08742b7800100ba4c7c9908c010c8e3546618913d18590ce61ae836125b2309a004cc2b072e169c2d481ef076a08742f285e30ae615d41b7840906b6309c1f68337067200246a8454b808e15c42ba80ad2515067e2a8819f0a95402e30986150dd53ec6011802901cd152e2d2854b0bd93eb60b183b29c434d1c7104dc98c961d9a6e0cdc106e20dbc1b98dc89eef180c13741378d4e0b04051915f026e09b21fdc3fd07f52666125899891831dfc4604ef1824a053272fce5f1d8a1c147654e5f8dea1bec76149bb832242724b5c3db1cbe159c2ff85fb107a17344dd81b312d5397e1ed84b3096a189c31086eb0ace1542707c31b062626ea1f1c3e303a138261f0841907224e2a703c0ad0a9201b48774439885a10e2649c03b0271241e0df89068f3316dc3cc499d808a26725f9c825205d2f960b1937889bf18fc26f436d86da45c25b3c64111a91ffe41487fe93ef1c4c98a49c58c8e2712484c379121127c640f901e93db47341ed49e58532468235bc29f223d02f605e86b693bf27b41ed4693a4521a4a4ebc32323f108369b2820c8f3b20943ce49538b6e254a044c0130111272641291d8862f20c418b49c7886a46324e2c04509791ff63fe8925924a4dda4e1c0711f1926fe336824f2732462a4d6c7790cda453a434c0a311be21a4061499d8c8e43940e6499980ce459a4cac47b1436120a17dc2fb22a925de48e89211f863e5c8c4800303a108ce718822d1c11089e1198977044e088c1158e1a84672654119822f046e397a4cace091c0e08f47074977843608847d6497399c6337437a8cde92df17b42d481a492db18549c3490185ea456246ec17507bd21d630b8fb090a3) (ReplayFast.packedGroup 6 0x5d461441f9866a086460c8c27023e30a4242805b06ba0c9c610839507be22ec45e8f8b115621dc19d93190c1200040fc4327866a06d40038c1b0b5216741238249180206141938c310832282219acc19185200d41c5911702ea27ec5088841066a0f1c50743359832309c242805b06ba001c60d81b50716107c465887d0d6e30cc08f833511560cec3028fd88717016c0038c1b071606d435b8c33006a30942b9856f0fb21f848538c390f4a07a219ac0071836016c1c581b50d6e30cc614848506ba00d461285730ade22ec461841f0fb21f848538c390f121e9419a83e0872f309c6148035184a169c2d48c210766088c5b74393984e30a42d385a918560ec41c983ed17b10db601a8c25000e306c8cc8a6f066b08f461842cd9862308461480071836169c2d4859d070a0dfc61b87b3184e0ecc3c78395172d079624a8c28836f30a46138035184a169c2d48c210766088c1ca8b6a836b00d40da405b800e306c2b785750b52167402d81b70ade15d4025815280b715d42b985e30bca016c20583570812114401a8c251852125460c8371156905de2d4859d030d016e2b9857506b2016c1668c29184e00d40038c1b0b4e16a41af83b302ee3004025824703c90b360038c1b0b4e16a402883b3066a0924984405b80b6304401a8c25059a221a19ac035184a001c60d90bb03d230ca193c5a50b3a1434293850e859b00d46128007183642ec6198baf03d31c24618405b8ae615d41ac8c27006a001c60d80c100b6300402581e5048e3084614839506be2ac202dc5730aea0d64613805b02ef01dc0038c1b0b52167461481e9183206140bb8a0083d315bc2ba85a90b3a06de02a818702a1016e1af8c28806b001c60d80350532304402d8396806b016c6008007183616a42ce8035218a3064614818502ee27f201ac05b000e306c2f1856f0b4a169c2ce8c37006a024410c824504a630846148c310f6618dc3c781b710b2143c2928326836f30c43318c0100ba001c60d85a50b3a30b4286803909c21a2448989191f16217c0fc808307760e545e6837f184d02460038c1b00aa30dc60085a50b4e16747d081e9185a30a43278c310f6614343c78241059900d6614805b1802306401a8007183615bc2d4859d02ee06140488219048a094c6108c3100ba198c31b878f11ae30b442c84db21b9024602d8c0102ee001c60d85e30bc215bc2d285a71f4230b42bc8a1f045209046108c312356213c17191e7186a156452886d51495016e02d8063000e306c02582510122445c0038c1b0096016c0318251012a06f42a58c1118524da461b81b7053630cc1b987e3092e3c8431e841f06fe231c0878c2710ce30bc38f8505066a1cea0dbc0071836094402d81bd0a9617848e58fa10caa14d202dc007183609442f1805b26d230dc0db91cb0caa0c9e3fa8601186506de0038c1b0bc215bc14c829b06da002202dcc151852001c60d804b04a206f42f285e10ae215d42d385a918320fa414c829b182202fc04f803b005e016c0338c21036e0fcc90283810766309c1ca811f130e004419343f39866178c2b78c370fea1f8c5418b01045615e46a843e9983230a40038c1b009609442b785a70b3a472c8cc8fa10cb230c46168c370f6615e43c78b830456308488b91a486db216427d85328573198c15c433989b60262019c66706d9001e0038c28806310445464007800e3084018833900650db62b985710c92427a19ccc25037e073c60a8113021a30042a58c10839f03dc07e810518223004617804700ce093c8ca4033806230940038c21037e00cc60084e3006206d63888c24806730c40188c25038a01dc131833880630dbc0038c21037e15cc2b881b5186a19cc4cc8c01006e08d4330848500621aa431886330c9219440e78c31186e222c3c788bf02f20fa2018c661090a001c61081b5186a26646008235006e23741b781c9111622fc018824d0c22466a018c007184206d461a8999180200dc11a866106de072444b888b10aa232445f8c33090a12642b98575186200c46168033186e1e3c3f1836d1c12309a019c56f0b3a014c29383f320dd00c60038c21036a30d44cc8c01006e0dbc11a81c9111a3cec619803309be30446178e070061198624b8007184206d461a8999180219cc0df85730ae216942d3859d0cc21aa431886490ca2194c6188c370f6630b4286878f09c22fb2330c8dd038a2a3c1548007184206d461a8999180208d49708c31006e0dbc0e4888d1e7630cc3838c2f0c72149c6164499800e30840da8c350ce623743308c3909321b4c3f786d10b4a16a42ce8323230e459420246d38d521bb2368cc390bc630cc3f987e117822fc40698907182919860038c21036a30d44cc8c01046a00dc46e836f0bca178c2b98575080a20346158409090e072444588bf107a23441ad861187222a6219ac78f186106d646e81b5065606d446e80071842092c1268c0118621bcc3688c32836b0cd40da81990d9e23741b78007184217942f185a7094a30ac40d8409033630544278c31046e18441258c0124fe02b444b46118332169c2d49185161e0e441d88b6908822d8219acb1f187106d63678007184217842d281b50ab2213c6188661000e30842d285e10d9e06d42ac884f186208dc51988dd0bc6169c19a824b18021bcc6198611103612943684611800e)) (q (ReplayFast.packedGroup 6 0x41ac7ae48978b8e225a45ed245076a04947d148bb887e430a44bcfe703da1ea2449c44915410dd600a911486c30d841ba8ddc86c30d841b18dc2910f2094560487f8612045c07e8d1a90ef184c80946e38dc61e0484045ff8cda45fc2ff485588ba2f922f8c5f10bf921060c1815d23bd1e3e03e8b128e83428c0b18f4b067e4baa2ffc1631fba3d6c34d44e38f0605ac1da937d05f606a2231c14702fd0f260f3917e82f3138c231831f064605e41e485cd20b2057c84688d30bf6129431a852310aa4d521e4d0cf06120f2421084a50bfe0e9c54045ff94e23f542ff855b150a2e6449943c9a19e12a440e884510862a0454189fb150a16fc53887bb14ea0f2422286d712b23bbc5cc8cb7080905e622d930326ca210c2918a8314e2116c1d38a81260620740b581a90692433c53b87411f0247bc3c789fb08b64d94542897b0dae10fc6f78eef029205e444e8ce88f1f04bc932873113f616fc0ba8a850dae43e23a0c74113f616fc0ba8a8514fe10fc7e54741950a0ebc53f452399061734011801b07b6416429185fa89c70c7c191830909c6219c39d85cd10ee12a44228a810f1e21043a0487788421e3a433c45d25d1138e18f832309c60c240f2878f8e7629c42e68a851f0e0e9c2fd8a7b0f1e2a02271c323107a219a231c32309c61294231886791a61cea42fc5eb21bd118e27184a511a6118a42ac049100b018c291c5690129118e2718455064629dc19184e308b6118c42a8a1b084227ec53a8a850ee61b5c3e18523100921561918a7289c70c8c2718a728d8b24ac38b44e38d8a12a418f83230612138c39d85cd108a47dc540884187d629c497a8a851f0e17ec3c78a7a89c71b1418f90e7051206441a4889b0b4605a44208855051a138c6e04855880643542044841869243ac873913f080649e430247cf8f964b1a3e6c5e90326163c29a479180aa48dc30b81ea8d8b0c8c53984a90646210c362478f8ab6430a3a0cb0f16c91cee3a0873b14291d060d689fa83cb2c340f28b628e7706b452a45c5868e1cba11dc5c50f5108c611882350476386a118cea7046238c238fc0d311ed1c462fd85ff0b96211a368c15f261a3f7a362ca83082629da35bd10917891a9e2e690588d3324ec4f846898b96211488e46638d02158c38c46618c7e12e432ac8d90d7910e60af89eb13ea145c98380ea850f2af42078ada850b053c7788388817b0a1c05e8285032a17b2216c42d0872195421b8443167119569698b328c8729d41ec8acc8c6f1b1429a461188de26ea304c381240912e631f803f0971181605b80ea8c0318ec11c8f368af327fc36c8a0a8ae31a9c160826c8ab31d0c39745398c9a3db42d886950a1b171426444fb84920bea271d0fd029d137e3e687cf0f1a43c220ccdc1246e38821f9c1bf03820c021f4c013206d0ec610283b48677005480c4167867620f4469816714020ec43e8841314090cee19d8ab507d20ec20b3c73f07620cec3e687c50fa20fcc5598ab5157a20f48678a5b09be1e0c22e841907ba059c53981fd153a10f4887876515761ccc788441986760fcc55a883d07621f1498084191579137e1f9833b156a20f455e83b10f8a2ac41e4930108332aec399876510563c0a1f9c3f3219e1f1420c876502e2053c24c81ad07be299a24cc1ad14d1106698083f387620cec1f4c7d107c3104c56943df87aa04cc39b8dea87631f141d88a1106762ba486783bb835a29aa1d8c8d30f8a0cec41e8ae8872f193432587a886eb0dd47114393802e025219dc33b07261f1455f43938fa20cec193438b8362296a1b6c5c10a710cee20a87d10f8a0cd62078adc864f104455942cd8aea4d4215cc5670a2640b47e8423d891210bc83042238362085c86c8a56842f00c414141f988ca113a0f4c5a70b520ec20f2cb69088e2c2a0dbc5730ade06da0e7c5730ade45ca0dbc7ed0ec106d692e87ed071d04ee5458a9b088e295a048c25b044e29ba021c39f0085016e32281d0808719cc17c8216806b136c34c4007800e306c2b785750b5216740da8051008604ec0da8091000e306c02d80431852074c01a8c25092a178c1c2829f0fea30dc61987e3039e0dfc1cb85e508160e4c4df8c31047a224a048c0071836010c0da80510ade15d42d4859d012204ee0c3814c812302440038c1b00b6010c8cc8247059902460038c1b00b6010c614838506da0242021c035184a079402180071836016c09d81d3151d04ee09d87d90086001c60d81b500b600d461285730ade1adc61987e30fc22a3c61b8c3903be1d8461487a5186208f453c413b808606d402d8035184a001c60d81bd0bc604ec6198c29092a2a3c0e981df039e1fd43f98381036e07a47e0866d16f5073e01a8c25000e306c0de8b79047a088c11d8c31184230042a581cf182904ee0038c1b008606d414f8035184a30a424a8a8e808730640038c1b036a016c2b785a90b3a30a40fc8381186e010c193813b185a15e43218335053e1adc15c818514550ae610c81b500b60d7401a8c25000e306c0de854b2332091c60a8c3118421e3c15c89370e810cd660c80071836016c0fc8381186e010c193813b185a15e42f1856f0fea445c527413b836a00d4612852b0a4e30cc3878c2e808730dc6148175036a1f8c619852b185a15e4021805b06ba04ec43f88df1f9907e660c81f9064f) (q (ReplayFast.packedGroup 6 0x29ac0d68a10985f49e41ed4c2d93d214947c046b58d6a1f5a615c5c124f12d060239054844b08947084b3d96822cfc2ea8b3c98530fec1534c2782c61734229845125d930962248a0c97cf3814340926896eb01f403d8b7497531b5c36a8bbe96772cec5f3494d9ebe2ea2494c95f111224a249bc55d0b7a1dcc36a84cd126d17ce22884a68b2b0c7c99b453b878e1652275c6810b76158c3b789c91c0a133429d895b01fa13aa2eac76f0daa17cc26685d48be71dbc2f986811c0a13344a64c1b8d02254a4ddc45f219a039488046d188b64d9436843b18f0a0ec249dc77107861e6a300c76f216224ec9554083806e020c8cb860092b3057c2388fe90b422c9c9b2834113751a1e3438958937726ec60d4c2187b225621a0c13d06823fca60dd2cd270526ee0a189ba982b005460a42b9a0160ae25e5c42f179530662ae853b8d0214ea4ccc6351332320a60ac51720d930462b086810a9d14ee36a8719125623b4244853a98030c443ff86d71fc52f167a68bc4975325942044a2b843e2ea23eac56114550a063ea8280902319bc40849878ef6261a193c335064d138e23a84e297ff16dc864440d8fa210322f8c8350be11e461bf87908c0300dc30045c58fa617122acc7750ab106de32881b6839f192c0e74bfd8702482a572c69915c92ede2e38bb694470ba45114693a61e1a4a5fdc82526ad09fe94b827e81df17cc0774bf99056418a5f8c1bf27212fb603b936297cb3e1c93c908e91731e148264195832a145c45c44df88ee137a5e3cbc7165e034c5a54be386361b123afc75f24e52f862f6851913d12f761cb86948293052495f4bd9827e48b25ebc33f1f3d26ee0b184711375245e36d89168dbf214c40d44df89be1b7a5e2cf4725292f0641f910e977b44ac96381c31e992ede0a292be976b100c86b840883db1ae459581ec88e711cc93193650f192e6e3c69080972f057c5db8be91d052c3e36d8b0e8ea715bc3a98b859ebe4cba5c1c77911063d7c8074b7d805e04fc0964b798d86473a44ac48524f503860af889502be03825b7c07f0009038659381d320b203843658085102e18141544b6382be42540708b63005d2dae61d92331cb92d96623923322612256042889496c72a649684b618ef646c2362c5610daa39443624b5183a644ac6468386969f159c7fc4b4d863a48920fcc16303f1084e2d881e704252d260e9827327012d167ff871a967306442358f54966340ac6614b2d840a096a595c6c922b92c9e0a1937096471e0c23a91b4963f11dc3cb90e707b622fa3cbc4770f2e03942d781a8962b3e54360877c962311bc7a8440d88de06442064b0f81a64bfa586c51d0bd9237615188dd054d2b661519259054d294630f8a508f1b1b9c1ed878c9577214c83246dd8dba03b2554cf9916cd2a662f281a294a3189437640e1a12a03840174a4f8b3a2d7a526c6d9122f034c9bb459583e216549554781832220d423789171ea216842d38781223a3fb2525c0e51ea528fe2b18e0512b628662df807d2011153e2668a2a838f11d40b587830ad641449be81a90bca17ac2a781c70bee16c2506c683255d06d60da82a28da346e436849bf8b7e0f7471a49258c4618a437646998d3220744698699074e24945808aff104a2c0c98e8a18924b1a641d3882b15fd23de97d88bb8db6034c4924699917647dc7c389bf0d3217348e291d30bf629345a88b45169e158c2b386810be61dbc3dd88f716911a664df88bb0d322e6c5334699937e3e1c45d91f7149a292c5658be3141a2c045818aef267228fc34c4a4d9f0e0e9c8fb8bfd17fe2d345fc87bb0692226c4d88be10b46032c3b985fb0ace27245fd4a4b937e22ec1a48a66948f42bc5d089f0937f291c8e289be948f3e1c1d388bb23ee26fc2e685fb0ace2c0457f8b0315de2bdc51f87bb0ede03443fe4741a6821d0251fc6cf0daa44d457b48bb91762b623a0c4510e8128ce22d84a6913b116c9b2889c917722ec54a49c98daa1ff245dc8bb0b9a234c63685fb108a3e1c2ad8567139128ae1898b3093932c0c57f8aef15ee17cc3b786811c0a133496489c8917722ec41e8fd5074e28cc5158a4d242a28fa515c8bb107a3f541d38a33242a12b404c8a47147e05e45158ce2947f28fc34d921d1dfd28ce43388bb960622ec1d38f87141a2bfc5658aef0d0242da515c3c517c122ee1d38f87160626fc45d842108b6116451548bb894e45d41848aff15de2aa42b188ba94572d345a28b2d143f158c90f4a19941a06b453349d5908a12b24dfc1ad141926ee873906b03511fae06391fa889f11940b1844f0fd526e63618277054d266607283da8baf149c15545d58bae17524c3c16323c922762e6907b113a012473a497b8daa14f4676496f844232921d4c3a90756423a47bce050daa133497245d58baa412206ac44901aa23da49bd0490baa412a48cc455094d1b8637089c49227262c4d38411131d241e8e485272041237e1938ab491bb01449844335882a0cd2193c327157d0dae6f28e2d06d63b4a408c8110e461e1a397c35f06e2378a2cfc59f0b4219e21c6c7cb08150d1e3e583470e960e3439748d9803200ac0a691f0849319640f58249037a4b3c8748cb5128223041d948d791b2235c6e848d9a442235e1b8835f1b9d23462b785ec82fb05f479091d09197007c0098152917f) (ReplayFast.packedGroup 6 0x9a62df82689a0b1f846824d6196122b3c55f8e7914212f565678ac308262ac221bcbd5086e111456f4bd5954210ec5574bd390ea37225e7ca81104a2a12112c8251425086e10d8bcf1cc20892459c3931fad1e665838aaf14da2b442ec88b312861e62255c457107a12aa10dcbcf193e086c6574bcf999a398470f4799a1a21a0c3cc45d78a4a175a108cc31041f06b45368a5d14b2208424740b98422083c05c8675224201c47ba4887910e2af25d8cbd317aa2ec46088bce9abf357c3f18d60891f4b54222848f20c124a60ad89291279453e2248447153d2e4e96a84451112257c80246878b761a1a1fcc3f90ee6257c482888917262aac8348aa4a28f171c8a2d14722892d5e83a8a12966f2cdc415882516ad451e7e493690b1545167e4938893db3ec44f6485582c61e0c1098854a2630a3491e511fa52e482288ec84b1f4e0e4c0c251198d521ba2059c2ab054e077c0594393803e0e4a88ac04b00920e3a889c683078e3bfa884c38323b9278603f89e0a2032e2c5d550fd84ce458c0d44cb1838632c227bc7a309ed43e622f88bea1e31294734503f8de63af26adc61523812a668c28a992465350e9b48fc900aa444a63acc751a8609046ad4f938386186c0de862d0ec20e227b3c61f10ee44927a9c3d100f6322a770c56f16bd38de36b84451c6e3b825c6c467171911be2378f52971b06443078b8d067e3d9a36fc20105de1b7a7a9cc5b207e371a600c43318013d1e17a8f929833209460c49778c8225da5c1c24b1ea5225e1708f468eeb233444b42718eea09c22acc7c70ab107b630e81ec8873436421c48418b4e2e0a0cac0270329155615d8840833f067c2aa417d809205f22ffc5ff233543be3bc8cac961f1114587454f8ac6153a50cc563143141ae07283db20d5013e0ee838f009e0a825c8c6cb23fe437a300c4450c012e2e5c892fe82d346141078169171543961e18a8a91534a1c58f42d385a622a429f483b82be20ea871cadb069229a2481c683216d10360e181c1081a272a2b6c56d0bde240a86ed1512336397240cc4770dce039440c43df82e215dc1ef50c78c26431a86bcfed15cd435639b8ae48c87190c1df83c3150143360d68a129b9f43246e7807f1411432e20a8ab6a19305c403d8dcea18b1eec3e18adc87bf053c3b283de91032db444050c390562c227d6c77b1f592cde85d8b52938f2cdc4e350bb90422d52275c82509d5207e40f87bb09d523de3b788f6a08320ac6085017a082405a858c0691ee53a8e75191611c3542a64a781f5214f427404950a38ee6272284fcc430b61427603280691ee942567c38098a11f3e1c55b4b4391762eaa59ecb3d16854146560905114252e262dd8b88a0eb06b453640ef8ee603ba47fc8ff0f7a2b7a837c2e30da541b655f8b05077a2b3a24cc499141d41965838adb088229a2831c0b5175141763408ec697532ea49a592569753044c080810d18bd28de5d48a36a0b34164086811318d503ee07d8c6b01ea320207dc10701f6346282ccd2f020e33025efd059021a044c6344b338fae147a4e3c9c722d22f7a4e3c9c71665416665f81071a5941460a783dea09b49e4571504b9f0e422a824c56115c540fe8a290ea8b3716ec2cd503b84b208145ee488193d2098c12c84f90cda220245fd0e7117d40de4f886cf13752cce8b58b32a063173483d502f8daa282a816c1b114c940ae0d88a6ca03f122442850198ac24c425fbcf8717ed404e60c8aa6a01f06cc5085009820a044462f4fff8216345221ac43514b13fce3dd87fc9fdb06c45344fe98366283a7f3c0f918fd354e03d807f149134a66948d21021636b2694c0ff01e6354a689cfe71a5203fc6894fe781e6042c6be4fe3a3e21d52769c1c11eba38ac769847a9fb304a41a94fcd8dae311a7e5c5ad0cf13e8600b8352962b194492146c78d8e2c5234bc69723353e7e39191f29f3b19cc17781da8d2f19b48bc80730d2d3e6625f8880852702c41498f9c9027204c35c877c9f2b1f1486f4f938cce15247b5494980ca25227c8c04b24093db682287f29eb7199c7b5469780e21a5a7aac35d26513d4e02391f49e9744941aa4f4780da205a788c0fb0206001242bc06110ae2432777ca83155a07c456742718e8a09c2769c279200d38d688787669c63199c33787b48acb159434a4b419682098a1fec72507fa1ad270dc941076538266748a5880a3014402c85348bbf03a42ef8f909c0b172c3da45df80d603a20fbcfc303ed02f6354829105ba177c05e87cb0fa2402c3664de585ba1acc6f24def9bd6432c8a34deb807a3e926f2c28f2151378e03180949ba314146e84ddd8c0e22140e64dd18cce09547c94dcf93f601f453d4dc38a9241d26a8d2a915d533b667691d715be10bc5614ced95a62bac21d8ac48857034c571442399da10ac5508423153d33b65698aa3086e2b12619cc33167f2cfc212843315bd2cfe5508429155d10ae212842b15852916189831b154528760d989fe942f311c36a86d7154d2856522807f14391e3e3c78a1700fe28523c7c07b0f1d2ca659480cf23052ca659f80d3165133a606780d1154d32de9448a0e991b1b5457c4c47955e1b6457e4c39943e282261bc4590951128e356916d09460a2a064c0c90bd930d694e8ad308822baa619caa315a610fc575491b923629840d989f89863)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x454415a80cb019e26c44fc4173831620f473691f7219e0f240b981ad14b905ce8fb883d0792433c1e2817303e202e48678c3110560e9c24c40b9817239a20b9c1ad14b102e605c917d02e50f268678a05140627e44ff85d9061b0e9c50742b5888a1b5c880418b874e062a0f2c4f726d9062e0f28a8103ca05e40c584a70842117422c845683cb062c0f285cd23260ad4186845d072f2aac83083f8861b39d42e692e9094e12a42218309103a2b6c5838aab20ca29a406790a50dae258445382d503de0eb493c879101da26ba15ac18b2326079415a83970d320ad422e845b084239d41868b09087a2ab2186c421025e0bdc1868a6c872f062c8c990310b9a058c2b7910f072e0f242528740861b173455780cf1f0e49e4469869b01da129495d42b588864ba418682b488874d94291430da5d20c345358b09155a110421eca1f1f0e2bca186c4a9103a4ba473a812f061a1d8c536855b075e10f2186d2e9206239d4024812f0886110417b86991f020e5c0a3855b061a2012221c4a9103a4ba473a812f0b9a1a0c2098ac11ee21a642f787331f0e254c3b6934c887b3e0434c42b59cea04bc56f8aa115ba263444e83af14be1a642248b0a83170ad454082b502f212b441e84a70842062c52a845f08ad0ad62e6818b056a29a44d289a1219e20ec8308a1b07f33e1c93c8af1116e2be215ac5cd03ca0fe4165815f0d4e433c097804920c2494c15a8ac3159e261418c8ad1107643e43418e1f05ee286c34c92a312650ad60af85cd219e494c1e3843d08be286c18c8a9903e20ad221ec3c71906262c4d5924b087621521fcc18b03ca297c5358a5d078e1a0c41583f90826296c21e831f08c624f434c443d94ba0d2c52c84a503e23bfc2ff8e6887f329742e692e9094e29b418f8fd716ca29621cecbf11cc50ad68788b6a8317062c0bc81e5033212b440e834b094e11845408a8314ea2a1453b8b7108263cf4539895f08c6241434c8bf90885062e97e839d03ca2b6c56685cd07f20c7c2538461160e3cf44b182b50316034493c8af887f331b41fc439d887a0c7c256881d094e118421081e5073a2b3c5688b7f0d32118c5ea439d887a0c7c253846121a212b440e842102b60f1c3cc8a47072e118c3a081ef073a22244af8feb13762c22523c6990b6e24f49208b08927b1ccc18c86831d5a3efc7534799863e12b440e84a708c210840f28add127a37242318698887b06640f28a4715862a7c21e8c6d0f322b4434c8b0ba5462832523c199078e31b42418799086e1a641cb88558d063bb21a5c4a7095a20f424141e587d6114c8e9834b0ade171c0f2845102c63dc45ec8b5b0be641ec42a84a9028a05e440e8f81072e156c6a1830d0792291c871876394b229ac3b18a6c948f20144d7cb07155611240678d66900b26bc6128805153926be56088058d060f4c918430d900a03b20f2d1d303ca29548e991f703ca2cdc1a585c708a60c345aa8b3516162cba186d1d323ee07941a584531f02156c18647638d061b5c52347418b8e118c8a28226861b296452e8a6d088a28320f2d1f723a6114c18681e508ae2a02231c5c7028e05240fa908288af29c45428a1f08873e1c53d430da3ee114c18683f8872f3e042e3839687f32c1c5668aab160a453c36b8531019e2e2a1cbc8750d3648ec27c839708c61d8c3d4430d88a60d2c8fb830d0b8e15bc7c0910f2466156c252845707f22a7c6128ad087f30f1c2218aaf229e1a0c7318e2d1dda087c91d8cd4861b171c2b784a7095a20747c0923307f22b347c3869b06190fe62ad842107f22a7c5068ad087f30c641e38b6b1dde430c3dd8f8707f1115e89892e7228d0d2e22b87412062309c73a834b2679115e8e98453135e115c58b8b35165e2d4c8fb85cd21762d54585cbab12c2229c58792791695115e4d7869923a6114c2db845702f247dc59b8a5914ba18045364457935e114c256881d094e115c21091d316d22c645858a1f1f0e2c4a5b4c5cd16d21a623ccc5b720c21e648a78b7f159e18045564b7f8b6e2dfa5b4c5b706321e645b483c7159e2dfe3418a2496d340dc5b547998f322c224d7d1d308a62da45bf91f711a617342529279080a03b44d74b7f894e12b422b881d1f0e17345839279159a2c1457c8af1191a33a43b98ff296d31a648e9845316d247dc4698f870b9a129434d8b9924f210140768ce91b6236848a78c4688870f1c0f884431cc52da62db91d3094e12b42108457103a3e1c2e692791b262a0c5b48b9914492da65bf8b6918222e026c9c0ed0d362e6467491588f331e641e38ad09af31f440ec84089ae736746bc821d1add359e6c98d73043a359a4d7cce9160e2b3457c89af155528963b78733144a40128acc3191b1522de342854e8bb3176406788b6a2ab3e1c34d50b392062c227d0cfa121650c365558af103e21a141864903904a240a343c9f91412110434341498b8205228a9c413140145464108a12a1872abc0f88ad0a0c341845828821160d418641290c2a06f2ffc7774b9395b6281456e8adf15422e4c5614fd7888210ec52e4e6195b6281456e8adf15862fcc2df83190d064aac5fd894315ae122481b4e1f886e10fc54f4dc995b62b745ff8ade97e728140d68a5e9377104c560493d95b62b7c5618ab30d06431439a8795128612244f8893d17e61b3c52f89bb15ad) (ReplayFast.packedGroup 6 0x2edc9248445027e00bc13582750a2e0a9c6169089210a48d426c85ed02fa418a222cf81064642348e4815d0a4a149c95892a4887b1734422883d103a3e1c93c85fb0ab610f45608abd156e175455c443d9f0e21140368323094e108441e881d07761114097843c888b3e1c1dd88450eca1a6439c85cd24f20f6c03683232492129c210843f107a2074846815d1fb209ac46b843d021a0d9c69d409b9c42026c6e0443d8d32104c21e8ade86a7211441e83bb00da0c8c222835321fe129c7c3842107a2123c0eb81d508c6422c34a86690cd6115a247c4a521123882190c56f03ea162419d9211210a4c4c145832123810d4e036832307761114422883d0696129c7c3842114360d4c30f835509ed0d4e0368323108a0eec222834b1f0e129c50d8421107a12940ea848f003e0d4c27bc3d1029e0c4c46b44a590b61a5492f8d5a888b211441e85cd06963e1c2fd9279087e0b2c353815f24920f6c0458f21088a04fc017818f08aa145c30e861f13dd115626c85b1246a1e1c3948be0888b1adc0b28152877701b419189d50775110e34692dc87f33b7c6f643bb87760fe403681d306463e1c22185c10292275c5ee86690cda429c12c444380da074c1918443236602245a0901b24ba3c02221c1d30b664054890830d20364a3c5a48fe4880f3d7c0ec802f080e0d444a643f9877601b419184ab08a6129c256842108aa20741fc844503aa3e1c22184638ade17042319089246a123c84e89c304c1123e0498fce88c717042b7910524ca007c090903921ee0982221c3d10d321d942218441087a04cc65b444580da0c8c253842108a612ac12d885b211219d433b8457029e37047c383d087f301b419184ad103a129c22a8421077612ac33d83f9003e3e1c845910508890fe633d806d064612b440e84ab094e1154229842107760fe412a8f871f9e422c334866b088a115e882926502423dd2222c6990887110424c90d3144911068288b0687f33f947c3901b21160fe21ddc06d0646173421f84ab23a6114c4f6843707750ac693c85fb1762156c3dd82f717a22eb41588bcc886f074c8f192871fca023c924802f04f209ac15043bb80da173421f83230956474c22989ed076a0eec9cf90890eca216c0eb81d517fa10da21fc085273510de0ec8f6104f22df21ddc06d06460ed49cf84ab23a6114c4f684a7084210dc0ea8f87088610fc0b0815d005e09e4220817f02a609ac1dd444180da0c8c25591d308a627b41da939f094e108421b81d51f0e110c21f816102ba00bc13c81d90b5a11042e6817d24ca111413c829f24f2305428d80ed017d111613582a6887f0c8c256881d094e10842e684ab211a061c0978f21010a10fc21ec43d05ee1dcc566444395a22b045838af5077a1cd43408efc88830c8c256881d094e108425585af0b4e1db47d1905b26b604bc042843d087f1a647c089e9027e09ac6168519185110f621e900305ee257455e8af11eb21ce42be443d8bde2b445608b07077a1ce45c7443784b6216c13186750cee023c0be83f8876b01b482583230956474c22989ed0b9a0ed40de81d504aa05fc0c3816102ba00bc0a982791f0227a429383bb985a0a9a1dac5cd076a0c8c2538421077605847f2808f22960fe66e083d195822af454e8a1f156d0eee2e6908d26b6061c042817d0cd649e426c43b58b5e169c886935b0c2e49321cec06d03a60e3c1c49115203616247784397a2ee01b2186c38f024a0e22134c06d064617ca133c1470aa9084e41e8e6c841f087464f418b8882224a05cce551dfe08d4680406d817201b40bc818b094e116c39d406d80da083c05c818b103a12a422d8213077620845ab4213a2a228420b4c6d7215e2e84306406d841e02e40c5919304d20d2422d816b0a2212a413381a90bca17a403685a10bf6156c1d383970eda032c18c839d00f60f742df821306321a0c3ce879b129621c4498811b215e03040b49011154d084e2df83dd0d060c32036c3b505f601b47c1821301d6134c2fb8550861b2abc2d0876d0bf61e6c2ad894b12621c6493c8fcc84d330c4134839d074e0c321ceca1313fe281421f83a71f0e30e4507426988a212a4422826907760c3683a84990ede16fc1ee81ad14b21a0c36b83f884d3284c4ff89f9141e112450f8a0d141208462ad9046841f219c05c417387ba0f4455e40b9817205e42538421095a20f44ea818b1502115c22f873a819f0f1c0674169813228d434d8cda819f07c45d584450c024dd44af40b982e6062c067816901722b4456787bb1042083c18f89d5094e2b3421089be841f2b44567882115862a7c1d38f87159a2e641ee82688173062c0b980cf02d20f1405c831f13aa129c830845f1cc206b424c890314d902e618c821101720e9c83040b9886e02e44228b93041e42cc58240b9878a12a405c81f11329083e1e2830d03e2083c05c430d955e240c555420f878a07c4247839d160e129486e4169940a28445018a1308761f0c8a88f3d12be24144448169063e27542538a0f08be0f1c7c3868682d327fc29d830c819f05cc0c58453019e05a45688acf153e208436b820f08aa12a44228acd21a20f742df868307f3140c4f84169819e084422a8169113612a42d18845078a0c641fc8aaf155616fc3418bfb24f22a9a1fcc07b078a07c484a8ca4819f28445018a1313fe)) (q (ReplayFast.packedGroup 6 0x13c159807a8103382467480d314c901ee02791c5044a0b1c099807b103a09a498e88e30b3a16842d185c10b9212b404484a926e64c0c2ca921509e6236404c8d530842286c05c874b0eb607c4566808115e107c65208a5312e229240f881990dae1a1467e8673195509a602791c50932089603d881d242a013c8e2826900f62074471859d0b42168c2e4808926e613cc11240b981721fda112c099044a43245cc83dd19b509a6913804e82e7333c1b28c94826701ec0278269064605cc8e2881d110e2f3c15889e31faa1a640a7809902663d4a163c04f00f6207420042b1844a283a0b9c269063e013c8e282b100f6207498e8b1b16ba488c0ce829b0112278c0a783c902e6376c1a942b1809e01ec40e87f10f8e21ac97c87f704d20a6c20c888684d301ec40e84ac81730a6c05c4267a15622d2109c5e321823d320fac72f07f106667a6910282f32a748528ab2817322c4892407b809e0acc0cc807b009e210c7ea8089242a02646a9869b02f2340203dc04f0172409405c804f00f64dcc421855b095a022425483090d0610844998a1a80f7066402780b9263a210c7ea8089242a026434d86832226340403d8a42817302e4027819910863f5490a80990d361a743c78d0083334714027418b86be3a6a0b7c3691d3102e602782b30172013c0cc91c5093102e60fa804f0172464c0b791c5035a27fa0b7c04f232605bc133818b0425099e8e290cc83eb013c0fa80b884274dcc421855b141a02220fac843238d02e60b78199009e47144218fd5095a022425492150d36026418f8483237e0a6c05c81b58d0605e63428af082df06640278b5d106e45bc256808906464e4c9b991c5056617c47ea92232236288c04c829d053635cc07a8c7482af251c7d886dc82ab03d4642408184320f1404081f1013233546528879272a4614163408982f212b2036ce69195e08d4708404f80da0c8c4ea804f00da0c8c5828089146630c4191816326b6129c8c98af3084211745568a1f161102260368323095a013c0b78a11159e2c140ab8add00da05540e98323103a20f458490b71e8219ec39891b301120e720b7c157009e26a44d3806d02aa074c1918267095a4a1c7b3843d21f206d20abc06d06462754027815700da0c8c48c8c3082af013c4d4815500da0c8c2e685f308a610fc21b415580da0c8c4ea804f00da05bc56e81550646055c5198c3082af2afc5088b0507aa2b7456783df06621a6487f8e9906262ab410990611ac1055619189d5094e12b45828421103a20f45848feb12be24140ab815523262bcc50f8aac82af2c143b78abf159e41b447d88c502ae4d6c579416f80da0c8c4ea806d064624642f9804f159e01b419184ab161229ac2238c31009e41b4582806d064612ac58483b508a62ab450f86d706262bcc755808f16e5052630f868d0ef24cea027c269221e01b40b781d30646013c51982690b8215bc41e884502921d7c8bb845108b2099c4f68f811f0e0ac49249055128249320b7c269221e01b4191804f1466464c422883d04d217042b7804f00da0c8c4f6816f05ee41dc1cb81f506760c840eb81d512823e1c93c9039249a0d2a0fac36d0c3e1dfc8e485c10ade07d493c8f9921520d2e1d482608643170419090392076098a17bc16f108a20f413485c1009e01b419190311cea058c21f8145027e05542538f81249200bc158824705ee212c7cf83b285ef3e042e0856f13d2149428c9279018a0a9c05d85ed0d6a187c3bf84d902f90ac641e82690ade01b419180c50bae0a8485c89e907fa128a134c06d064612b40368323009e28cc8c98845056201b413481d302de013c19184a705ee483c8e0925d22423e1c80d8b6c85ef0e3c1c4828507460e841cf80491ed10ac6134806d03a605bc027832305ee0ac412d42f7894e058c2e6884507560e7c1c4920f238206dc5f242b180da0c8c2538421009e39d4097815504d204f42e6843f02c620f44f688451f2620740b7869924f209ac20280ed1e021aec364924d05620bdc6468bc7182d0ac647f8b0684d301b419184ad108a1d9441e881d0d32013c03683232326129c210845b04d2110424c85b7075e28945ff81751f0e32da134c8450eca20f440e86990bde17348188e7502c60554045812f02a60ac409287391c42091c1d9876d04d2400c17b895d15e23d642be4269960e306c57a416f84d2013e027921500d9013e1dd816f00da074c02782670b8215bc191884502921d7c1a58f811f0e22044eb924d00ca406a1a5c56f03a60e1c8ef81f5025249344eb42678b82099a027c06d064612b4036816f03a60eec19188451ece013c253845f036b3e1c252404f82de0eec21e806d03a621147b383230696129c0da91211f0e406c7bf8b6d05d6013c14241b583a606d42d99246887b21147c9806d03a60c8c2e692870aaa0d2c21f813d24f20f6c017826b04ea2d320b7c06d064605bc256435394b606b4500416f877601b4191881d107a21141a982ad087a1114156806d0646129c50d8f810b8215bc7c3927908ae0cec1f4901b02de4c4c07484551752422429389e888af17041b692652392389491a85250a4e42a415382eb04c111163b28699094e286c22284410932296c500901d1561111634c849917e60f7c8a9443d86a6211441e83bb00da10f4456856f0b9a10fc1918f8724f2) (ReplayFast.packedGroup 6 0x19cc837406d80da0e5c114820e872f338c10f8e388643093434b402b93060ea4190802b106a0e9a015c02b13050cb642f80308643085c190898e8057443c015432193560e84196832113060c24015856f0b823e04887881d072e49e44cb4397838206f436286bb02d21054207851d134e27d44c5402b837a00ac00c81c302a60e5c6f043a19356006c0e081c30842100c10b862d0c5200ac00c80270c360e844e5843b041a27021d0c1c103861084201842913150cb64c183ab065a070c0de8e2124b60e849538be913090cb60de81c10546070c4c18e210fda0cb21d5c1bd038601ea1d0c98307420ea610b898e874306f40e18e21076e376c95383a1074f10544d343a1837a070415187ed11a50e76915803085470a8c01843978c5a186c3b482b30ecd0cb6316861b056638d215ece491c9a1fb472742838f9e00c2111c6130bb5055e00d81c12159013e42592370e5a1fd2016c6cf060d00a600d87f7162a172c3d84023959a2b6c79e8b068037006c61583da803700a4011862b0506186419687610c42006c4d28831005a1a548998f32805b00a447e83da8053277c0148023090a18ac1418619065a1d841ed84b3005a0af45a78157052e0a74373880d1b8e006c522896b1d6210944c64023865a008c02789da8047008c027c04f0053189c30c832d0051008e0118283225e2762011c023005b0cb41ed86270c32277c2b386cd009e1c42011c62b05061864196876107b6189c259815713be0af45a78f730046039486786cd091a2034111829d1b8e3ac473f83ef1399008e31582830c320cb43b083db0c4e18840ab89df057a3f5440c90cf0d9a497c4e8802304460a7482e40298d9a277a011c2831349006e1968283003600b4014802313522694399899a865b00c436589de82af0f6c315862f096618645a78f730f1a055a141c28312d20cb40d98990865b1a241ed42a7854e00c215ec3db096212d429742a98ea21f3a141c5d3185d088e7078217809e00c20b4c2a90061056e3728b4e81df1cc43f18b44806300c414180ef15361eec0ad8a9702d21dbc58e8bf9128644d424486cf228103be01880ef151e20f451c40ef850606c452b80ef153610442378a8c81df03bc10b415b8b9649e401840ef806206c452b80ef0277172c93c40ef85062a5c0b480ef16422a1a077c41515120ab42198b8d21ca2ffa018c0ef00622a1c5478223274103be1418a9301de433c54d8b1d0f7613ac1d38a9681df00c45438a9301de118497440ef963a133452b80d105062a6c3dd80ef09d62a5a077ca9b163a295c24287ef108a0f9461b832d151604ec2da815b01dd00c601889fd072e2a6c15e90cf25dd00c61cb8a9b050600c41cb8a9b14ae06c46368a8e872f2a4c1cb855f16390e5e14187bb163a0e744fe86db01a61fbc26687fd01aa1dbc52b8397152d0e7636d80d30fde0e7458e855f0ffa1fbc0d68a57073a165c3b9871f1e922a2a1cec7bb05050e5e06987ef072e2a3c8e987770da22a3454d8a8b0f861b6c3b98f3d0ffa258454888a71cce2c3c53743978fde0a0c58e855f099a20e454d834b88661eec38f4169952a0d2c52b8397050605a4018cc6d172a00c45474169872e3e042ad815f17b60a0c3ec8789115a0e74547889d163a0a0c3f7897d1536434487c868102d22a1a1cec2830fb21e2444a4397963a0e5c9808ba4872f0a0c1ce8c2b072d0e762e09279152628fc54d4397945e207c514434b8b820a0c1a58b1d15361eec275927915250d2e0d893a4865b1a64547432986120d2c1a94321836225d217bca7b14fa2a0460c8a84858f06c453141f183822592048c0910ade171c0b18fd28123187c46682c703e20ca419682f7058e024419081630b8e15bc5ec839708ca0caa1cbc7cb0f0a188488f84d70b610cb617b82c7065a0242194c8b306b107c63c281630b8e15bc0f842f7858e1e1430f832102c6171c4668397065241ec17b9082872f0b1c2e3878526990ca679c9082858f1e1430f8163119a08141d883b3058e3ce45ad42c781220b1c1289030858f184c0b182c701221b2c3c28f7509ae19c418e820507660ec431186210c3e18744668329246e0d64165802508fe0a2c3e2883510250ca63c28163040a0ecc1d886230c422f641fa826b05510b1e3c28163040a0ecc30f85c7119a0b1c8d8923705750b1e194809081633b047688f310e2a3ca2048c1630b8e15bc058877503ce430404840b18f0a187c0b185c7119a15bc36580b10de226cc91b81f183ce0eca058c3210ade171c0b187850b62135c0f390c10d96188c310861d119a07c415582a3016200bc5ec913702c6171c1d990a1058d07c62b785c702c61e142d884d703ce188c31088cd228e0ecc1cb81f1073a04fc135439d82c615bc2e387850b62135c31186210b161484135812b0bda1fa481041f1818a09ac29381f10b150e5e2e381630ade079c3c283b307621b2c15383f510960aea1b6c36d1d723b0c37b8ec486db0db438386fd1d950db681f8eba86a73c74381870f1e550d2e37f87151e450cc6380870d1e550c8e5f692b3170e3262190c16317b50c7e5518aeb0892298217bd18107650b1e95a911c8563058c45e83ac84d31a145988800844b1d5c11d41f1802e00b40928e1a82672de415540b98d1a481a044c19d11620d5203dcddb06de0dc41af8dbe809f))) (q (q (ReplayFast.packedGroup 6 0x1c061ae8e211442370215cc567226a3e0415c46d19b0235fc37e8d7c8c733c3c106453ba1ce036c1fe44d589c218e401c886087a30dfc91b438b8ac2158c5fb42d59f0e158c2b08aec81c7135407185528353039455a417990661afa072c0e5071504ee3b98bca81cb1c0409d8a9d01ca2ac42e68179158233dc55f882f035249e455c41a99f0e1cfc55b8c11157905e654e882917562584479927915722934847413b827649dc55c413b863604ec560817905662af460c908e82f34364193413b805614ea072c13b02d60d240d48ab3019605e40728ab90ac20b5456088290852200436a896111e61dac84742d586923ea4193417982f22b04451870082f30d245598a9d084a05ac09d81a90196439c18d882902f21b5c4b088a705aa07bc922413ba11e11d45608467156611c454e842109b620a43688ab902760f42368cac10f8622ec8a1409b861a026a288c6150da10d4e4028352886320142884029907e00a220cc35d08310c7e218831e906f15744f0459b904a166a413d13705450ede1e783b68eeb156c3ba481f8d1a2cb2082c0ff0209033e41280ce9033011494142138382084a409c8d900552016658802a8fe347c401547ef83861c9c1dc40e1a50e03820f6c62903d912c610b84b08bab20942ea47eb88661c7a215c42b15451cee063873a8f9f08846534495892a1f3c1eeca0707ba2b9a3e7c49514f1024e28980928f6316ec849479d9b8238840a7812522091e667c9802a8c1f2dd450a446588ca183a3c8c7911a0a34323c8c7df0fc6341a3c7c06302ad10d61ec83d7141d10c62188435155d1cee0ea82aa886310c42198a6c8dcf0d3c00281050eea31f21a7c6e70e75026e20c809b069e38823bfc21712350eae2e683aa8efb162429b477783b2102a1dbc3b715991dd643f90088427199c1094755867e00c21e6c3cf079a283a049c755202e024a3aac06321610dae62585b086c30d841b546ffa27e4c5c9b543638dfe1d547548e9f06c6375a3aac7550ec60d8c6ec86f31ba91d8e75386f31d551d5675086f31d391bfe37f86f90e1237e477383631df51bfe77c875506c637dc37f8dfe8eab3b9437f8eea8ea70e7c978409789b6025a3a0c3db103508be1178cc482a3007c00985850eca174c0a84105820a03e463346e781fe1b9a39dcd1b022e3ffa11fc231047e08e470a46039d5639ec1608e5c84db00f40518deb10ca218c7cb8fc31e6e180c13645658cce1594374423f847e08c239cc3df21011cbe09f802e8293184c0a4470183662802373c87f1a3603cc69946df890614d236ececd1d7e1c1c76346db8c7e2352290c38d0812119c89f436d95ea1b5457643538b3a15cc290432986da0ca438483528da3187428a84368d9b2b145758a07156a39e456946cb8cf20ee2364ca4f24f11b1e4af88890735140e23884b48063140c01842a9855200c20f8c1f1006104ce0998030880f101c018426b84d600c2361c7eb0061175e2eb80308d832e4401844b1896200c235fcf9500611ade91c80308d6b2d240184499893200c2247c48f0061038607080308d332d340184483890600c234bd12b00611a5659c803088bf117c018469391ba00c2344cad900611a1e86f80308c6326e4018462fa1c200c2315cd250061189e833803088031004018445388a600c2310d32d0061186e8fe80308c33485c0184601a1b600c22ffc827006117ce94080308be347ac01845dba20e00c2192c325006117667ab80308b7f1b0c01845b38d8200c214fc29f00610a6e14d803083ab075401841dd83ba00c214cc29900610a7614e8030852f0a5c01840c7818e00c214ac29500610a36146803085230a44018428f851e00c213bc277006109ee13d803084eb09d4018427d84fa00c2062c0c50061074e0e9803085570aac01842a5854a00c22d1c6c90061075e0eb803083c3078401841df83be00c2150c2a100610c7618e803084e709cc018427984f200c22d0cb510061165696380308b131b2c0184199833200c2059c0b3006115460578182873710bc1cd44f38a5e11ec279453b88ee2662297c15f164e060c21f813d20d6148e448802e8a4310ec288c45d0f6507de7c581f68a07074c1c342138d660ee200dc01b0425066600d819883e3006c0f844078036101a059c01b016509ae00d826a81b7006c06d44f780361b7a279c01b1075137e00d8ea2896b006c45f44b380363f8a258c01b1da512b600d8e1a8957006c9bd44a980362aea253c01b12b1129600d8b848947006c26f41ed803607b20cac01b0329126600d8bc4891f006c5de448580362d8a070c01b01c1120e00d8b2a88df006c741446380362102230c01b0ea5117e00d86c688bb006c441445b8036230222cc01b1905115e00d926c88ab006c80340af803602ba229c01b266109fe00d827e8283006c0a0445180364a6a224c01b25490d3600d834c888b006c34944418036250221ec01b235d10ee00d905e886f006c81941d9803607621fec01b1eb90fe600d8f4c87cb006c3aa42b780360ada1efc01b0ef90f6e00d8852841b006c10643cb80363d7a1e4c01b1e9d0f1600d8f608777006c35f43b9803618c2017c01b005d0ed68718acc87632a948098aaa875f006c6bc43ab82ba061a1d3c64d21d90e861d08a7907722b121d0c3cb076e29d21cbc5d30f65032616680c8841f) (ReplayFast.packedGroup 6 0x17c6a8839283d316240b482b10a7614742ad8f85018e05dc1418317080220fc40e87cb042e0a8c46681a911a200ac0ec81e9010a42741b580910d721b3c1c9cf870b9a085c2c488710612017c34e8b3d0e322bac495853d15c50dae2c4816902ee0a0c200883f103a1f2c43882a3042e4dbc98b8811041b017c6a88e2883d316240b480c7056205dc14183170f96233401580af205105de158858902d2031c29d852702ee0c5c4f4814c82ef16240b482b10a76149c15181e9063a0acc7c3869b018e03142e6817702f60254010806906d621542ca83890cba25043e48a3b1e960e8c106436b82ee16240b480c7054607a418e8f87012a01a40bd88d30b9a0acc34d82b10a7603149898871042e212c3f48b0d0b4e137c23e89c70d3a0daa0bbc8d30b9a16240b482b10a7614740629313030e05dc0b085ed04d61fa440241e983d21f1c3e4858910e2085c23f816905460cac15880c7018a14ec29383930386212c891826b041a27a432e884d251e095c82d43938b1205a4158853b0a4e07a43e482a3072603b406383b10a0600ac0a989b50122215229dcf8124ea4a3a281c58910e2085c15988251f0e05a4151832b018e03144b7869683d316240b482a305620e4c0768871042e11fc0629313018e165418b884b24ea2c340f483b0872716244388082856316241518871010616240918125071a048400f81690546085c7c3836d22b60ac41c983b18b1221c410b89c708fa0acc41281690546101402f8a371652368a158c58902d20a8c1b68871042e3e1c0918125071a0ec423f891b024204f48148b8305610ec61b682171f0e04841c9c31d072640a448d436d803e059440b816505ca439a18bd2ad02990ae6151821724ea0ae41958405146e08647918e911c962d9c4908f97121214240e68df51e4e208c78a42b9842e0c7404c40839f0e159c289913524f20ae417492a080bf3e1c10b80c70fb2020c02f891b24ee25d2041cf8706122bc44d08fe913462c1c7f6899f0ac6173493c8c8d15f2133404183b10866153c3f586c50cfa19fc3df4083842e0c2418e90d90a060bdc67681b51791017e7c38309018e16240d980830b9a017c93c8af515fa26ac34085bb18222abc18e850305ee2b449488cf481073e1c184897112ce44d415c82e70a75017e7c38309018e03042c485cd02be49d493c855b0a4e017c60c8b9d0b76265c553831d21b2063c2818ad71e86190c56487312169017e4c9805f084210a42198f45096a2a8202fcaed06da0c249af8e5112c221b449588f3062e1c6453d831d080a0ec4069853f0236017c04184d51c8525d648d8fed205a173493a855b205617541634971941222065058c191425204e20280210c464944409935509b21e1c2e68e2b0bba16c420189c7110125be3ae820502c6204c220420586121d44195820507661e1422b89a1075a10844d58993143e0ec2102c1bf040a115a4b5c28b07be1fea308c27b0d961842422d1e3108925a610b884692cb00f47fb496385d247ba4acc6731c0e370c0b449539f0e378a46fc15d0305236626d88228d97192c3f7469d8d3a06c49378ae6864f38641b28e9a847f169c365423391be0c9c1f0418582c225240c2422b845608ca11cc23f11b108ce896823312de3252119c239046521560a5938902a51c4e02380ad10a90cc672f8713066125364a68f311e5a1be4764494d93ee3b3c37987091da1251e7008e030de637f2167c56300fe0b3a1f0c3e115d1250630f861711270fe42ca434387ca0d0c1c44867907e219c8558892927b1a4432e4933825617b2221c443056d17162e283b8878f29e41e38ac4888f2bac562844714c12466325843c9207315462b8c3f0de6310a47fc7490eb20ee247dc80d080921667c3885891c705142e3843e8d9716942b986ca845744b411b822a91bb202c93848d999b6453464a48d591aa1c1c37e8e5691ab39243798e4a87933fbc23a816b0791230634085bb25251cbe2b792ca828b051439748bf84320caa45ec18302c63f6245dc12322210f561ef881a879b057c94f43bd879a2b9c1ea8a06876f0edc57383bd158922de01f863f1f6922d62b3873f080922ce436811a854b02dc05682a4916305a4153831d26d102ee05d8f7c81231d643a48091077122b62e98442913b1cc435b44938926209244dc2b31049225634385892089224e2e5844300521d0c0cc4825904a224c4148b069127209457348919faa3e142b3902120e12096412883115d5221e4438e3d06d2388a443c37b06ca3b8a441c7c30b3522066258c4f0de631320b7c37302dd1bc6378804e8c1f06f40e082a2845b183c116487f8ac2158c5f548159ea2205435483de89e7173427948798f4a3e62438c835240121ae04887668faf1fa43eb48678ef638120c7c15f03460b947ef40d9831e03640d1407589ae01d23e7cdbd0ec9183e3078e6b043e339a307c2390f9d08b671d8e0b045a325a120c2d70cf1026604c860f000908ae115824119211ed612b87b490c3331c3f08ccc905f29e44178a8290bf1acc35482a290b7159c388485580c600ba429c45d072d2116042802e90870914171832a908315bc7c38859001120f60d0841c907716942d3867916f520e605f802e86af17942f185730aea1024205846706ad076e16e81da906740bc5094801828e2ee23b5c2411775)) (q (ReplayFast.packedGroup 6 0xff45ca842f88222b52216d37d0bca23721fec7890fb20fde4b488d286571a142b192b685ef0cac17b8a85073320d435f42f7842e29e41fb89fb063617343fc83991f0e49e417b43f7842e06cc53c439985660cae10b8a7906561cfc54083fd0362138c52a4311862241fa195c399042e0cac53c831b036229541a4821714f22a1453e81b114aa29dc4c481b312c23e1c4fd88f314f60bdc5cb891714e10e6610b885a8657085c53c81b313f6125c10b83fd150229e418d882f1506105407285cb12f20fdc0d891e314aa057c1cc84590d4e4d1486c8a990286018c538832b01b6181475791a70c050ff610b8a75150629e43c483c307fa211c542842f17fe443c53f43fd87ee085c1fe8a5514f22e540d989fa87fb085c0d88a7887ef085c53b8a7908222a0a1eec8c90839011e023804b05550ec610b90488747135c105867887271fbc1e2436d85de0a8a11dc38f04760a12198c1611f1901d6863807502890b2e0a7807a85730ca483e869a856310ec42942058dba3c7c3848f2483571f4440a41a5866225320c9c3d7077e28f20bbc15d005d05360d98a0880bf0a8429482a2806300c441a81928063085c0a68031071e017a041c2170655017e6e081a8806305342c48169018a0a8c165831d040a00c42e6808320f203aa018c58905460b2c18e81930fd200c40bb814d02d2031c062821700be246c04190e7080a1ae40d5838680bf00ac102858905460b2c18e8193103a00c40b480c7018a085c3ec883f1236017c0418f8708aa43f444b887f034a097c15c85e50c9617dc9264205829a085c1b6820500f606a2102c2b10b120a8c165831d03262074018817702d2085c3a8891b018e162410b808307fa3e1c10289a113ba26dc4e589cf11ee274a1b6c2b10b1200c40b482170386246c06383fc856316240b480c703261fa40a6836d03860ac21b6c3870fd2031c01582b083571c9c0d54347886a0f72165c14d0fe2085c2c4816905460cac01880c7096a05343f88217032616240b487e9018e246c158c5cd0aa1099e309861f10d5064e10b86bf0926064a0d5c35b1f4e1d6c31c41938b121fdc0b488910fb216240a6803104ce1fcc3fb832d0d7e05dc0b480c70546241c7ea907121da234c3bf82b1035640f44b1819305960d1c59f831d1b9e323c68382a9193d0d1e10b83ef16750ac610b816b19d9099e6f88e3f1d120aa478640318062234c2c480310d7e05a43fb88911faa05344839071042e226c15182b102d21f640c982cb06da0d1c3ec8e01128e2d9c133891d1b9607dc10f821926690db610b87d91c8a396436d86f3123a39547e182670f1638446b781f705ca22fa1a3c37905523c5c40c88851f861e2c6db889705ca4c6c73b806d03ed0b2e72d8f350552380a0c9c1931d2d0ac617384048327384c6e68e8b1d2a242431f818d8d423ee2018c177029a16240b482a305620b2c01887c508ea0e1c8ef92c3031a2d7c1b6403185960ac440e8177029a16240b482a3042e1f6441f80831f0e017c1b5836d10fe0ae429385f7068e0e440b58471065628dc01887f1071e0e7c1d1826b0fd21d6c0c986b908a2430412b865f18a2307c6118c5d181a18fc515434782d20a8c1b691de859705dc0a68589042e246c2e68871057611f2158c177029a162415181690562162410b887108fe085c7c3831d018e246c2e690828563085c0d4858902d20a8c0a68177106a020c1b682cb00f63e9c3ce41938d720084228883b0b3e0e4a0bbc1770f9605342c48169042e1fc41c3834504d6064c20485e50322246c7d185cd03090aa65548908832705340bb83870f960fdc3648589054605a40a68283080205dc1a382a90eb60e1c3f8834504d6064c1ae836b05621674200881d0b12085c3ec891b10e217ec310805f0a4e0cac51b821918a2317460f863f21790e4e26b85b100e219e21b5c2e711f50ac60bb814d070e0fdc3e5858902d22c347c38589054610040bb82a9103a05a410b87d910e2017c43f82b883270fdc3f88161222e060c0bf9109094a02140338849269e167a0bbc7cb029a16240b480c7005605dc00f8777025242343e58177032616240b4857516be0a8c10b836d123505de141821702ee246c2c48169005609ac0a685cd02c2060a106c37906e238ba0bbc7cb032214820a6c177029a16240b482a3056200ac0638f21136a054c0628589042e21c45e081a924ea234c41280830a4e147442a89f5109611644718849041905360bb82b10b1205a4151836b04d603140638455029a0acc1c9414d862e0534141838912821d7c24c88b91e950e4e2c48871042e209413585cd0d4e49d40a38459087e3e1c04180770e26156c210934500be20941c98af115b62bfc5bb8bef17ea16d41344393904a2b9453c8ad315d62b8c57085b704d10dae2c4887102ee0ac40b480c70546085c01081c30c5218b440283170eba1d440af86a71f0e020c04a831d0a06204a102c58910e2017a0f4c421080610b20bbc2b10b1205a4063817705060c5c0f4852724e907a62c48f8502d2031c158817705060c5c2e68401107e207443882a31f0e14ec2ad81e922220e0c1c685e506d609ac0df9251040a23d41158978840b16240b482b104d6188c26c862907061d2c06383170546085c0bd80950b620c74102878686d71734200883f103a085c2c48871087e) (q (ReplayFast.packedGroup 6 0x12769028d590fc634ac24e88a1119210742ccc3731a7d0e5635282ad093a24341f78d1d05ca351a19bc6a50096229443e811f1f2207ac6ac86331fe1047e44f88af06ba16643f18d5907020e1469c8d3f1a46047c1f88395066d16661ae88a11192229443e86a50d7a107431e83f11ab20e0469c416f82de3ab22b5c29b0a6d133e26780ce8abf4d6c0674551827617ea29ecf87099a033a072c41501c914ee2e480ce8a63249c067434d84f609e41a645218b1225a2286c73f0045142e1b9835f06e23cbc773884b1bf1140e15f9188843b3bcc10e8e6e868f0fac4134217842e0d1a0f4c21703d10f8610b83e0879b085c1e643bd842e0ef2223c217088d0ede10b83b6878f085c1e344f3842e210a249c2170925138e10b84f289bf085c412442b842e10aa0d4c2170351125610b849489b3085c36643a1842e0e8218fc217063d135e10b8d5089a7085c4e34423842e108a253c21719d9126610b8c348903085c619447f842e244a119c217046511f610b91ac88f7085c7154479842e177223ac21715c511c610b8bbe88cf085c5624451842e281a227c21715d110e610b8aea886b085c23d442f842e2a8a216c21714c1103610b848087fb085c23c43c3842e11f212ecca304ba0bda1e0c5cf0a190ed62b7885887371cfc4158022839322140e442878a16033a070c5e70fe5023e04780ce8047008c7f482868047008c93b8af880470a1c0d8802315561b64070828724ea3fa219fcf87019d03860118aab01c2034c9bb813b8ad6033a070c21711e625841438a6900462aac2b580e1104a2c1c852813b0769037e06f819e83230644233860a850f085c57341b5842e49ec06fcf870125008e10b8ae700463fb47c380e08047085c4d08ae7067e0e6c7f4828708de085c17b80df160e2094011896112623e1c10b8ae7063606d438c86cf226a3232143c2170b9a2b9c06f89a10a5e0a1a1cdc5610ac62be452580ce867f085c86b419f842e1c420b5c22705ed037e10b8ae71fda43647f440998b7641a47bc88368127085c06783990e7e03845748ae710560264551809318222b8a049c21701c205ac503809907322ba439f8ae71056037c067856300fa144c2b38093067e33e44068809033d05ae10b80e101322a8c1cc8ae90e7e2b9c06785cd2082413204cc21701c2263c23b8459042e0384503879715c60e64574873f15ce20ac0678a1911ce252c9338ac5038e085c070839915d21cfc573882b019e281c3cb8ae31432239c4a59267158a05ac2ae927d01310cfe67283ed19a10386070883101be10441cd8399159e403c23a816b067d0e6e10b8399073603843b883c301be033c2dd83eb04661a04462894b11ce06cc50885cd077e269c26687d5106e2ab445482f6877f49e457d439b8822037a1abc8ed11ce24c45d1431199ce0fbc65d41ab9d260fc477440df81be25fc18840df862206ac06f8b95201d0c460d580df15ba20d446983108357085c20680df058e085c57481ab0f010b1e10b8ad281bf085c1638ad3058e037c0b584750366281419fc5cd11a63f7c2168634862306cc50240df858e1cfc56d80cf1586037c55081b3140a17344168c11061f49e456b40df858e1cfc56d83c30ee2262c41680cf0b7611dc3cb8ad70abe13340d98a051fbe18d487385e901be0c6c3408cb911821aec25b826b0a690b1e1a48dc704e60b1c5ca8a1d18b60b1c18780cf01c216ec4168b950d9e1a04331892f120a06cc49d8a02858f085c39f8ae7042e2f0c3fd86cf206a20745ca80cf058e0ab45038a450ac61a0438c892f069224146798ac4858f085c6e3827315450ad603f82f6835f08ac17b414da1362562070c73f01c205342088ada82b30c7417b414d972a3fa2070c73f160a20d44698fe8819f033c1e08af5036606c4504873f19ee2bc41fe8af2819f06bc10b83c1029a033c56a8aef0f8610a42db840f035206cc504815901c20b1a0acc82905ee2e6461040e1842e05642e680cf13261fe427986a7094e0d04070414d82b20f0415a88cd02990ad60678ad50782103c07241af82b20acc57840cf856a085c06783c1035205641598af1079e1dbc3e592750ab606bc5318349032243641448d37158e2a9406586d70ffe30044af896104ca2224479838d06ae0cbc90c839b0b322bb2067c3c1029a0f0423f90d9154a0d2456381911a6e478c4c981590ff20acc2e6927515e247bc1e180cf0dae0bdc94380db189210e20acc21708e20f045798159086a28243e0841503510ad621a8a0882b311c41e08af3085e056450482b5089e0d245528a630a621b5c20a896101ca229c19f8fad03de4b8a15ac217078205645048af308a21fe45638499154a0c4417b82b5077e032c49485dd14c50c461e08499154a11445798ac7089a2584498847102b22824865842f23c6172c4c99287087e074c017827924f2031460a8aed02d2156c35d831089330564504842f21b211fe53181af83620f020acc3c115de2bcc217841501ca06bc5318349158e0564197847f154a11ae235860088ff11344af888912ba3d640ac832f0b7217bc96a85a105ed11c657983c115e206c41fe445190520f02217c3c1085e2bca21ac1b30781056e269815a80531d444028028835f06bc1e0c21715c106ae236883510e24be432881aa82b311341e081590d8d0ff653181b31412) (ReplayFast.packedGroup 6 0x48fa0ddc3df0375040608081b3058d04061638a0502022b7c39f849d036206d452f4101940a1734080830e87ef019c04a4101940a127404988210ff2262c36a810125ae108422c85a0820304043b98ac30b26154426686d50ac60fdc011895f12c2256c47988370a7e245c17b80d1154228b452f41018daa28142a8856307ee008c24e809310421eec3fc898b0c1a1ff44b0810101a2034c4988a5f15421c645cb8685058e0bdc20a84e287ef281424e87f90f120fda24eca050b9a17ec09d8a050b9a233c56f82b3004617ec24e856715ad154650285cd0aa1138e2718ab289e325242d8809509e11576266855d0b762f9a2d0c49914bd02fe13a80be8b3f195c264455789a2141a267c4cf0aad13de27b84bf0b15154e2678552869b0fd41a6459d838225aa1e4c1bf079110de0a1843684731ab411c42b1900a0ac22ccc6111b8d15a61ae879c8a9b1004360405d85ae0172133c2672111151e0a181988a7b1c943eb45118c5214421d7d297075d0f862c492c4866b0cd41f0452f8e4a246226dc5890a65025626d80948993136c264450f89b61a6a067c50f019d141e28380ce89f313e406744bf897e033a261c4c3019d13f627e80ce89e313c406744ef89de033a291c68f019d130626080ce8a0b1a2c06745018a02033a27fc4ff019d021e04380ce811b023406744f78b86033a268c4d1019d13ce2e780ce895f00ac1dc40ef8fbe03ba0f6c62503d902ce30780b2893b15742ea41bb837e06ea230c5671b12118222fc45f24011216139840a88ef219c79f802a88df1cc439992f90125113e6a48ceb1b4906260c48c6b01f232020c4c0ff02163462098cd9f1a8a03cc67241098b5e16b40c440fd8262113c07e81091a31113e63580f719010eee1fc83ba87bb0f7459243bb87761fd208bcccf022e3b5209bcc991cca3a0477b81371a7910a638786f71d55101e77c87630df21c2477d43e59a82041c66f4157854e055c5d4410d8226043463743dd82260434639420d841a0f741b78dc487bb08346f343bf86f63c7a1c5c8d5044239c43798e7286fb087472343418bc20ed429642358db22992114c2351c1a08a47174235846a087c73242698d0a0bda120c83f03e508461088563019d062616e8240828706f40e0803081b742446614093889e403c04982330b9a06241df409381262ab422781b114d6269c0a18b9505124d14584842103122bec06d837c8313113c0d88a6b06922b3c5ca8b090ee620a40498aad100625844798f87122e033a0a1c093155a113c0d88a6b0b9a269c0c488a306820aec83d8b090286431441482690ef612141c58afb0a7a1faa134c44f036206d453541898126113c0d88a6b134e06d439f843508b1024e22781b114d617344d390d915ba062417b8f87019e024c03f8b09085220a41ee846f159e3cf44af890520d2008c3e08b010b6a17ec93c855b04d22bea1eec44f036229ac86c82328313113c0d88a6b21b2269c2e6852f0465036e0af93590312153402480da872b20c4286434383fa0c740e982bf08a6207c1a1437d804625a450f88fd019d0cde2b480ce86670c7431742bf84ee0afa152c31d0c1e011c12a8505207a0aac15182a50e26152c13b827305e212d48ab854706664c4c092813d161a2e9c0be81670e5210ec886433382ba4232197c5d1019d0c1e1f2845d0b890bee94b8406857f16fc15142398d5618945da823884c71dec4b442398c4a18a430e83bb046508c613b82a2845f098c17b81fb84721dac118822f193505ae12d816a83e71a0401141dd811621120ddc2eb09ed06e623b830682cb1a0c0114131998234bc0798d84823f0124250406185562d1c150405d85da2ea202dc15f02ca148a02ac37b00b500e67c0885880230a3414c8d2b00ba3474053829b1aaa07747e48d4b0c7e12bc35281b90376349c08f82bf00c2243444f8fbd1f1207ec637849d0072005c02a80111a4604c41be83670976356469c807f227e0e440f941fb853206ec693811f03ba3e44197405d85320a6c6aa828d1a5606ec6938083072a017419b8c6e80bb0bec14c81dd1f92020c1748d57051a34ac14d8d550d4a06ec6938d4b095e18fc1ca88a512221c74332889f1f7a0ab408f849d00ba005c0fd8359066634e217dc29903ba3f24041828d1a560a6c6aa86a50376349c6a5863f072a229443e82e50d7a1f643f1859883bb0a640ee81bb1a4d0b161f583dc83bb0d7408fc083053207741468d2b0536355408f839483bb0a6414d8d55051a34ac041839511420b14464841d0fc607746ac42c5851a0a64695829b1aaa0e5444f8fbd055a0fac1f783f11a8e34e47d0839105ca0b9c68e8d5700c219940fd41dd85323e442ce8c6e83770a641468d2b053635542cf8d4707de0b1445088c9037634e417d84f3083a07743ec87e31566166691e8d5885f70bec197c5991ab10bee9b48d2306e234fa0ddcd551a56351c1f7832f0376100c559835f1a7d06ee1f8835d058a227c45088af119210743f18d59070a34fc0dd8d22858b0b141618d5705f63472279c299051a34ac14d8d550c1235643f1859f1a8e0fbc20e88c31f860b142798d568b3f0b7c041459d9a7e08a417b449d81060a647e48d4b007212bc0f58617051a34ac0dc829b1aaa1a94156849d07d60fbc1f88d471a720b9416f83591a3a349c08e80a710ad))))) (q (q (q (ReplayFast.packedGroup 6 0x24444a85890a6a145484381d5011201d432c802b073217dc5d4810d0aca154a086c10d269102460ea801b052601d432c828d03521cc4027855b0b1212dc0b7813b099216342c080230b760e642b384df0d0202440c083bd0f2a252c47384ed09ca01f42668a0a830316240c040918b1a0a340d4802b175e0d8c0d586b3077a02441db4181a0f206040ae815682df01d446c813a828b0cbc2e384c880eb16243fb85950f720a0c08092f90276159c41f802303520146207814a8037013c2c480310276006c03a904f00a205140eb84c90c4e0a640d485950f7216243fb92f90ace20fc011814b06360f3c0b7414b887213ac23a41458b1201d482785950f920a0c08092f9009e159c0d74075827600c4027807526d249647c88fc9112a023617b8685035220fc0bf850f042e06aa03ac0310cb2006c09d804f0b1200ac0ea84c905661cbc87490c707f21a1c1cc856722521ba40d4824100ea0a640468b0c80eb0e640188589054e14d418e82510bd2285c1c68074811b22ec1b1401b8b8204ec018858900360a0c97c87f70f52149c7e482a7063a09441298567080a06a41208a1700eb142c1f2401b8b1202342b7813b0062013c01586590e9248143a7814b035207a406285270532162c0a2808502c2006c03a81a5218244a203ac7e9005605142c4808d0e9e00c490287490ade081c10188ff00ea0cc20d2c031029600ac027813b0b12023490281a903d2031414c85270b160514042826080eb1e1c40581ec803705842c4802b0d0e151c00d81e700ea06943378ffa83d31d3c0188589054e0c74128825303d21afc7b684df11b207d20f4c74f00461a042c4808d0fd2061c0b0815f02c61ddc0f483fd076e3bb20a5c0310b120234902874f0276013c0d48023077a052c2c58527054e094c34081ab9bd20d9c76b414b8b12023497b814b024206a43a783bd06760fa4011813b0062481415b85870ade1a040d59045054e22c4770825301d6365c66d80f31a7d06ae09d804f00560e3408080230062196434083990a222c3426f853d003606aa15bc3e92709086e0908152835f06a42c4803100a20bdc0f58fc90632184c31b86e90532103c26b8f091cf9067635f858901c20cb43b390c70c96449c31b8f63051e0692064c02b0252110489f40898b122102027c58900560e6409d8567009e250414185950de21fdc1ac9265107e17dc12080170352032431384c910b2193404440c983520d640948017003e1f241aa82cd02021bc406486130dd222f420c83bd0532193c20340c9835200ac1dd801b0f0a16c4338808905320aec9c2840f229201f42284089994237ec1bc8e52809f0e64015804f103a137c20086870112172c3a682cd1f4e0fe43bd81291959013e09d83990b1200ac064856f0b822f043ac81af0202013c0ce8fa7257e472400f812b0252146428888d10352008c048853d00361a049c28d0100fa103c22841af81922f042e0856f0e62159c1cc87cb1952008c0d791c9024a4c5c1a4821b006209cc1fa8405142e020418f80ed1b45086e015910b240a238c18b41af880204ec12085670732156c2c484b70a4e146482983ff125e00c41538fc906120c7450b871881931c9c09d80c90cae13243b38017107e10047d340c98b12032465a883f080202247b6847724b1032601881af0a2a1f2413d80c8835f00c4393856702760e642c4821b218e1b2c37482b7112a0aac8228241035e09cc1fa8a1708960c7c78541af8d961c9c1928fa70516007c00b831d05ae02540d742b78b1214741478903034a0ffc3f489331f4d086e3938031064a162401585cb107e0adc20080891eda110c7d3828b018e0a3c17b801f0412025410d434f88da1802164c2c92251023688590f502d1021e046808684db0a3c14c80308313062404941c9863a074c15f86b70e8e12cc21d891483130e6c24940b38c26185c2d180b2822b46a4183410f88da0eba082c4bf13d1021e043802e82070d2408040bf8aea17842f280bf005d03fe2ff810081f317cc0804037806e03fc14e810301f2042c08a8593191103fe08185610ab6158c2678105006e03e46c780ff022a31f2082c31b062611c207fc7030dee36342468d7b01fe45ec6b882c1154d03fe2808d870432095408240f9806e03e438186f70dfa362c14e8dae81f300dc6d887150e0e363c14e8db4806f040c2ad803701f203fc69081111b1e020c128821904ae35b46d887070c7636d46f782910da103fe01b80f90e061bdc37e80ff1b5e3634085c257010503fe37e87030ab6158c01b80f901fe020c0878d1481ff086407f8d8b0a0209546c38105933a359207fc2190496094414882570da235ac68e826d1aed00de2ad810b01fe0d3c69480830dee1bf410c8d1f1a3a0a4414d824d1a26343c68b8d11006e0dbc0fb81c881f3168437b86fd0b5e03e40828c7118de020c148829b049a08640c48c6118d23ff463145af8dfa1bdc3ba8c7d18be321c642808305220a6c1268219031231dc63c826d858209b22d0cc7301f232222c9c6f7190d062663280f918f504c60c48130841f0c74369820f144d155e74383f11db5033e26880ce84ff014c13f4553a26a04ec894866b0cd212ac2ef45518cce00d229fc2a30a560a82271c53b0bf504f609e88de893b1d142c386de88b314142ab430f8a26154a163c2bf03a6) (ReplayFast.packedGroup 6 0x4b667080bd19ba1c2c67187e30cce05a40ed88070fea024a05ecc05017a32cc14e829b18d2325401e8055111a3ecc6f5410598fe32cc3c58cde81c7094c04140c987de344a048c1d7010501ae03580e680eb01d469e40898a76170426440518c26031c0f582f70632014415180890cce19cc11340898112013c04981a9065214143358233082a158c7fc8273085e4b0423a4089809e024c0d4908900461cd436e8ebf0cd6199c20a809080a306a430980c703d6187c027808300a202244b490890dc61062044c0c700a20bdc0d4861303d61de404485050cd61e946e082cf02fa1c02044c779018e020c17b804f012606a430981eb0c3e02242798459097e4cea044c6850ac601fc78d8e4718a600143f18379012a3c7c6f981511291014604182f7009e184c30f80510ef2022406487690b961eb2064c779272d0226282856300fe001419c85d30bf1014617b809303524224011882b0e6a0f4c781404f8036013c0d4802300a2045c04480c90f5e041409680e2820b162401182830dba040439b840f020a2b92096c5890036022406483290ce2013c0118051022e1ebc86384bf09ee161428340e38b12006c04480c90652014401580e30257250497c900b0775038e00d804f00460224028811701921ebc2c4802b01c623fc25f902681c7162400d808901920ca4028804f21d20e6437540c98112014402780230352006c2c4802b010609b410c877d09b63f4483985150a2e413c32b80c9038a0164146824504a2038c8638767196a1bb41c98723095a04041db85571d0a1bdc09b40e38efa12fc1f086810ac63bcc1b88df28193162400d826d09b6413c3be8089009e008c0d480c9218e12fc1f086810ac6391c1bc8df28193006c136877d0b12136c82786570a2a06a43f780c90ac623646ef40c98b12006c13684db209e145401588ff00a21df432b87ef010606a403d858f029e04842af408980a206a400d858900560224064826d04a61df426d9073006219342f085150a2e413c14580e30a4612fc26184ef0fde129403d8723043614e2071c56311b20832064c08900a2045c0d4801b0b1204ac06485230cce158c0c5808c819306a404480c900a2045c09588d703ae006c2c483410e76013c015889307f2038c874815306ea048c1248b5f076e1bb4046412b811203240eb804f003600ac09585630a46224c0718cb48257032402881170352013c00d802b1d4a0ef41db83731d7e32d413380e281931624044873b00a2045c0d4804f00360aac19f80c50ac6186461e83271c32192c39380c906f244a43b390c10b0a374a08bc31b062610ba071c58911fe3e64813408980a2013c01181a90036162417b80830d2648fc1e98089018a468c145861908023f040464089803616243be8fc905550146027801b0b12014418e826d0efa136c82780890b12006c028826d009e008c0d4831d05ee1df47e4803104e6040416b8fd10d06103c1d8837c80a3013c01181a90036162401580e30b2a43b4028815b1126130432d864d0d02158c1df8e4680a3006c2c48595009e4be487687b9050604040158941004606a408b8051081e0ec40a58205020a4352028c64d07760144291411783523f2420c40e3809e008c0d4801b0b12038c17b868906320f4c34182730202045c095864b123e0232095ceb9081e0ec208bc51305721b9417a80d70f5e0c3a071c04f004606a400d858900561cec08b83bd076e0f3c8f0826702c607f409685131fa2038c29680c504d6195c2ba8437025612b41d685ab217d04b621c804f0046006c2c4802b08ea04b428a90e90a5a12fc25b855c825b1ba4194864b08b61b2c1d941178b12013c011801b022e14b42898515025a02341cc8c08825b16248768687103a14b4289873106521b3c19f86810f5e1e5418d894312960d5c23a41178b12006c7b285890e7619ec02786570e5e12dc39880230352006c2c4802b011a14bc333868722523e6440e84fd0a0213bc87487670f2a1fbc39189450b623d6410d88d70636045c57285b706ce15fa046cef508520232048cb4f076102369178ea481132f4c28784be80eb33640798d94809f403400dc01b00ea022404882931f9222547c89369009e023409d409181120bdc0d480750e62006c2c4812d0046024440e856702de0aac04182730202156c1e9926b129624c44ab839902bd05be03a808905ee04b401181a907a61cc4048881d24d6252c44c86830632006c027828f027601fc287824306ca3a720afc40f09ad04b60c08075009e16240bc874f0ab21d3441f84010d0e151c2f18567029e174c4658375035226b40d28e3121de3eb4714815f02420f340bd84a70dea03a4888844e811304b404480918ace1a1c3e385e300ea006c887819c811302240d4804f02de0c7404841a5834a389c1af8e32834b0dbc1b28ed881230e642b38090830306a4027807a82df01d4044804f0b120aac39d80c50a3a1fa40d4802b00f63c842f688bb11c64bda096c83f00ea1d3402785590e9e02240d48547115a0b2a048ca17080a38a2044c01b0526024444a883f00ea02245d7858900360a4c04885350a2617a444a908703aa19640d4804f025a0ef409d8241270a0fa40d5412d80560214017812d027e431c3b384f50e4605f2044c13b00360a4c0488895107e006c1498091112a090400d8293051a)) (q (ReplayFast.packedGroup 6 0x2ae06680bb19ba4c94001800d01550336022865701ee325400d835d06f23c1c2c38c8a8157232443d804504ca02ec07b8169082e06cc09a8c8b024a0e0c2c391108153011405d8cdd01ee32543208ccf02e60fc4992800303a2222c43d88c9082e06cc98c8c8b11b20cfa022c0bb19ba099407b81690182335c06b8c95008a190405e8309180e333c0b983f11032425c442888b111a158c7e188c91e7603c4992841d097a02a406680ab0fba15b4437811a81af03dc64a8cd7008a02ec66e8641003604441ae83831032425c6458885111a158c1548fc31e7633643f084bd19c615dc0af8cdb02a21bcc12f8cdf029a31fc05380d72649057e3d28f7a82231c9c66b80bb19ba03dc64a86410d4a006c088864b0e7a1da43d2857719c627143f086548223335c05d80f719ba336c088815199b6325405e80830de6337c17182e9194a08ac6ee8c7e822303dc64a80bb19ba006c05e8219063a1b842bb86f31e0e1d9439f900b19bd03de05d8cdd017a006c07b8cd700b204445fe86091462094c18e84bf19b6158c3798cd9116a337a088c0f719ae02ec66e80bd053231a432c81bd0d4a099400d8ccf07e23ebc0808c8b070a161c96f87cd0c3e0f1207bc0bb19ba02f414c8c690146006c01f88691f4a242c43185771f8628c40889324817702f414d80bd01760a4465940bb992a02f414e8c69007a028c05d8ccf02e60fc46f5886510c63e5c7e18f7703a102ee64a865101761fbc07b8c9519b618ec05e829d18d209946f58def10c608641158fc3010619cc170810481771c9c0e180bd053a31a405182650ca2006c30e869f0d52337c05d8ca502a2336c37e8cd902be22147e1826f020a1edc1f582e11f8e33520afc6ab0c3a024c01e8965250a0864342835d082a020c7ed823908e60cdc26b41518ca202f40a88fba81771aa466f80bd053a31a405180ba82a31e94254849319c503de05e8c95053a31a405182650ca201543f78cdf0cda329405dcdeb11b615c200dc0bd0fb2006c66d80bb05220a6c32887ed0b660a746598c9519c631a437d803d19be03dc3f78673194a08ac12f896501062214174860718fd03de64a8ccf02e60fc44079284817702f466e80bb05320a346348cb30d4a013c1c08385199e3ebc64540bb817600c206bc0bd180a0fac1f783f119aa333c1b5880d05ce10d42a285f7241902ee66e801b19b602ec3828ce2817730143f480bb0382006c66d80bd0de61c1c66f8cd90d660b74145808304be3dbc339854108ae0ffc0b981a88037192c05e80f701ae006c0a882910a520a6c2d98cb318d201540518cdf02be230c7e18571020a213c652415f992a1f6420d841f07d605cc1bc884b1915054667188710fe625cc26f86af0f8e199c01484ae8037035c07b87a50fda20d466e801b0a1e3f0419b84d719bd006e06b80f70fb202f410c8253192a190485e835d0035035e07b864b017a301406b811902a21e943f687e92252143c30e86670cda0864129831d0916337c6528cd502be02ec147828b18d203d41fd8a170a8631fa0afcc95196605a40fb8527110a073466b4151893e338a08cc7c5106a1cfc16440d781ee02f419b80d710e220d439f911b05220a6c7dd820f19c6117c18e8cb3194a337c41882c11379035e07b84f90c96046406b8ce309be00a43a185050056066206bc0bd010603dc27c8cd70c961f643d287ed1f82035c43a8cdd19be19b4350863f091632943308cd518d20b64172919f196631fc0828c95113e01147c493231eaa12ea08cccd7017a0864129899d192903de66c856309c502f665f80bd01ee337c08c86f919b9046608c8cd90a522f7a08cc119197d053e66c8cdb19ae137414340bd845e02f414f8bde817b336c05e8cbe826f066c245842c825b0fac1f783f119aa333c17c8752817b1c2466e4055992a32cc333814f01ee05443658ce1017a04b409b8c7f055a0b9c66a83ef25e6227c7cb881900aa335c01e852718d102f605e80f682b722344478fb310fa37ac634829d19ba1f8c5b34151996603dc66783f10202100c1738939026e33642b1853081cf325466e864101ee199c6028de503b61acc16e8f6b18d200f40a781d1111622344648f3b02a231fc2a48901016e33641f5870b083a338c3f1880b0ac6338425c859919ae039c27e8ffa82a303dc6f28c69007a337432081d1111a3ecc04f80c2829f32541bd81730d96338209bc12d18fe325407b8667180a32cc0a781690c921aa41908ca502a204dc7fa4151992a0d741bd8173095e1c9c670414f81ee149c66b8083043209346ee8ca4825b03dc3338a23109e0ba42a48f4712c62c8c6e386d314a232cc0b48101102e0fc400f835b199d04461f88cce81ef044407b8cbf0a5233743868ce30632045c17b812d0c9e074c027823301261f8c67087a50e7a0d3c4b4412d80be0bbc12c411181ee32fc66c870f19ba0a7c64a852b0632158c4ce8cd681ef32fc634811119ba0a9c07b870f19b103de3338dc301ee31fa088cc690cce1aa4088814f18fe15247a386ed1966017c29282fd0146335c096803f1f55053e65f80f718d1044665f8c6902223362096ccd509f60a5465982af07de078a05eccd919c204b464a837b017904b64f280e318d20ba47f340bd99c202f466e87e3192a04b46f28cb316ce24844bb8f97055a142409bc2190105) (q (ReplayFast.packedGroup 6 0x23844ad88e711da24bc4a587190d9e285c39f80230b761e543c98771014602940808411013902960e0827908d207745d98466814706a41198469076d028604984b700b2062429285270a32159c01c8169010e1f8c34086f300461cfc20280a311b2167c050856f035208cc1ff807a81471cfc2e58db912a212c404040a18eae167a043c0870d0a1a0417b8023063a1cfc50b84051aba03d40838db51a06027e05b9162810f0c242ad871b125624d447688e9008601dc03f807d05ee0c74043809d885e293423a408784ca156c02a86a701da020424b8d9880b300e42eb4055863615e450589ff099a3044069802305a61cfc2198a12807312dc0058fc9009e015401c855b00b21494293856700df024c0d48233082a114423a85bd00fa133427388e111da2934199842e80b304ec01c4055867e49d432d80590992002c02a8fc903520514292852700de161c2b3873f037a17f415d936b089205fc3d286ff04a20d8c1538275080901be0de89b3027e238c21f806f04a20954153827d086101be82d815704a60e5a02ac00b009e196c02c81451f920ed493a85190bfa25a40b385ed087e06f40ec8232808b10e41eb8a12801b064c23a400b867e196c00681d3096e002c33d80350a1e19ac333873f169e124c17b8563063201fc021895b125e1c6441981b309ad002e32d8059099201143ab8381001a002c08081d30672015413482b500021254662405586720a3417b868500fe334c1f88cba808b196c02c84c9001a002c08081d324ca0dfc17b868506320ce403f8cd3198a0fc41468cba808713a42c884ec801b003432d805903a60cfc264809502c22d62020cec3007b1f8c763400d83a60bdc32d8059028a00347c7833f099201fc3e080010046006e1ec83c6801b051c42c400b8016478c00683b51952196c02c8145037a00bc0b08187010e2d64264400b807a006c00681d3067e0bdc18c80590cb613242b1807f0d0a002c66285250a1e331c94a87571996024a01ec01b001a074c17b80830d2a0cfc03f8001092e007621681ad08a1006e0e99094801f11741ef8968801b0cfc00681d305ee003c03f8000801f06f43e9865b00b21324006801d087a074c28785eb0f961f443ab846109260bdc342801b012601fc2b18319001e149401d808308d6125c21c842d12f611d201dcccb198d00760e987cb0fa217ac24982f70d0a06f400e89690b96118c3ab87b2803b074c17b807f1a01006e1c0837f24c900360e9865b00b2132417b81bd07961f2c3e883b509261a1419c80950f82171c287802312d225248898eff0f0a190c2334001817a000c670800d05360a3414c8cdd196631a431e87e30d4a028c45b8cd7003a333c00d80010076322c35e837f123a3f247c58fc30432094c122932719b632941f58fe107224d9a00ec7e306d20fc420e81a1264d006e05e800d053231a414d8cdd051a32cc0018ce10fc618f47db400d8006338464a837b0c8a02f40068cdd0fc6006c66f86a1003a32cc1478c69007a3ee40e8401d801a337400d8cdf0dee33640018ce1192a0dec05e826502d2149c66b815b1031006e0018ce1192a02f400d8cd505ce020c10c8509003a056c659401d817a006c66a82e70106003466e80e719b6097c3828f9d101a338a00dc00319c2003466e87e3192a0dec32280bd0036020c10c8509217a222c464841d07d60fbc21384251966039c377890104be007400a8f9d0792296200dc00319c21f8c05e82dd05d232cc63f83ef107a0b0a006c0bd052232cc64a800319c20dec322829d18d200f40ad81d0800701141f58003196602f41468c950086322c1bc8041111a3ecc445887b051e31a401e80bb19ba006c061800d013e324c63f857705b6240489d8cdf12da1bd4379838719c6057c66d40458082222c4648003196602f41468c950086322c1bc8417111a3ecc43d828f18d200f4061800d036604d2021c041111a3ecc44288ab000632cc05e828d192a0a3c634803d0382006c60280430cae015c2c388d9008a333c0b980c3013a003404f8c7f00aa0fac13d833d0e3a1d840f884f308ba134428280cf1ff612ac19b80e880ab000c65980bd051e31a41468c95007a01044468fb30086030c04f8c7f05b6027400d8587017601bc66e4043825e01044468f3b1f66222c46488851156000c65980bd051a32541478c69007a02ec66e801b0e62300c6038cd70972242c0618577013a003405280a1013e31fc16d8043008a333c0b9805507d601be480828b19be483c37a86f319c61e9466d4055867a107439087e506ee15f2022c3831e0d010e0018cb3017a0a3c634828d192a00f4020888d1f6602ec061809f18fe3374309864b19b6053c3798dc319bd01060018cb3017a0a3464a828f18d200f405d8cdd0c82242478981d1191608640b9884b04e6020a001c0bb19ba006c13280f7192a05a40228003113e3e5c4848c8b0b0e149c66c86f70e161c1c66f8ce319b61e949078054800702a407b80bb19ba0994001888b0082032c0538503058604149928ca519aa010c09683eb073e007c1c191de8007033405d8cdd01ee3254320890903a2322c001884b07d64c92020c265017603dc0b48c7f015a033439381c3008a014c64a8c0510f602ac1f583ef10963354645804101ae15dc2c08139023a0d6c017806f2419035e029859f067d) (ReplayFast.packedGroup 6 0x17412e409785560a9c0e9809681ab125c75340d3a0460d4a061c10f08da43ca058c34d095901ee3d581e4807300e42b540758822105408081a904f60452039c6670da501c60438569009206a4033909d0281019e142808680a714dc01c82aa806b25249c2400580a60c7403d8035000a0cfc02b80390ac60424264864d05ee0c8c028c063012900160298211063a015c01c805100ce00146b480230d06391c28785011e210016108803500a60c7402b80710a1e1404002821f1e2235d2038c165006a015c108821c80cf014c18e807b00ae084401c8035045200142e585f900ce01c47238e4b1ad21bcc07a862a80e3015c029831d00f6084401c8035045200142e585f900ce01c414e8073046e088473240739b5603d46a7407187160872033c501227a1e8c84e809480a30564029403580a60b8402b80350ac6133c16a403580a60b5c16f81bf00f60c7402b8075053a00d403383f70a0201cc080810f0186067a01ac05300ea0a7416b82df063a015c028810100e61934336803500ae014c16f82d700ea0a74028810100e613f403840739e0a0fbc7478e8d0de63a42038c0570bf5014602b800500a601d414e82d705be01ec18e840301621304062828100e246441a2805080e3014c16f82d7080601d414e81bf00f62dec17d83b900e601c439580890b6102c6029831d056901d602982d705c201ec18e8057007205a432980b123da0fdc03a40c983b220e2058c05305c2015c267803905ae05a4329807b063a01d493a91a480eb16fc16b82df05c206fc0988005016234a4080873909ae121c03a40b18192001203dc04d00a60c7402b82f70986158c5b7405380ae00e4029809b00f601340738ca280f700e404d805300f6089a04bc273046501ee02b809b0652025c069807b00a600e4058861f041214fc10c83c101ae019c92a8039057e162413985db024e1cfc59940b180ae034c029821900f60f0404b8039057e06fc22e80b100ce0ee410a85730b6203c422040b18b5a169427840978136014c01c81fa80f7015c04d832900a600e406a807b0a56017203dc053013602c406a820b0432015c069807b09fe051404b407b80ae026c0698053043202c430f803901aa082406b86750cee16c429f80390bb60484094807a81af00e42ba85db0a7d035601c82268163026c0298039044e00e402b809b01a60afc0df832901fa035426f85210161026e06b8057201a026c0cf40d780ae014c10c850f09fa17ea04dc0530432026c02b80d3011217ea04dc73f0a1e130a029c05701a600e415f80d700a60c041f983050c360bdc0888259009a140489e878f01ee0414186809b035104162b78587014a04743469089020a0e1a08ec3b91f3221e4138411181ae00e40b5405380ae034c0848053009a4cca029c11100a64cca088c05700720aac150829705e21b9a084c0571f0101ee1c3807a820b04a486087ee81ef16042c1808681af015c01c80e701fa035a073c053009a0a8417686e681af03dc06b81bf00ae034c01c82bf05ee08040ff83b90ae6039c084853f04ea00bc0828123127d042601c82bf037e08041dc857305560a8413a8273020a4c4c28f4105810e1fbc1b08387035103de06b803901ee03f6175853e81ef00e407b8053009a0a8417680fc81ef06fc25a40f184ea14fa073c0390e5a1c9444383890351035e0df805701a600e415f842101ae0bdc0fe820101aa129c1e5869481af035c10082f681af10840df805701a600e415f83b901aa0bdc0fe81ff09a609cc20183cb06a209fc15040d587be1d02069c6530c9a0ca2066c2e306d9030e0ec85d8817b104426b40bb82da16c43c18262815b282c0d98474815715e40d980a9885e1b6423a407b80f606a202bc0570275029e18f8da280d7115403540a3838206ea02ec05d0541028650b8c42810f37041c781a880af00e402b85d680b31264216405780b2162418480590ab600e425b887100ae028418e82f70d0a01fc021895b11ce24bc4a580a30e3202943fb87f50bee20fc2f180230b7600c42b3808709ae02541ec89490eda1e6a052c59f0eba013a051c81d09be449c3fb874f0991028602c88710612156c25b804f0ace00a450b802309be198c2dd8681125624d449788ed11d2241404e84e5008606cc49d84cd00ee282c8188ac880af00e4029816900ae013402c88710612156c25b804f0ace00a401184df0d02021c0418a170cc624bc44e9052810f0b5c16c831d05ba0bdc28789e7045a01be24584d680b3024c2ad8039096e016418481890a4a149c2b381690382021c3f187e500de0bdc041868500fe0b7413b82d904e60e94021810112b6239c208892f12962b9438c84c5098e135c1ef873f1036008c28783db21320e8c0848451012a40a2037c093096e01640c485250a4e159c01c8169010e1f943ee87e304ca0c242ad831d0142028c011873f142e101405280a7099a285c0c4842f085610e406a82d313922d0c216842109021db4233828917ae01ba053c49707c9029650b8475154e2bf4219885112c2229c49882d10e3207bc93040a3896e1a0489c857b11e224bc38c86cf142e0274208810104f209ec23480a315ee06c453284c50b39028e34084cd0a9e1ec43b88a9e8143016418e8093096e062429285270ace00e40b480870fc60c242ad8077009a095c04f80a10086)))) (q (q (ReplayFast.packedGroup 6 0x15c02d805f04aa091c1cb86ff00e246ec24e817b02fa03643388301060610841e180cb016a12143dc812700e6119c5f18ad080e71054851843880e316240a98149030644640ca83cd060101860ae936b027e16c40a484f480b709cc19a404b863a0e749ac80438d3209d401740338b1216fc2fb80490312024c35d80770ace04ec2ad82f70d0a0c6438d892b126a122447480270e7e00cc41b85b5008602544a78ae51596113458140498042003c4a4404389421dec02481248067024c4cb847515fa003c22689491592047c04a40278ab604ec34286bb0b12062418c871b125e241449a88e90bee159c01185210b762e245cf92ab099646dc564400780ea0054012858903121aec03b8567027615bc00380230a4206dc2dd8681004e0bdc91d831918b223942378af6804f178c2b985a70b7e0214045831d073a120c5cd878d017e0f54021825500c1001e03a80150b7e162409d800700960a5414d80270d32034a013c2f7012a1a1418c918f0aa230fa003c73f0ae616942d385a900ea005401285890126159c09d9117009205f402d8483000e07e410483b3068604042488095072e018c01980bd004d001e03a8573027600540129117009216942d3817d00b6120c39f85e50bc6001c2428389094e1e94021867302d60c7417382f70d0a312a02dc02103821a6404a40438b4a169c33c90fb07ed001e2d285a700ea0054012911702fa0d74024873f0ae60ab42c481890b7e1aec03b85670276156c0e184912586120c1cb82b107d609cc333867b05ee0254003831900c61c6c49a88e90086009c8ce889f1f2e206460e8035892e135a013cc1301ea305a012c5bf0b1204ec19c8019063a003c01280270b4a15cc24182010cf21e344b4845301a5009e2c485bf02760064007802506720c742fb8189006a005c024804b00be03f4013873f04b642848ef82eb09361362013c13b067217dc2c485bf0032003c01a804b063a017c0128521014605aa012c13b06720c7400c85f704aa017c13a80710f4a073c8948035129e21da00ac5f700ea16fc2c485670276009419c8019001e009c02d8255006a0054024894f00e21e943e7402780ea16242df813b004a006400781170a36159c0138073187e1a04011873f116a0282039c1170bee159c09d8035002a012c8b1813300be0fec87580811b163614340850d063d009e2c485bf027600640078339022e17dc0c480930d76159c2ad824b0536009c01a80150092253c8b180710f9e1cfc45a8a170e2e24ac476809d082a10440d48101060e1d5433c85ad13d611ec04080a6804f0a6c09d8339049616242df8019001e15bc2b9823f090622d443b8067002a01c2012c5f700ea16fc2c486bb00ee159c09d80250b52169c2d285e30bca016c06a808304960a440c1802702fa22d42188383047e102c23f405b822e01cc0858c430152125c61d4025822e17dc03a8589031216fc35d85670276156c04380850116009433d825504ae1c6c02f839d1256027c02d88ed0102027424b8d82804b04ec2b380750b1216fc2fb80870116021408b818901261aec03b855b01aa0a44013873f08621e7c50b80250e2e458c49588ed013a105420881a90202077494b934517d21032013c1170312008c0da85bb0d02020407688e51b2e125c23a4025804e009408b85890312024c28d86bb0ace04ec02b855b0e7e1ecc50b87310e2e24ac49688ed07ce027420a84110352040411280c91952032c3dc93770fce17bc57b40d5822e16240c486bb0ace04ec2ad80d50d02008c39f88b5142e3aac38b849701ae24aa06ac1170b12062435d871b125623b406a809c810f045c17b807b01061a141ce8d35001e03d44a48d8b1dba025203ac5670276015c29a90870bc201d408e82f70d0a0c64090807b010e020c8b18d3501ea362a043c13b00ae14d42f08075023a04842e6851511f2411407b812280f748ec03d87a502c205ec043804b012903de40e813b05ee1a142e680570a6a178447c80770ace156c3138cf7107e1cc401185bb01ee063c0968949012a012415d90d1025104b62dd876d0253036c093d02d08e903de155804701ee02547d18184824b252404a4123824646a423f4123801e252404a8049009605a41398555046504864698074823b01d446980750b9a015c29a908711f2159c073831d054e0aac13981d30213013c11940e7811602142f091631a6e039c2028925101605dc35840e78102458c04b80a9036208d452c4097822e363c12881691ada366c0e0916d06de039a03ac057210e159c09d8339021201d4027889510e2074c12082ab063a458c50b84051b6203d46ab407582760ce4084801900ae14d428a85e1210e23e482285670126062404b85f7001e00d40238049129e012c18e824b02d2458c03887cf0e7e22d450b80751b36358c24b817508a101d6040842b03463f2c03a410984aa095c155409781260ce4084831d012d042600c8339022e04248b1810f0856045401186810822105477f8101035206445d941158e7e172c22e8a17080a1ed4768410f9b66043c340850d0809042604081090bfa36cc088c5cb03e5043e6db8db30de636ea00cc02100324e12084c063270a0054074410581d2177c010800e81fb09cc18e805e81ef013c1c2862681e3169c58640e783ba06a206bc8ed0139030e13980c280bb) (ReplayFast.packedGroup 6 0x242ca893d008d002600385a30002015c82288f9027600d401f8025002a0044004804792d2159c62d80ec8013001c09d80570b46411447c8001007e005400487a70f3e3fec2b380ea8087168c15581d70c9e077c32c82f7009e1a140208092807f168c01f82db04e602cc084403f854e05a418e82e50c9e078417b840900fe1a140808051062100d630985490446370c17482a6804b185489d82a7012205a200ac13b000e009432586150002168c00a81d702d20aac18e913b0c26370c02b80430ace027c0768f191622285a012c0070b4600540eb82ab063a015c44a8093008619746af810b020e1e4200ac057112a024c00080070b46010c17b80150c9e1964909868301ba008a00ac2ab02d20b6c04140118eb6013a000c057000e168c84385350ace04ec008816904ca0aac47c80430ab6005417b831d0446000401281b300aa00cc2e688d31a6e285c073808126c1009602b8011000e168c000865d0e62159c155801505ee0c7411190870a6a04ec021842b015202740878da926c235b46d8809711de1b8412084511eb2366c04981750af9000600385a300220aac00a82f7063a159c09d805700861a440858023004a000424b842f182211d200ac13b000e168c00881690556015c47c90450c2e086404182d904e6069c08080150c96143c2ca873f012610640d49125130e0ce407d841100b1005600385a3002205a41558219010609cc08082d902761a1403f856700ae002430b8613008600d46428db31b42005419c84f50bee122c1f6801700b236448db835a806b03d409b8d46802b001c2d1801102d20aac10c808304e6040416c813b0d0a01fc2b380570012185c3098043190a36cc6d08339012a13d42fb83ed01ee007c05d835b1b21004602b80070b46075c32782f7006a0a3409d80830d0a0ab400880f51b4e36bc00a8d7e806b001c0ef804f0126075c17b86590c9e168c09d86850632010200ac03f26a5003e04180470129001e00780070ace04ec02b8015004a0c7408381131a621384086803507321cfc894866d0dc617c411940358c6230241ee84d7092e34b2012c13b00f201f410c856700ae010c2ad80250066285c202803509aa012a021c81d112a062201ac025022e010c01182b301261c64024892b155e08f401a404b820e3532024c7190a9e24ac80f8afc8087009408b85bb0d02198c4978905127600d42a78b9d15f900d64ff9031153d00ce1cc873f072a008c0d88033182227fc0da8a588067282c0da8a64804b045c04e80a9085e114447688f30b9a41ec49589611f36119c3318bab00461cfc21c4015801e001c2b3813b002a19ec01281190e7e024c0c491290cda00cc000849708ea153c2174033863a1b8c08084130be206a2012c567004a3024202831d0c6100962b3813b00ae009418e83dd09ae125c00040258cf6045c50b8cc918e633bc071803f193a0004323849706de11d41f18439085e133441087d4802b003c0038567027600541cc873f0312008c3408c6f021a340407a831d0bee321407681b5038e00940558cfc804b03b460588fb1016339c7fd842301d609e46e34015801e001c09d80150312009468081110bf90096003800f002a024c2b38969004a22d418e839d0c6201745d486e903aa074c8d380b90352416425a8415088d009609d8007001e009433f801512d217dc049856700660c7402e83dd03a6039426b4033801e0864003856700ae285c1ee8c73181a03d4644803305360a4464e8def197900ce29a90870a2a03ac010845d1ff5009600a89690ace043418e88b5142e33f200ac5670276015c44a8241021a0c7450b840519f9003e00385670276015c17b807f0d0a003c2c4889510e220fc2878c6f004e0552007c13b000e159c2ad8189001e024c17b868500fe009439f85cb0bfa00d400a815518dd005617b831900fe1e942a887a30002011400a8033092e03d426b8c72806b0bdc18c807f0196009c3d285510f4600040228015006703bc24b892b203211d2013c2f70d0a01fc95e808305ca0ba4673806f19f9009617b807f0033085c000400f831204ec17b868500fe001c2b380570b9a003c28792db181631bc01381b50a6a421c07a8515020a3212007c18901260bdc18c813b0d0a01fc00385670ab61cfc007871b0e321b3c50b84d70d761f8c2088101000205fc13988b10029003e469813b0ace001c0c4817f025e24b47ac892b0e7e024c17b807f00ae3f7482d8001074206a4112800f0f4a154400a84890fb6125c23a843913e6119a00ac0351a11003e1cb8731092e15f457240078276001c00788d30671003e00380750b1206242df86bb00ee159c09d800f022e234c00c8115004616ec34088e50159003e00380750b1206242b3813b0ab60bcc18e839d012601dc011868111a6003c0d486b502021ef42088451029606b4251842c801f008c2dd83bd0e6a1e544a588e71986105423a400780ea16fc2c485f7002a009400380490066022c18e839d001e1484025813d0085012e2c481a902ce25540ec8334801f01d42c485bf002a00940038033063a0e74007808b0bee01242b380570e7e012c030802f00b64cfc13a8b970942058c5b0847d27121d141e8805e80b701d42c485bf0bee001c0248015004a00cc18e839d0116159c007804b00c200bc0d4873f0312024c28d86bb0276)) (q (ReplayFast.packedGroup 6 0xc004861d0cd2199c336800d0ea2008c0078347083a231c7cb80110432148c2b18ebb03963862008c00d009e00040a185890d86014c0628003001219a4333866d0ea2008c00780310c3a0d1c30982f7011a015400d400f83a6182417b808d095a006a006c0010b12014c062804f0c321fd400590ec8013000c000858900a603140a180090c32193c44940098006013c3a8801122520cfa001c5890286013c0008329000604ac22b851510be001e005852c80071624000832900a6045c062804f0d86050c3378671201a21c401184050f5e3dcc29d806b019e152c2d84001800200ac17b800d0012001c2948567027600543428003009e00a4438923b142e101476240038002024c001802b05ee003400480150a5204ec0078161003e173400388d30032060c17b86851a864da40ef803500f6010200cc0030002234c01582f7001a002400a85290276003c0b08069018e0fdc2e68567000e017c1138f5b0a1e1cfc3d18a17213d0036001800100560bdc06080c7018a015c2ad830904da0a3c0c485670276020c00c8095003a00340df83ab005d00760158001018e04ec2ad805700060c24136828f0312159c04180c50032025407485f50369006600f802102c2006438990288033058481482f701820fdc006c68500fe024c00680430822200423a8ae5099a16d419588eb12b621cc497811b0e32034436784d7037210b2006c685007e003423a842d099a25ec068843910ba0094016400d807e06c4245841514ca06a4266880101f2299c52e85b501320cac01188e10e7e394453640038056000c041802b02760ce400a82f6800704ec000802b05ee0024136809303120a641478529018e015c03f83390032159c19c82f700fe1a142e5873f003a00cc0138cfb0fba1f8c67f8003092e01140068451126e119a019c07f25b6303c3c887a1200201b200ec5cb0bfa1cfc19c82f700fe1a140138c9b19f600743f1804b19fe06a41b78002804f1e944f48066803b0ce4013841123aa007200cc01905ed00ae0008529018e01440c48567027600ac01e80230d0200cc023845108ea286451f81ad11ce10e4216894b038e33cc2334047863a183c18d81b3110206c458f89f8806701440c48567027600ac01e8047022e008c0558663125623b404e81b30065011e08b80230d0225a44408a17080a3b44798807d0216342a01ec02b0276159c00080510312030439f803d0126156c02381b31416284c4ff84cd0695011e08b809308a211d4215843900fa415c459403d8e7e00ac09d85670002014404981890a52031c062831d0c1e011c0d48043082a114423a84390f7624dc23384410079011e0008529063a183c015813b018e015c0e98225039208c411d91210e8e4e14222402b8276159c028818900ba00ac02c873f0352024c021841508ea10e43dd873f007e011c216846701a201ca02cc73f0352024c2ad8043082a10bc23a8439099a1eec5a1871f08ce040c18f402b80ba06a409d856700a2024c0c4855b004616ec34087350056045c02c87950f260f3c2cb8475085602a442e40598056045c01181710276159c02881891286252c4768931013a198c0198a168057000402e80510056173406388d312d2059c05781870002014402e81a90126159c4698969036a0c7406380c5010a03a4209805880bb000402b88010b9a05c409d856700a214a406380c5027a10fc01781c3037e183c1d4879917d20c7440b8033116a26144c084791356103471b40518ace014402780010a5204ec438811701fe013c0148023063610e43e1814a80a3013c0e9800104da017c1ae87d9043214a4062805700a218642a687510022159c09d88710482101450b805b1c3a191c0e6888b111e232443e805d1d861074894861d068d017635e869f0076107202dceb51c2e3adc0e5864103190146028804f000214a40148567027621c40118475183210e2028c051000209b4294804f03a608c40a18057122a115c32e848e80a3013c000852901fe09b40e9823100be050c06380c50052159c09d88710046302402d82a5049e0c140d988810b9a0144042802f0aea0c34860845680b7126c17585f080b3030c080405581620402028c3eb0799012e232810080931d54080404796c20402021c3eb046500fe86c8100807b4c14080403b87d60a2a012c46d02010026004801584320004294813b00fe1a1418c92bd0a1e0acc049803b0f4a2182004c2190002031c29480c500ae156c03b80090126013c1ae813b0ace21c40148339012a1a14287802309be0c642e6801f00ca01a40318c3f1d663b0c2d8863f0eda005401287b90d4603c435e8197058a248a012c14b07b206c4245859b14d900562dd868510e24d1431a8d37020210847a1873101b611d457e83d91105002609d800900be09cc08082bf00021f640c482190a52031c19c83f7012a0194034816b002a174c18c85670e7e302401287a50f4616c401acc451881009605e8ed0802b0864287400984321f640048001031214a4063829302760ce41fb809506060bfc03280691ba21f6418c8685187e3b0c764803d101a17342d8879f12d1002600080c712a5001e1858315085d00060008057000e168c47c9045027600fc08b8043010600240eb81688013001c02b85a3208a23e4000813b006a00fc08b80430106009400a80b7051a) (q (ReplayFast.packedGroup 4 0xc06f877e8007000402781430b12000c184826d007214cc3be8fc51fa205a428a851701c2413c25b865708ae207439887510e96001c33d82130cd2001401180830076148c2b180a511b2414c00b8049070e24bc48786631036285a003c04f0b120004001826d0a66413c3a885171fa21df401180070ac602943408013009a353c67880f300fe36ac17b831d01d5001e02785890002000c1368533209e1d4401181430a2a115c268877d0986195c28b803902d23f444388089019e001c0028083142e458c04780371b5a3bdc21590431765001e16e84048007162402780010006002419480070fea43b400580cd02d5001e0038589000200241948143009e1d4401184570ce619c4006800f0f5e0c6417b81d302d5003e29d8506801b162400080090652050c027800708ae19cc005816a800f000c2c4804f0002145400382308013000c0a1804f0012199c0068751058e115a006c589028600043fa83a71125002600180010b12013c04d852d209e1d448aa8001009e050c2c486c300a60314001809b0a5a145482784570cd219b43a88023001e1cc4070881d06ba1f6410c85230ac63904004831b217a392c37c82bc801300042c48e41009e0d743ec805b1d763af470c86a11f720732001c0010b12014c062804f0d860d740a187d9022e) (ReplayFast.packedGroup 0 0x92750002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35034 : (runProg 6 (evenMask 217) (s35034,get4 s35034 0) p35034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h22 h30 h56 h78 h92 h94 h102 h112 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u80 := (R u16 Z777 16)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3235,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R (R Z4908 u14 14) u78 78),Z969,Z969⟩,⟨Z1510,Z5978,Z1510,Z1510⟩,⟨(R u49 Z2490 49),Z7289,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z161,Z3463,Z161,Z161⟩,⟨Z1083,(R (R Z5085 u14 14) u78 78),Z1083,Z1083⟩,⟨Z1623,Z6740,Z1623,Z1623⟩,⟨(R u56 Z2645 56),(R Z7591 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3719,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1196,(R (R Z5181 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1879,Z6877,Z1879,Z1879⟩,⟨(R u56 Z2849 56),(R Z7763 u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4134 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1342,Z5402,Z1342,Z1342⟩,⟨Z2195,Z7104,Z2195,Z2195⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z3266 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R Z4953 u22 22),Z993,Z993⟩,⟨Z1572,Z6350,Z1572,Z1572⟩,⟨(R u113 Z2513 113),(R Z7434 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3522,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1142 u94 94),(R (R Z5104 u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u16 Z1642 16),Z6793,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2682 49),Z7640,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1232,(R Z5219 u22 22),Z1232,Z1232⟩,⟨(R u102 Z1976 102),Z6898,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2911 49),Z7836,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z767,(R (R Z4178 u14 14) u78 78),Z767,Z767⟩,⟨Z1398,(R Z5472 u22 22),Z1398,Z1398⟩,⟨(R u107 Z2229 107),Z7147,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3303,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,Z4999,Z1009,Z1009⟩,⟨Z1588,Z6478,Z1588,Z1588⟩,⟨(R u49 Z2529 49),Z7468,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3586,Z247,Z247⟩,⟨Z1161,(R (R Z5126 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u102 Z1769 102),Z6821,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2769,Z7677,Z2769,Z2769⟩⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,⟨Z1283,Z5274,Z1283,Z1283⟩,⟨Z2025,(R Z6998 u92 92),Z2025,Z2025⟩,Z2972⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4474,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1419,Z5549,Z1419,Z1419⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z7192 u92 92),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1040 u92 92),(R (R Z5063 u14 14) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1607,Z6716,Z1607,Z1607⟩,⟨(R u49 Z2576 49),Z7511,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z344,Z3652,Z344,Z344⟩,⟨Z1180,(R (R Z5148 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1853,(R Z6846 u92 92),Z1853,Z1853⟩,⟨Z2830,Z7709,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z547 107),Z3884,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1309,Z5327,Z1309,Z1309⟩,⟨(R u56 (R u8 Z2059 8) 56),Z7036,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,Z2993⟩,⟨⟨Z928,Z4600,Z928,Z928⟩,⟨Z1435,Z5695,Z1435,Z1435⟩,⟨(R u109 Z2322 109),Z7246,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3241,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R (R Z4912 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1516 u94 94),Z6006,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2496 49),(R Z7401 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z177,Z3491,Z177,Z177⟩,⟨Z1093,(R (R (R Z5089 u14 14) u22 22) u78 78),Z1093,Z1093⟩,⟨(R u30 Z1627 30),Z6745,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2652,Z7611,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z365 8),Z3737,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1201,(R (R Z5192 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1885,Z6881,Z1885,Z1885⟩,⟨(R u56 Z2853 56),Z7805,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4144 u14 14) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5419 u22 22),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R Z2202 u110 110),Z7112,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u56 Z3273 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,(R Z4959 u22 22),Z997,Z997⟩,⟨Z1576,(R Z6410 u92 92),Z1576,Z1576⟩,⟨(R u113 Z2517 113),Z7441,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3543,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1146 u94 94),(R (R Z5109 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z6800,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2708 113),(R Z7648 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5225,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u102 Z1985 102),Z6965,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u113 Z2930 113),Z7841,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4184 u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1403,Z5510,Z1403,Z1403⟩,⟨(R u107 Z2234 107),Z7155,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3092⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,Z5026,Z1019,Z1019⟩,⟨Z1592,(R Z6558 u92 92),Z1592,Z1592⟩,⟨(R u113 Z2549 113),Z7475,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3602,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1165,(R (R Z5131 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1781,Z6826,Z1781,Z1781⟩,⟨(R u102 Z2779 102),Z7681,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z505,Z3861,Z505,Z505⟩,⟨Z1290,Z5292,Z1290,Z1290⟩,⟨Z2032,Z7015,Z2032,Z2032⟩,Z2978⟩,⟨⟨(R Z904 u22 22),Z4512,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1423,Z5570,Z1423,Z1423⟩,⟨(R u112 (R u107 Z2273 107) 112),Z7200,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3380,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1063 u22 22),(R (R Z5070 u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1611,(R Z6721 u92 92),Z1611,Z1611⟩,⟨(R u113 Z2603 113),(R Z7530 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3658,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1184,(R (R Z5155 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1860,Z6860,Z1860,Z1860⟩,⟨(R Z2834 u120 120),Z7726,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4052 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1314 30),Z5339,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u112 Z2080 112),Z7076,(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z2997⟩,⟨⟨Z932,Z4652,Z932,Z932⟩,⟨Z1439,Z5716,Z1439,Z1439⟩,⟨(R u109 Z2326 109),(R Z7252 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3185⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3255,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R Z4919 u14 14) u78 78),Z984,Z984⟩,⟨(R u30 Z1523 30),Z6050,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u49 Z2505 49),Z7410,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3498,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1125,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1125,Z1125⟩,⟨(R u16 Z1631 16),Z6779,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2669,Z7620,Z2669,Z2669⟩⟩,⟨⟨(R u8 Z369 8),Z3774,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u56 Z1210 56),Z5198,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1889,Z6887,Z1889,Z1889⟩,⟨(R u56 Z2857 56),Z7817,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4152 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1360,(R Z5433 u22 22),Z1360,Z1360⟩,⟨(R u43 Z2212 43),Z7123,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3070⟩⟩,⟨⟨⟨Z35,(R u56 Z3282 56),Z35,Z35⟩,⟨Z1001,Z4967,Z1001,Z1001⟩,⟨Z1580,Z6430,Z1580,Z1580⟩,⟨(R u113 Z2521 113),(R Z7448 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3559,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1150,(R (R Z5115 u14 14) u78 78),Z1150,Z1150⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6806,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2719 113),Z7665,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z469,Z3829,Z469,Z469⟩,⟨Z1255,Z5247,Z1255,Z1255⟩,⟨(R u102 Z1992 102),Z6975,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2946,Z7847,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4248,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1409 u92 92),Z5520,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7164,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3101 u92 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z5046,Z1027,Z1027⟩,⟨Z1599,Z6642,Z1599,Z1599⟩,⟨(R u113 Z2553 113),Z7480,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3613,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1170,(R (R Z5137 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u107 Z1818 107),Z6833,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2790 56),Z7686,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨Z1299,Z5302,Z1299,Z1299⟩,⟨(R Z2043 u111 111),Z7023,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2985⟩,⟨⟨(R Z908 u22 22),Z4556,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1427,Z5635,Z1427,Z1427⟩,⟨(R u107 Z2277 107),(R Z7228 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1068,(R (R Z5074 u14 14) u78 78),Z1068,Z1068⟩,⟨Z1615,Z6727,Z1615,Z1615⟩,⟨(R u113 Z2613 113),Z7553,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z352,Z3683,Z352,Z352⟩,⟨Z1188,(R (R Z5162 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1867,Z6869,Z1867,Z1867⟩,⟨(R Z2838 u120 120),(R Z7753 u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,⟨(R u30 Z1319 30),Z5362,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7083,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨Z941,Z4688,Z941,Z941⟩,⟨(R u30 Z1471 30),Z5772,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7271,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3262 u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z4936,Z989,Z989⟩,⟨(R u30 (R Z1541 u22 22) 30),Z6182,(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨(R u113 Z2509 113),Z7428,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3512,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1133,(R (R (R Z5100 u14 14) u22 22) u78 78),Z1133,Z1133⟩,⟨(R u30 Z1638 30),Z6787,(R u30 Z1638 30),(R u30 Z1638 30)⟩,⟨(R Z2677 u120 120),(R Z7633 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3799,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5207,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u102 Z1970 102),Z6893,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u56 Z2865 56),Z7831,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z724,(R (R Z4164 u14 14) u78 78),Z724,Z724⟩,⟨Z1371,(R Z5454 u22 22),Z1371,Z1371⟩,⟨(R u43 Z2223 43),(R Z7133 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3076⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u112 Z3296 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z4976,Z1005,Z1005⟩,⟨Z1584,Z6446,Z1584,Z1584⟩,⟨(R u49 Z2525 49),(R Z7452 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3579,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,(R (R Z5120 u14 14) u78 78),Z1154,Z1154⟩,⟨(R Z1754 u38 38),Z6812,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2731,Z7673,Z2731,Z2731⟩⟩,⟨⟨(R Z484 u14 14),Z3843,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1276,Z5258,Z1276,Z1276⟩,⟨Z1996,Z6987,Z1996,Z1996⟩,Z2965⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4383,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1415,Z5529,Z1415,Z1415⟩,⟨(R u43 Z2246 43),Z7170,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u92 92),(R (R Z5059 u14 14) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1603,Z6682,Z1603,Z1603⟩,⟨(R u113 Z2557 113),Z7485,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3635,Z340,Z340⟩,⟨Z1176,(R (R Z5142 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1833,(R Z6842 u92 92),Z1833,Z1833⟩,⟨(R u56 Z2797 56),(R Z7693 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u43 Z522 43),Z3880,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1305,(R Z5313 u22 22),Z1305,Z1305⟩,⟨(R Z2048 u111 111),Z7029,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2989⟩,⟨⟨Z923,Z4580,Z923,Z923⟩,⟨Z1431,Z5661,Z1431,Z1431⟩,⟨(R u45 Z2308 45),Z7235,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3415,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1076,(R (R Z5078 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1619,Z6734,Z1619,Z1619⟩,⟨Z2626,Z7565,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z357 8),Z3708,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1192,(R (R Z5175 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1875,Z6873,Z1875,Z1875⟩,⟨(R u56 Z2844 56),(R Z7759 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4126 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u30 Z1324 30),Z5380,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2175,Z7094,Z2175,Z2175⟩,(R u107 Z3033 107)⟩,⟨⟨Z960,(R (R Z4904 u14 14) u78 78),Z960,Z960⟩,⟨Z1505,Z5804,Z1505,Z1505⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z7284,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3236,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R (R Z4909 u14 14) u78 78),Z970,Z970⟩,⟨(R Z1513 u94 94),(R Z5989 u92 92),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2491 49),Z7291,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z165,Z3465,Z165,Z165⟩,⟨Z1089,(R (R Z5086 u14 14) u78 78),Z1089,Z1089⟩,⟨Z1624,Z6742,Z1624,Z1624⟩,⟨(R u56 Z2646 56),(R Z7592 u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3721,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1197,(R (R Z5182 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1880,Z6878,Z1880,Z1880⟩,⟨(R u56 Z2850 56),(R Z7768 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4138 u14 14) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1343,Z5405,Z1343,Z1343⟩,⟨Z2196,(R Z7108 u92 92),Z2196,Z2196⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3268,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z994,(R Z4954 u22 22),Z994,Z994⟩,⟨Z1573,Z6390,Z1573,Z1573⟩,⟨(R u113 Z2514 113),Z7436,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3524,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1143 u94 94),(R (R Z5105 u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1644 16),Z6794,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2686 49),(R Z7644 u92 92),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1238,(R Z5221 u22 22),Z1238,Z1238⟩,⟨(R u102 Z1979 102),Z6912,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u113 Z2921 113),Z7837,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4179 u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1399,(R Z5506 u22 22),Z1399,Z1399⟩,⟨(R u107 Z2230 107),Z7149,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3083⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u112 Z3306 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1015,Z5001,Z1015,Z1015⟩,⟨Z1589,Z6482,Z1589,Z1589⟩,⟨(R u49 Z2530 49),Z7471,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3598,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨Z1162,(R (R Z5127 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u102 Z1770 102),Z6823,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u102 Z2770 102),Z7678,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z499,Z3858,Z499,Z499⟩,⟨Z1284,Z5276,Z1284,Z1284⟩,⟨Z2026,(R Z7000 u92 92),Z2026,Z2026⟩,Z2973⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4476,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1420,Z5550,Z1420,Z1420⟩,⟨(R u107 Z2270 107),Z7194,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u92 92),(R (R Z5064 u14 14) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1608,Z6717,Z1608,Z1608⟩,⟨(R u49 Z2579 49),(R Z7523 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z345,Z3653,Z345,Z345⟩,⟨Z1181,(R (R Z5150 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1856,(R Z6847 u92 92),Z1856,Z1856⟩,⟨Z2831,Z7710,Z2831,Z2831⟩⟩,⟨⟨(R u107 Z548 107),Z3885,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1310,Z5328,Z1310,Z1310⟩,⟨(R u56 (R u8 Z2068 8) 56),Z7050,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,Z2994⟩,⟨⟨Z929,Z4612,Z929,Z929⟩,⟨Z1436,Z5697,Z1436,Z1436⟩,⟨(R u109 Z2323 109),Z7247,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3242,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z981,(R (R Z4914 u14 14) u78 78),Z981,Z981⟩,⟨(R Z1517 u94 94),Z6010,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2497 49),Z7403,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z181,Z3493,Z181,Z181⟩,⟨Z1094,(R (R (R Z5090 u14 14) u22 22) u78 78),Z1094,Z1094⟩,⟨(R u30 (R u16 Z1628 16) 30),(R Z6754 u92 92),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨Z2662,Z7617,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z366 8),Z3756,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u8 Z1207 8),Z5194,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1886,Z6882,Z1886,Z1886⟩,⟨(R u56 Z2854 56),Z7809,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4146 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5420 u22 22),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R Z2203 u110 110),Z7113,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3063⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z3275 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,(R Z4960 u22 22),Z998,Z998⟩,⟨Z1577,Z6418,Z1577,Z1577⟩,⟨(R u113 Z2518 113),Z7442,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3553,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1147 u94 94),(R (R Z5112 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6801,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2712 113),(R Z7649 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5228,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u102 Z1988 102),Z6966,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2934 113),Z7843,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4186 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1404,Z5511,Z1404,Z1404⟩,⟨(R u107 Z2238 107),Z7158,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3095⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1021,Z5036,Z1021,Z1021⟩,⟨Z1593,Z6610,Z1593,Z1593⟩,⟨(R u113 Z2550 113),Z7476,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3604,Z300,Z300⟩,⟨Z1166,(R (R Z5132 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1784,Z6827,Z1784,Z1784⟩,⟨(R u102 Z2780 102),Z7682,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z506 u78 78),Z3862,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1292,Z5295,Z1292,Z1292⟩,⟨Z2035,Z7017,Z2035,Z2035⟩,Z2979⟩,⟨⟨(R Z905 u22 22),Z4514,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1424,Z5584,Z1424,Z1424⟩,⟨(R u112 (R u107 Z2274 107) 112),Z7214,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1064 u22 22),(R (R Z5071 u14 14) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1612,Z6723,Z1612,Z1612⟩,⟨(R u113 Z2604 113),Z7541,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3660,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1185,(R (R Z5156 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1862,Z6862,Z1862,Z1862⟩,⟨(R Z2835 u120 120),Z7727,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4068,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1315,Z5353,Z1315,Z1315⟩,⟨(R u112 (R u102 Z2086 102) 112),Z7077,(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,Z2998⟩,⟨⟨Z933,Z4664,Z933,Z933⟩,⟨Z1466,Z5754,Z1466,Z1466⟩,⟨(R u109 Z2327 109),(R Z7255 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3258 u111 111),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R (R Z4920 u14 14) u78 78),Z985,Z985⟩,⟨(R u30 Z1526 30),Z6090,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u113 Z2506 113),Z7422,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3500,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1127,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1127,Z1127⟩,⟨Z1632,Z6781,Z1632,Z1632⟩,⟨Z2670,Z7626,Z2670,Z2670⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3793,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5199,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6888,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2858 56),Z7819,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4154 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1361,(R Z5443 u22 22),Z1361,Z1361⟩,⟨(R u43 Z2213 43),(R Z7129 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3073⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3291,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,Z4969,Z1002,Z1002⟩,⟨Z1581,Z6434,Z1581,Z1581⟩,⟨Z2522,(R Z7449 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3572,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1151,(R (R Z5116 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6808 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2720 113),Z7668,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1258,Z5248,Z1258,Z1258⟩,⟨(R (R u102 Z1993 102) u110 110),Z6976,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2958,Z7848,Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4260,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1410 u92 92),Z5521,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2242,Z7166,Z2242,Z2242⟩,(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,Z5055,Z1028,Z1028⟩,⟨Z1600,Z6654,Z1600,Z1600⟩,⟨(R u113 Z2554 113),Z7481,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3620,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1172,(R (R Z5138 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u107 Z1827 107),Z6834,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2791 56),(R Z7689 u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z510 u78 78),Z3874,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1301,Z5310,Z1301,Z1301⟩,⟨(R Z2044 u111 111),Z7024,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2986⟩,⟨⟨Z920,Z4562,Z920,Z920⟩,⟨Z1428,Z5637,Z1428,Z1428⟩,⟨(R u107 Z2278 107),Z7232,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3399,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1070,(R (R Z5075 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1616,Z6728,Z1616,Z1616⟩,⟨(R u113 Z2614 113),Z7554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3684,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1189,(R (R Z5163 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1869,Z6870,Z1869,Z1869⟩,⟨(R u56 Z2841 56),(R Z7754 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4116,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u30 Z1320 30),Z5372,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7087,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z957,Z4692,Z957,Z957⟩,⟨Z1477,Z5773,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7278,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3263 u111 111),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,Z4938,Z990,Z990⟩,⟨(R u30 (R (R Z1543 u14 14) u22 22) 30),Z6298,(R u30 (R (R Z1543 u14 14) u22 22) 30),(R u30 (R (R Z1543 u14 14) u22 22) 30)⟩,⟨(R u113 Z2510 113),Z7429,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3517,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1134,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1134,Z1134⟩,⟨(R u30 (R u16 Z1639 16) 30),Z6788,(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨(R Z2679 u120 120),Z7637,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u8 Z376 8),Z3800,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5208 u22 22),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u102 Z1972 102),Z6895,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 Z2866 56),Z7833,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4166 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1383,(R Z5457 u22 22),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(R Z7134 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3077⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3297,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,Z4977,Z1006,Z1006⟩,⟨Z1585,(R Z6454 u92 92),Z1585,Z1585⟩,⟨(R u49 Z2526 49),Z7463,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3581,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,(R (R Z5121 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1755,Z6813,Z1755,Z1755⟩,⟨Z2734,Z7674,Z2734,Z2734⟩⟩,⟨⟨(R Z485 u14 14),Z3845,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1278,Z5267,Z1278,Z1278⟩,⟨Z2017,Z6990,Z2017,Z2017⟩,Z2968⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4384,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1416,Z5530,Z1416,Z1416⟩,⟨(R u43 Z2250 43),Z7171,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨(R Z1037 u92 92),(R (R Z5060 u14 14) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1604,Z6685,Z1604,Z1604⟩,⟨(R u113 Z2558 113),Z7487,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z3637,Z341,Z341⟩,⟨Z1177,(R (R Z5145 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1837,(R Z6843 u92 92),Z1837,Z1837⟩,⟨Z2807,(R Z7694 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u43 Z531 43),Z3881,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1306,(R Z5314 u22 22),Z1306,Z1306⟩,⟨Z2049,Z7030,Z2049,Z2049⟩,Z2990⟩,⟨⟨Z924,Z4584,Z924,Z924⟩,⟨Z1432,Z5662,Z1432,Z1432⟩,⟨(R u45 Z2309 45),(R Z7238 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u30 Z3165 30)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3417,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1077,(R (R Z5079 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1620,Z6735,Z1620,Z1620⟩,⟨Z2628,(R Z7568 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3710,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1193,(R (R Z5176 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1876,Z6874,Z1876,Z1876⟩,⟨(R u56 Z2845 56),(R Z7760 u92 92),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z593,(R (R Z4128 u14 14) u78 78),Z593,Z593⟩,⟨(R u30 Z1325 30),Z5384,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2176,Z7095,Z2176,Z2176⟩,(R u107 Z3035 107)⟩,⟨⟨Z962,(R (R Z4905 u14 14) u78 78),Z962,Z962⟩,⟨Z1506,Z5840,Z1506,Z1506⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z7285,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R (R Z4910 u14 14) u78 78),Z971,Z971⟩,⟨(R Z1514 u94 94),(R Z5990 u92 92),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2492 49),Z7292,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z175,Z3488,Z175,Z175⟩,⟨Z1090,(R (R Z5087 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1625,Z6743,Z1625,Z1625⟩,⟨(R u56 Z2647 56),(R Z7593 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u8 Z363 8),Z3722,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1199,(R (R Z5190 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1882,Z6879,Z1882,Z1882⟩,⟨(R u56 Z2851 56),Z7803,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4142 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1353,Z5416,Z1353,Z1353⟩,⟨Z2197,Z7110,Z2197,Z2197⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 Z3269 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,(R Z4955 u22 22),Z995,Z995⟩,⟨Z1574,Z6402,Z1574,Z1574⟩,⟨(R u113 Z2515 113),Z7438,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3525,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1144,(R (R Z5106 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1660,(R Z6796 u92 92),Z1660,Z1660⟩,⟨(R u49 Z2688 49),(R Z7646 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1249 u120 120),Z5223,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u102 Z1981 102),Z6940,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2924 113),Z7838,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4180 u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1400,(R Z5507 u22 22),Z1400,Z1400⟩,⟨(R u107 Z2232 107),Z7151,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3089⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u112 Z3309 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,Z5012,Z1016,Z1016⟩,⟨Z1590,Z6486,Z1590,Z1590⟩,⟨(R u49 Z2531 49),Z7473,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3599,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1163,(R (R Z5128 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u102 Z1774 102),Z6824,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u102 Z2777 102),Z7679,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,⟨Z1286,Z5279,Z1286,Z1286⟩,⟨Z2028,Z7010,Z2028,Z2028⟩,Z2975⟩,⟨⟨Z883,Z4492,Z883,Z883⟩,⟨Z1421,Z5552,Z1421,Z1421⟩,⟨(R u107 Z2271 107),Z7196,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R (R Z5066 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1609,Z6718,Z1609,Z1609⟩,⟨(R u49 Z2588 49),(R Z7525 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z346,Z3654,Z346,Z346⟩,⟨Z1182,(R (R Z5151 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1858,Z6857,Z1858,Z1858⟩,⟨Z2832,Z7723,Z2832,Z2832⟩⟩,⟨⟨(R u107 Z551 107),Z3886,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1312 30),Z5329,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u102 Z2076 102),Z7070,(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2995⟩,⟨⟨Z930,Z4616,Z930,Z930⟩,⟨Z1437,Z5707,Z1437,Z1437⟩,⟨(R u109 Z2324 109),(R Z7249 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3246,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R (R Z4915 u14 14) u78 78),Z982,Z982⟩,⟨Z1518,Z6018,Z1518,Z1518⟩,⟨(R u49 Z2499 49),Z7405,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z182,Z3495,Z182,Z182⟩,⟨Z1122,(R (R (R Z5091 u14 14) u22 22) u78 78),Z1122,Z1122⟩,⟨(R u30 Z1629 30),Z6758,(R u30 Z1629 30),(R u30 Z1629 30)⟩,⟨Z2663,Z7618,Z2663,Z2663⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3763,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u56 Z1208 56),Z5196,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1887,Z6883,Z1887,Z1887⟩,⟨(R u56 Z2855 56),Z7814,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4148 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1358 u94 94),(R Z5421 u22 22),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2204 u110 110),Z7114,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3065⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3277,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,(R Z4963 u22 22),Z999,Z999⟩,⟨Z1578,Z6422,Z1578,Z1578⟩,⟨(R u113 Z2519 113),(R Z7445 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3555,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,(R (R Z5113 u14 14) u78 78),Z1148,Z1148⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z6803,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2714 113),(R Z7650 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3827,Z455,Z455⟩,⟨(R (R Z1253 u72 72) u120 120),Z5229,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z6972 u92 92),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u113 Z2937 113),Z7845,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4188 u14 14) u78 78),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1407 u92 92),Z5518,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2239 107),Z7160,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3099⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1022,Z5044,Z1022,Z1022⟩,⟨Z1594,Z6614,Z1594,Z1594⟩,⟨(R u113 Z2551 113),Z7477,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3606,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1167,(R (R Z5135 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u43 Z1789 43),Z6828,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2782 u120 120),Z7683,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3863,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1293,Z5300,Z1293,Z1293⟩,⟨Z2038,Z7019,Z2038,Z2038⟩,Z2983⟩,⟨⟨(R Z906 u22 22),Z4516,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1425,Z5622,Z1425,Z1425⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7226,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1065 u22 22),(R (R Z5072 u14 14) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1613,Z6725,Z1613,Z1613⟩,⟨(R u113 Z2605 113),Z7543,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3680,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1186,(R (R Z5158 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1863,Z6863,Z1863,Z1863⟩,⟨(R Z2836 u120 120),(R Z7743 u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4076,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1316,Z5357,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7079,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2999⟩,⟨⟨Z934,Z4668,Z934,Z934⟩,⟨(R u30 Z1467 30),Z5758,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7256 u92 92),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3260 u111 111),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,Z4921,Z986,Z986⟩,⟨(R u30 Z1532 30),Z6118,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u113 Z2507 113),(R Z7424 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3501,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1128,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1128,Z1128⟩,⟨(R u30 Z1636 30),(R Z6783 u92 92),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R Z2675 u120 120),Z7629,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3794,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u8 Z1218 8),Z5201,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6889,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2859 56),Z7820,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4156 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1362,(R Z5444 u22 22),Z1362,Z1362⟩,⟨(R u43 Z2214 43),(R Z7131 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3074⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u112 Z3293 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,Z4970,Z1003,Z1003⟩,⟨Z1582,Z6438,Z1582,Z1582⟩,⟨(R u49 Z2523 49),(R Z7450 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3575,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1152,(R (R Z5117 u14 14) u78 78),Z1152,Z1152⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6810,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2725 113),Z7669,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3831,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1267,Z5255,Z1267,Z1267⟩,⟨(R (R u102 Z1994 102) u110 110),Z6977,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2959,Z7850,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4372,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1411 u92 92),Z5522,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2244 43),Z7167,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3103 u92 92)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,(R (R Z5057 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1601,Z6674,Z1601,Z1601⟩,⟨(R u113 Z2555 113),Z7482,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z320,Z3632,Z320,Z320⟩,⟨Z1173,(R (R Z5139 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u107 Z1828 107),(R Z6840 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2795 56),(R Z7691 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z511 u78 78),Z3875,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1302,Z5311,Z1302,Z1302⟩,⟨(R Z2046 u111 111),Z7027,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2987⟩,⟨⟨Z921,Z4563,Z921,Z921⟩,⟨Z1429,Z5651,Z1429,Z1429⟩,⟨(R u45 Z2306 45),Z7233,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z139,Z3412,Z139,Z139⟩,⟨Z1071,(R (R Z5076 u14 14) u78 78),Z1071,Z1071⟩,⟨Z1617,Z6730,Z1617,Z1617⟩,⟨(R u113 Z2616 113),Z7558,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3686,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1190,(R (R Z5164 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1870,Z6871,Z1870,Z1870⟩,⟨(R u56 Z2842 56),(R Z7755 u92 92),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4122 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1321,Z5373,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7089,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z958,Z4724,Z958,Z958⟩,⟨Z1503,Z5787,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7280,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,Z4942,Z991,Z991⟩,⟨(R u30 (R (R Z1544 u14 14) u22 22) 30),(R Z6310 u92 92),(R u30 (R (R Z1544 u14 14) u22 22) 30),(R u30 (R (R Z1544 u14 14) u22 22) 30)⟩,⟨(R u113 Z2511 113),Z7431,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3519,Z194,Z194⟩,⟨Z1137,(R (R Z5102 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u30 Z1640 30),Z6790,(R u30 Z1640 30),(R u30 Z1640 30)⟩,⟨(R Z2680 u120 120),Z7638,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨Z1228,(R Z5213 u22 22),Z1228,Z1228⟩,⟨(R u102 Z1973 102),Z6896,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2893,Z7834,Z2893,Z2893⟩⟩,⟨⟨Z750,(R (R Z4168 u14 14) u78 78),Z750,Z750⟩,⟨Z1385,(R Z5461 u22 22),Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R Z7136 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3078⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u112 Z3300 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1007,Z4995,Z1007,Z1007⟩,⟨Z1586,Z6470,Z1586,Z1586⟩,⟨(R u49 Z2527 49),Z7466,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3582,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1159,(R (R Z5124 u14 14) u78 78),Z1159,Z1159⟩,⟨(R Z1756 u38 38),Z6815,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R (R Z2759 u22 22) u38 38),Z7675,(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨Z488,Z3847,Z488,Z488⟩,⟨Z1279,Z5268,Z1279,Z1279⟩,⟨Z2020,(R Z6995 u92 92),Z2020,Z2020⟩,Z2970⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4410,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1417,Z5532,Z1417,Z1417⟩,⟨(R u43 Z2251 43),Z7172,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z5061 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1605,Z6690,Z1605,Z1605⟩,⟨Z2574,(R Z7502 u92 92),Z2574,Z2574⟩⟩,⟨⟨Z342,Z3639,Z342,Z342⟩,⟨Z1178,(R (R Z5146 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1849,(R Z6844 u92 92),Z1849,Z1849⟩,⟨Z2827,(R Z7695 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z542 107),Z3882,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1307,(R Z5316 u22 22),Z1307,Z1307⟩,⟨(R u56 Z2055 56),Z7031,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2991⟩,⟨⟨Z926,Z4586,Z926,Z926⟩,⟨Z1433,Z5665,Z1433,Z1433⟩,⟨(R u45 Z2311 45),Z7240,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u30 Z3167 30)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3418,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1078,(R (R Z5081 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1621,Z6736,Z1621,Z1621⟩,⟨(R u56 Z2634 56),Z7575,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u8 Z359 8),Z3712,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1194,(R (R Z5177 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1877,Z6875,Z1877,Z1877⟩,⟨(R u56 Z2846 56),(R Z7761 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z606,(R (R (R Z4130 u14 14) u22 22) u78 78),Z606,Z606⟩,⟨(R u30 Z1326 30),Z5387,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2178,Z7101,Z2178,Z2178⟩,(R u107 Z3037 107)⟩,⟨⟨Z967,(R (R (R Z4906 u14 14) u22 22) u78 78),Z967,Z967⟩,⟨Z1507,Z5860,Z1507,Z1507⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z7286,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3239,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,(R (R Z4911 u14 14) u78 78),Z972,Z972⟩,⟨(R Z1515 u94 94),(R Z5991 u92 92),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2495 49),Z7399,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z176,Z3489,Z176,Z176⟩,⟨Z1091,(R (R (R Z5088 u14 14) u22 22) u78 78),Z1091,Z1091⟩,⟨(R u30 Z1626 30),Z6744,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2648,(R Z7594 u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3735,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1200,(R (R Z5191 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1884,Z6880,Z1884,Z1884⟩,⟨(R u56 Z2852 56),Z7804,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4143 u14 14) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5418 u22 22),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2201,Z7111,Z2201,Z2201⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3271,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z996,(R Z4956 u22 22),Z996,Z996⟩,⟨Z1575,Z6406,Z1575,Z1575⟩,⟨(R u113 Z2516 113),Z7440,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3540,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u94 94),(R (R Z5108 u14 14) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z6798,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2694 49),(R Z7647 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3817,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5224,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u102 Z1982 102),Z6954,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2928 113),Z7840,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4182 u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1401,Z5509,Z1401,Z1401⟩,⟨(R u107 Z2233 107),Z7153,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3090⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3312 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z5023,Z1018,Z1018⟩,⟨Z1591,(R Z6538 u92 92),Z1591,Z1591⟩,⟨(R u49 Z2532 49),Z7474,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3601,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1164,(R (R Z5129 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u102 Z1775 102),Z6825,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2778,Z7680,Z2778,Z2778⟩⟩,⟨⟨Z501,Z3860,Z501,Z501⟩,⟨Z1287,Z5282,Z1287,Z1287⟩,⟨Z2029,Z7011,Z2029,Z2029⟩,Z2976⟩,⟨⟨Z898,Z4508,Z898,Z898⟩,⟨Z1422,Z5569,Z1422,Z1422⟩,⟨(R u107 Z2272 107),Z7197,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1062,(R (R Z5067 u14 14) u78 78),Z1062,Z1062⟩,⟨Z1610,Z6719,Z1610,Z1610⟩,⟨(R u113 Z2602 113),(R Z7526 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3656,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1183,(R (R Z5154 u14 14) u78 78),Z1183,Z1183⟩,⟨Z1859,Z6858,Z1859,Z1859⟩,⟨Z2833,Z7724,Z2833,Z2833⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4050 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1313 30),Z5331,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u112 (R u102 Z2077 102) 112),Z7074,(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,Z2996⟩,⟨⟨Z931,Z4620,Z931,Z931⟩,⟨Z1438,Z5710,Z1438,Z1438⟩,⟨(R u109 Z2325 109),(R Z7251 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3252,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z983,(R (R Z4918 u14 14) u78 78),Z983,Z983⟩,⟨(R u30 Z1520 30),Z6026,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2502 49),Z7406,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z187,Z3496,Z187,Z187⟩,⟨Z1124,(R (R (R Z5092 u14 14) u22 22) u78 78),Z1124,Z1124⟩,⟨Z1630,Z6763,Z1630,Z1630⟩,⟨Z2664,Z7619,Z2664,Z2664⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3765,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1209 8),Z5197,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1888,Z6886,Z1888,Z1888⟩,⟨(R u56 Z2856 56),Z7816,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4150 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5432 u22 22),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2206 u110 110),Z7115,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u56 Z3279 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1000,(R Z4965 u22 22),Z1000,Z1000⟩,⟨Z1579,Z6426,Z1579,Z1579⟩,⟨(R u113 Z2520 113),(R Z7447 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3557,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1149,(R (R Z5114 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6805,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2718 113),(R Z7651 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,Z3828,Z459,Z459⟩,⟨Z1254,Z5232,Z1254,Z1254⟩,⟨(R (R u102 Z1991 102) u110 110),Z6974,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2942,Z7846,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z783 16),Z4232,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1408 u92 92),Z5519,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2240 107),Z7163,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3100 u92 92)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5045,Z1025,Z1025⟩,⟨Z1597,Z6618,Z1597,Z1597⟩,⟨(R u113 Z2552 113),Z7478,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3608,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1168,(R (R Z5136 u14 14) u78 78),Z1168,Z1168⟩,⟨(R u107 Z1815 107),(R Z6829 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2787,Z7684,Z2787,Z2787⟩⟩,⟨⟨(R Z508 u78 78),Z3866,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1296,Z5301,Z1296,Z1296⟩,⟨Z2041,Z7022,Z2041,Z2041⟩,Z2984⟩,⟨⟨Z907,Z4554,Z907,Z907⟩,⟨Z1426,Z5624,Z1426,Z1426⟩,⟨(R u107 Z2276 107),Z7227,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z5073 u14 14) u22 22) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1614,Z6726,Z1614,Z1614⟩,⟨(R u113 Z2612 113),Z7552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3682,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1187,(R (R Z5159 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1866,Z6866,Z1866,Z1866⟩,⟨(R Z2837 u120 120),(R Z7745 u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z559,Z4084,Z559,Z559⟩,⟨(R u30 Z1318 30),Z5361,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7081,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨Z936,Z4684,Z936,Z936⟩,⟨(R u30 Z1468 30),Z5771,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2335 45),Z7269,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u111 111),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z4928,Z988,Z988⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),Z6158,(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,⟨(R u113 Z2508 113),Z7427,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z191,Z3503,Z191,Z191⟩,⟨Z1131,(R (R (R Z5099 u14 14) u22 22) u78 78),Z1131,Z1131⟩,⟨(R u30 (R u16 Z1637 16) 30),Z6785,(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨(R Z2676 u120 120),Z7631,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u8 Z372 8),Z3797,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u56 Z1219 56),Z5205,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6891 u92 92),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u56 Z2864 56),Z7829,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4162 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1365,(R Z5451 u22 22),Z1365,Z1365⟩,⟨(R u43 Z2222 43),(R Z7132 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3075⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3294,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,Z4972,Z1004,Z1004⟩,⟨Z1583,Z6442,Z1583,Z1583⟩,⟨(R u49 Z2524 49),(R Z7451 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1153,(R (R Z5118 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1731,Z6811,Z1731,Z1731⟩,⟨(R u113 Z2726 113),Z7670,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z483,Z3842,Z483,Z483⟩,⟨Z1275,Z5257,Z1275,Z1275⟩,⟨(R (R u102 Z1995 102) u110 110),Z6979,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,Z2962⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4382,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1414,Z5525,Z1414,Z1414⟩,⟨(R u43 Z2245 43),Z7169,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3104 u92 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1034,(R (R (R Z5058 u14 14) u22 22) u78 78),Z1034,Z1034⟩,⟨Z1602,Z6678,Z1602,Z1602⟩,⟨(R u113 Z2556 113),Z7483,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z326,Z3633,Z326,Z326⟩,⟨Z1175,(R (R Z5141 u14 14) u78 78),Z1175,Z1175⟩,⟨(R u107 Z1830 107),(R Z6841 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2796 56),(R Z7692 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨Z1304,Z5312,Z1304,Z1304⟩,⟨(R Z2047 u111 111),Z7028,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2988⟩,⟨⟨Z922,Z4568,Z922,Z922⟩,⟨Z1430,Z5653,Z1430,Z1430⟩,⟨(R u45 Z2307 45),Z7234,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3153⟩⟩,⟨⟨⟨Z141,Z3413,Z141,Z141⟩,⟨Z1072,(R (R Z5077 u14 14) u78 78),Z1072,Z1072⟩,⟨Z1618,Z6733,Z1618,Z1618⟩,⟨(R u113 Z2617 113),Z7563,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3688,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1191,(R (R Z5172 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1873,Z6872,Z1873,Z1873⟩,⟨(R u56 Z2843 56),(R Z7756 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z579,(R (R Z4124 u14 14) u78 78),Z579,Z579⟩,⟨Z1322,Z5379,Z1322,Z1322⟩,⟨Z2155,Z7090,Z2155,Z2155⟩,(R u107 Z3031 107)⟩,⟨⟨Z959,Z4732,Z959,Z959⟩,⟨Z1504,Z5800,Z1504,Z1504⟩,⟨(R u112 Z2478 112),Z7283,(R u112 Z2478 112),(R u112 Z2478 112)⟩,(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3265,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z4946,Z992,Z992⟩,⟨(R u30 (R (R Z1545 u14 14) u22 22) 30),Z6338,(R u30 (R (R Z1545 u14 14) u22 22) 30),(R u30 (R (R Z1545 u14 14) u22 22) 30)⟩,⟨(R u113 Z2512 113),Z7433,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3521,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R (R Z5103 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u30 (R u16 Z1641 16) 30),Z6792,(R u30 (R u16 Z1641 16) 30),(R u30 (R u16 Z1641 16) 30)⟩,⟨Z2681,Z7639,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z414 1),Z3811,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1229,(R Z5215 u22 22),Z1229,Z1229⟩,⟨(R u102 Z1975 102),Z6897,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2902 49),Z7835,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z764,(R (R Z4177 u14 14) u78 78),Z764,Z764⟩,⟨Z1397,(R Z5470 u22 22),Z1397,Z1397⟩,⟨(R u107 Z2228 107),Z7146,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3079⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u112 Z3302 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1008,Z4996,Z1008,Z1008⟩,⟨Z1587,Z6474,Z1587,Z1587⟩,⟨(R u49 Z2528 49),Z7467,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3585,Z244,Z244⟩,⟨Z1160,(R (R Z5125 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u102 Z1768 102),(R Z6819 u92 92),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u102 Z2768 102),Z7676,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z489,Z3849,Z489,Z489⟩,⟨Z1281,Z5270,Z1281,Z1281⟩,⟨Z2021,(R Z6996 u92 92),Z2021,Z2021⟩,Z2971⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4416,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1418,Z5544,Z1418,Z1418⟩,⟨(R u43 Z2252 43),Z7191,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1039 u92 92),(R (R Z5062 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1606,Z6713,Z1606,Z1606⟩,⟨Z2575,Z7507,Z2575,Z2575⟩⟩,⟨⟨Z343,Z3641,Z343,Z343⟩,⟨Z1179,(R (R Z5147 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1850,(R Z6845 u92 92),Z1850,Z1850⟩,⟨Z2828,(R Z7696 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u107 Z545 107),Z3883,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1308 30),(R Z5317 u22 22),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u8 Z2056 8),Z7033,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2992⟩,⟨⟨Z927,Z4588,Z927,Z927⟩,⟨Z1434,Z5671,Z1434,Z1434⟩,⟨(R u45 Z2312 45),Z7242,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u30 Z3171 30)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3420,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1082,(R (R Z5082 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1622,(R Z6738 u92 92),Z1622,Z1622⟩,⟨(R u56 Z2640 56),Z7576,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u8 Z360 8),Z3713,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1195,(R (R Z5180 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1878,Z6876,Z1878,Z1878⟩,⟨(R u56 Z2847 56),(R Z7762 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z4132 u14 14) u22 22) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1341,Z5389,Z1341,Z1341⟩,⟨Z2179,Z7102,Z2179,Z2179⟩,(R u107 Z3041 107)⟩,⟨⟨Z968,(R (R Z4907 u14 14) u78 78),Z968,Z968⟩,⟨Z1509,Z5861,Z1509,Z1509⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z7287,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,Z3234⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35034 ok35034)
