import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s38014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16040911047) (lf 801728703997820940) (lf 57349)) (node (lf 1261056275853246472) (lf 3473761) (lf 7674647265562168016932) (lf 1261056275853246472)) (node (lf 26941055115281) (lf 756688308335345688) (lf 26941055115281) (lf 26941055115281)) (node (lf 99135754527527676485877768) (lf 8265096202707324796972) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 40133852274697) (lf 66528306159701) (lf 801728704132038670) (lf 40133852274697)) (node (lf 319523) (lf 1008913529518686238) (lf 8560226092389193351210) (lf 319523)) (node (lf 99517816152213) (lf 92367030124572) (lf 99517816152213) (lf 99517816152213)) (node (lf 131405532717199) (lf 7527109351664846848054) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 112711552835717) (lf 3244301) (lf 6936741465019331723284) (lf 112711552835717)) (node (lf 11879653541) (lf 918841539252813888) (lf 1099005860212736104) (lf 11879653541)) (node (lf 103916399648923) (lf 6420241643651337650206) (lf 103916399648923) (lf 103916399648923)) (node (lf 778329) (lf 950352988990685192) (lf 778329) (lf 778329))) (node (node (lf 114909770817673) (lf 3375413) (lf 936845490254381104) (lf 114909770817673)) (node (lf 97318390243469) (lf 6862963493724590800912) (lf 97318390243469) (lf 97318390243469)) (node (lf 1581121) (lf 6863008542915004121128) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 666607518889443336) (lf 14832804045) (lf 14832804045)))) (node (node (node (lf 1597575) (lf 128108541313192) (lf 738667311950757900) (lf 1597575)) (node (lf 3959676955) (lf 3252619) (lf 9003056033251550101540) (lf 3959676955)) (node (lf 97318390276241) (lf 783709906099617816) (lf 97318390276241) (lf 97318390276241)) (node (lf 8560262142083443769480) (lf 7084387489496965791790) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 92919001325701) (lf 2023543) (lf 6936768483318561112078) (lf 92919001325701)) (node (lf 95119098552453) (lf 1008900885470511148) (lf 7231979457584931782704) (lf 95119098552453)) (node (lf 11437260579116744491030) (lf 954858784151683100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53331750412305) (lf 927841586850152502) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 81605370723237347941498886) (lf 3277077) (lf 8560136008302017871892) (lf 81605370723237347941498886)) (node (lf 90067113590792198824411146) (lf 1008919579315667022) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 33539064504349) (lf 8264952079822667284510) (lf 33539064504349) (lf 33539064504349)) (node (lf 1630359) (lf 116010423418930) (lf 1630359) (lf 1630359))) (node (node (lf 12013723795) (lf 3211583) (lf 1044938478381236284) (lf 12013723795)) (node (lf 61026184060967) (lf 810727105817378832) (lf 61026184060967) (lf 61026184060967)) (node (lf 565315) (lf 7822338313941447966760) (lf 565315) (lf 565315)) (node (lf 843877) (lf 6936714436824497684488) (lf 843877) (lf 843877)))) (node (node (node (lf 4630683653) (lf 7449960527) (lf 7010555458514021908492) (lf 4630683653)) (node (lf 10551960982613777399830) (lf 89619862323216) (lf 8560090982201348735014) (lf 10551960982613777399830)) (node (lf 92487031319406406267060242) (lf 7600923333064909127704) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 59928551661581) (lf 954858786567913518) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 9597722763) (lf 1802428) (lf 8781587005880947834894) (lf 9597722763)) (node (lf 88859811120685952419553314) (lf 864790095440904244) (lf 7231979458684443410482) (lf 88859811120685952419553314)) (node (lf 9076653868811560468630) (lf 864793387331960860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085573265) (lf 954865383637680186) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 7600842271574581174410) (lf 3440927) (lf 855774099891798052) (lf 7600842271574581174410)) (node (lf 8633913991695749628042) (lf 7084234350616960499728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12953559213) (lf 864777997927317534) (lf 12953559213) (lf 12953559213)) (node (lf 14564368537) (lf 950362886877184042) (lf 14564368537) (lf 14564368537))) (node (node (lf 83418980840616371454885892) (lf 3375433) (lf 1098992669026058320) (lf 83418980840616371454885892)) (node (lf 97318524510351) (lf 864770301345923088) (lf 97318524510351) (lf 97318524510351)) (node (lf 125907571875973) (lf 783720901215895596) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 6936777487219280986120) (lf 1925283) (lf 1925283)))) (node (node (node (lf 4764803079) (lf 909361) (lf 7674701295563557027852) (lf 4764803079)) (node (lf 123705863954585) (lf 105564055535644) (lf 792727000153718826) (lf 123705863954585)) (node (lf 64324987412517) (lf 819741997224149020) (lf 64324987412517) (lf 64324987412517)) (node (lf 990904631520952460) (lf 8265006135112823734324) (lf 990904631520952460) (lf 990904631520952460))) (node (node (lf 15944059559941) (lf 3227907) (lf 6272631656766815633428) (lf 15944059559941)) (node (lf 26940786663433) (lf 954870335600754742) (lf 882808888305942588) (lf 26940786663433)) (node (lf 105565197238424) (lf 112158239719452) (lf 105565197238424) (lf 105565197238424)) (node (lf 1744981) (lf 1008911877701107776) (lf 1744981) (lf 1744981))) (node (node (lf 79724190736521) (lf 3195179) (lf 1071947981517602854) (lf 79724190736521)) (node (lf 59927477755949) (lf 6198817656675055681552) (lf 59927477755949) (lf 59927477755949)) (node (lf 106115691405471) (lf 7600833269868454576168) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810635) (lf 6493884492663606050824) (lf 1810635) (lf 1810635))) (node (node (lf 3691241495) (lf 3375445) (lf 6936741473815424745508) (lf 3691241495)) (node (lf 131404458745999) (lf 864774695634042904) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512007) (lf 8264979109117012951084) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 6493893502061884063756) (lf 16443580645) (lf 16443580645))))) (node (node (node (node (lf 90119) (lf 1908841) (lf 936836692819181580) (lf 90119)) (node (lf 88520954912905) (lf 3228003) (lf 7010609514903689986084) (lf 88520954912905)) (node (lf 3288702993) (lf 7084324427007554584600) (lf 3288702993) (lf 3288702993)) (node (lf 128107132035271) (lf 6862999539014284247086) (lf 128107132035271) (lf 128107132035271))) (node (node (lf 79791760605864921497911300) (lf 64328208916533) (lf 1044923084010487822) (lf 79791760605864921497911300)) (node (lf 1368227) (lf 819747502097350696) (lf 6936777509209513541680) (lf 1368227)) (node (lf 12685058197) (lf 837764092583575580) (lf 12685058197) (lf 12685058197)) (node (lf 1071971074416656526) (lf 7379562420672666271798) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 918828891447050372) (lf 3211535) (lf 6567833605142233874452) (lf 918828891447050372)) (node (lf 15637749925) (lf 954870336271843392) (lf 15637749925) (lf 15637749925)) (node (lf 105015911211163) (lf 7822194193255813709854) (lf 105015911211163) (lf 105015911211163)) (node (lf 974919) (lf 950352989259120652) (lf 974919) (lf 974919))) (node (node (lf 7674566190327676371080) (lf 3522869) (lf 1098975076840013872) (lf 7674566190327676371080)) (node (lf 846773498580123812) (lf 774698308798349328) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 4362575921) (lf 8264961092519480180776) (lf 4362575921) (lf 4362575921)) (node (lf 778319) (lf 792721504474628104) (lf 778319) (lf 778319)))) (node (node (node (lf 1335443) (lf 7315742763) (lf 6936723446222775697420) (lf 1335443)) (node (lf 12550627475) (lf 3449251) (lf 6936741474914936373286) (lf 12550627475)) (node (lf 864788446912544936) (lf 8264952076524132401176) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5167996939) (lf 7379562416274619760686) (lf 5167996939) (lf 5167996939))) (node (node (lf 110511187435657) (lf 2023655) (lf 6936777490517815869454) (lf 110511187435657)) (node (lf 99517413499013) (lf 107213927415852) (lf 882802291236175920) (lf 99517413499013)) (node (lf 11437512784544503480342) (lf 837768490630152220) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510223437) (lf 7379562422871689527354) (lf 6510223437) (lf 6510223437))) (node (node (lf 87420906365063) (lf 3424537) (lf 855765300309114900) (lf 87420906365063)) (node (lf 90068884532267569981440010) (lf 116561319755860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 33538661785629) (lf 7822239229252087496734) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288981) (lf 116011631378500) (lf 6510288981) (lf 6510288981))) (node (node (lf 15944596496403) (lf 3440961) (lf 936853186835775550) (lf 15944596496403)) (node (lf 25841409253391) (lf 7822239221555506102288) (lf 25841409253391) (lf 25841409253391)) (node (lf 1613893) (lf 8265096200508301541416) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 6567788562548890320904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)))) (node (node (node (lf 11074084997) (lf 16040911055) (lf 792710507479302156) (lf 11074084997)) (node (lf 88521357615247) (lf 783715955561054232) (lf 8560136018197622521894) (lf 88521357615247)) (node (lf 102816619585683) (lf 7822320290746845429784) (lf 102816619585683) (lf 102816619585683)) (node (lf 100344827939109294114947084) (lf 7527091336166825705524) (lf 100344827939109294114947084) (lf 100344827939109294114947084))) (node (node (lf 10403045515) (lf 2015422) (lf 765699907515662356) (lf 10403045515)) (node (lf 96218610196615) (lf 927848737702264884) (lf 9002866889763781591090) (lf 96218610196615)) (node (lf 12953510057) (lf 102262634922012) (lf 12953510057) (lf 12953510057)) (node (lf 123709085524113) (lf 7822320312737077985344) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 9346855575561) (lf 3178789) (lf 90170691780644) (lf 9346855575561)) (node (lf 26941055131661) (lf 711647907975233552) (lf 26941055131661) (lf 26941055131661)) (node (lf 35738356244535) (lf 8265060166213724373022) (lf 35738356244535) (lf 35738356244535)) (node (lf 778333) (lf 1044928579018317866) (lf 778333) (lf 778333))) (node (node (lf 99516071190661) (lf 3539273) (lf 134151156957292) (lf 99516071190661)) (node (lf 131403519221927) (lf 8265042144118633463824) (lf 131403519221927) (lf 131403519221927)) (node (lf 8412634141899923931268) (lf 810742498980167724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 7674692286165279014920) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 9597689991) (lf 893009) (lf 9002947933666353479692) (lf 9597689991)) (node (lf 106113677861009) (lf 123158389325852) (lf 7674647268860702900266) (lf 106113677861009)) (node (lf 64325524299797) (lf 927828389891653660) (lf 64325524299797) (lf 64325524299797)) (node (lf 61028331806735) (lf 8265042163909842763828) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 24740957888517) (lf 3293443) (lf 7010501419716539875348) (lf 24740957888517)) (node (lf 57727649128485) (lf 107214598504502) (lf 8781695117560772362300) (lf 57727649128485)) (node (lf 67624193466427) (lf 1008922871206674460) (lf 67624193466427) (lf 67624193466427)) (node (lf 102762974726248130400632852) (lf 918844283200045128) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 97316511015049) (lf 3326251) (lf 846770199171924010) (lf 97316511015049)) (node (lf 59926403915789) (lf 6346436645261274316816) (lf 59926403915789) (lf 59926403915789)) (node (lf 12953575599) (lf 6641611585233067819048) (lf 12953575599) (lf 12953575599)) (node (lf 1663131) (lf 6124958618387998687240) (lf 1663131) (lf 1663131))) (node (node (lf 12282175639) (lf 3490133) (lf 765702103854563364) (lf 12282175639)) (node (lf 8781505959783715618958) (lf 6346391613663047041048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1646665) (lf 7600923344060025405484) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 6124985642184786214924) (lf 16443547813) (lf 16443547813))))) (node (node (node (node (lf 1106053) (lf 66527500509225) (lf 6125057699778824273932) (lf 1106053)) (node (lf 10805780617) (lf 3178861) (lf 9002857874867945439268) (lf 10805780617)) (node (lf 91880723694654925561987088) (lf 7822194189957278826520) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 128107668906181) (lf 8264952088618760306734) (lf 128107668906181) (lf 128107668906181))) (node (node (lf 84122371432583) (lf 13724918087123332661300) (lf 6493992582353198022670) (lf 84122371432583)) (node (lf 29140078370853) (lf 1008913530189774888) (lf 801737497943359536) (lf 29140078370853)) (node (lf 16443154581) (lf 927836086473162780) (lf 16443154581) (lf 16443154581)) (node (lf 44535523156041) (lf 8265006136212335362102) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 25840603766799) (lf 3408145) (lf 792714905525813268) (lf 25840603766799)) (node (lf 128104984289417) (lf 1008913531800387648) (lf 128104984289417) (lf 128104984289417)) (node (lf 855787295844155546) (lf 6715398556030482104350) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1777875) (lf 116009215361044) (lf 1777875) (lf 1777875))) (node (node (lf 7674638256168252833928) (lf 3506487) (lf 936846589766008882) (lf 7674638256168252833928)) (node (lf 846773498580074636) (lf 7822203192758487072784) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 106115691421857) (lf 837761897721184296) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517712) (lf 936836692550746120) (lf 12986944728738600517712) (lf 12986944728738600517712)))) (node (node (node (lf 872488965) (lf 16040943787) (lf 6567806579146423091212) (lf 872488965)) (node (lf 10478020865789331144716) (lf 3187075) (lf 6567833615037838524454) (lf 10478020865789331144716)) (node (lf 864788446778294416) (lf 8264961083723387158552) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 13758980235) (lf 8265006131814288850990) (lf 13758980235) (lf 13758980235))) (node (node (lf 7379382255801213173892) (lf 8121131113) (lf 7010609502809062080526) (lf 7379382255801213173892)) (node (lf 8412490009117514285188) (lf 1008901984982138926) (lf 1044931877821808688) (lf 8412490009117514285188)) (node (lf 12282388631) (lf 1008905279020367900) (lf 12282388631) (lf 12282388631)) (node (lf 53331750363153) (lf 8265006138411358617658) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 113810124972175) (lf 3375389) (lf 9002947938064399990804) (lf 113810124972175)) (node (lf 102815948431499) (lf 123158389522528) (lf 102815948431499) (lf 102815948431499)) (node (lf 11658630518499183001628) (lf 7822257243650597011486) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 6510288969) (lf 134154579869812) (lf 6510288969) (lf 6510288969))) (node (node (lf 29139004497941) (lf 3178821) (lf 1098982773421408318) (lf 29139004497941)) (node (lf 61026049810447) (lf 7822257235954015617040) (lf 61026049810447) (lf 61026049810447)) (node (lf 97926681079912863791333380) (lf 6715398563727063498796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 6936741458422261956616) (lf 1876163) (lf 1876163)))) (node (node (node (lf 13221601413) (lf 7449976937) (lf 7010564465713276665868) (lf 13221601413)) (node (lf 105014031999119) (lf 1008913529116033048) (lf 1044926380263669798) (lf 105014031999119)) (node (lf 8929043885775664726162) (lf 7822347312344609701912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 7084387492795500675124) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 13624500363) (lf 991329) (lf 855771900063236116) (lf 13624500363)) (node (lf 8486322024707362447522) (lf 1008905279020490804) (lf 936846586276347954) (lf 8486322024707362447522)) (node (lf 12953493657) (lf 954868679756480540) (lf 12953493657) (lf 12953493657)) (node (lf 1008921229322158224) (lf 7822338327135587500096) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 44531361898505) (lf 3309861) (lf 792724804620124198) (lf 44531361898505)) (node (lf 59926403964965) (lf 819734300642738192) (lf 59926403964965) (lf 59926403964965)) (node (lf 35738356211743) (lf 8265096195010743402526) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 1098994318964588586) (lf 761883) (lf 761883))) (node (node (lf 954846693886673028) (lf 3490125) (lf 6567788577942053109796) (lf 954846693886673028)) (node (lf 96218744414351) (lf 8265060158517142978576) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302198343) (lf 7527091331768779194412) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 7674728314962298044424) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 13355835527) (lf 663601) (lf 1071933684510982156) (lf 13355835527)) (node (lf 864779649745617040) (lf 878300893987373086) (lf 7674692304856976687146) (lf 864779649745617040)) (node (lf 11363716799950764785684) (lf 774711497837576220) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 100949364644900102929432590) (lf 918833288083767348) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 738671709997269012) (lf 81000834017453136196747268)) (node (lf 11342766245) (lf 954870335869190202) (lf 1098982770468552766) (lf 11342766245)) (node (lf 94905178124558541550665770) (lf 6420223629252828135454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510330671253) (lf 8265096220299510841420) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 114910844559503) (lf 3359023) (lf 1044928582776586282) (lf 114910844559503)) (node (lf 90673421238059478307602444) (lf 7084306408210998558736) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12819325111) (lf 783718702192640040) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 720657313366704136) (lf 6510321741) (lf 6510321741))) (node (node (lf 12282224791) (lf 3473751) (lf 7010555471708161441828) (lf 12282224791)) (node (lf 26941189365777) (lf 7084261376612771282968) (lf 26941189365777) (lf 26941189365777)) (node (lf 57729796874311) (lf 7527172396562072010796) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 6936642381429482881036) (lf 7047274567) (lf 7047274567))))) (node (node (node (node (lf 1597573) (lf 128108541542600) (lf 6936714439023520940044) (lf 1597573)) (node (lf 7969714099905612644488) (lf 3482023) (lf 8560226089090658467876) (lf 7969714099905612644488)) (node (lf 106114751783081) (lf 6862972505321892069400) (lf 106114751783081) (lf 106114751783081)) (node (lf 8560262142083443769540) (lf 7527091332868290822190) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 110511187370119) (lf 16443547829) (lf 7010510423617259749390) (lf 110511187370119)) (node (lf 88255274378863047984037892) (lf 819749701120606252) (lf 7674692308155511570480) (lf 88255274378863047984037892)) (node (lf 134702322458773) (lf 810743593928343580) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750412361) (lf 8265060179407863906358) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 43432789794827) (lf 3358995) (lf 7674647256766074994708) (lf 43432789794827)) (node (lf 32438747504683) (lf 1008916280780783688) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738222026805) (lf 8264925058224903012382) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728711) (lf 116009886548010) (lf 1728711) (lf 1728711))) (node (node (lf 10134659219) (lf 3506491) (lf 1098976176351641650) (lf 10134659219)) (node (lf 26941189349391) (lf 7084360451406527102992) (lf 26941189349391) (lf 26941189349391)) (node (lf 12953559217) (lf 8265006128515753967656) (lf 12953559217) (lf 12953559217)) (node (lf 1013430876934635680) (lf 1098966279136378888) (lf 1013430876934635680) (lf 1013430876934635680)))) (node (node (node (lf 1409392645) (lf 7315742765) (lf 765688909715030028) (lf 1409392645)) (node (lf 85837127663780156267462668) (lf 3277185) (lf 792724801130463270) (lf 85837127663780156267462668)) (node (lf 92484965266054652776169490) (lf 8264979098121896673304) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1679437) (lf 918829989548884014) (lf 1679437) (lf 1679437))) (node (node (lf 1138699) (lf 16443482301) (lf 7674701296663068655630) (lf 1138699)) (node (lf 30239724216359) (lf 878301994975412276) (lf 7010609522600271380530) (lf 30239724216359)) (node (lf 16577454263) (lf 918834384642424860) (lf 16577454263) (lf 16577454263)) (node (lf 123709085573325) (lf 8265060181606887161914) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 113811198828687) (lf 3490077) (lf 765702107344224292) (lf 113811198828687)) (node (lf 6862972516324592599178) (lf 6420151563962208682000) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12685107381) (lf 7527136360068471586846) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 950352991003951142) (lf 5973286937) (lf 5973286937))) (node (node (lf 46731190509573) (lf 3293509) (lf 1098986071956291652) (lf 46731190509573)) (node (lf 91277957943850287122169894) (lf 7527136352371890192400) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 125907840344261) (lf 7527055302971760164908) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 7010555456314998652936) (lf 1892547) (lf 1892547)))) (node (node (node (lf 7231862348606289805445) (lf 909417) (lf 7674692288364302270476) (lf 7231862348606289805445)) (node (lf 855771900802154638) (lf 107212585238552) (lf 6936768498711723900970) (lf 855771900802154638)) (node (lf 33538661834789) (lf 1008889887468552216) (lf 33538661834789) (lf 33538661834789)) (node (lf 990906280989769924) (lf 7379562419573154644020) (lf 990906280989769924) (lf 990906280989769924))) (node (node (lf 42332338626571) (lf 211114286383168) (lf 87970863218708) (lf 42332338626571)) (node (lf 1384489) (lf 878304194132918326) (lf 7674701321951836094524) (lf 1384489)) (node (lf 105565331554472) (lf 109959216431132) (lf 105565331554472) (lf 105565331554472)) (node (lf 1745107) (lf 8265069192104676802624) (lf 1745107) (lf 1745107))) (node (node (lf 44533509398537) (lf 3227943) (lf 882796797167697958) (lf 44533509398537)) (node (lf 33538393350181) (lf 918813493921284112) (lf 33538393350181) (lf 33538393350181)) (node (lf 34638576082975) (lf 6641602578033813061672) (lf 34638576082975) (lf 34638576082975)) (node (lf 614427) (lf 1044951124644003900) (lf 614427) (lf 614427))) (node (node (lf 954862087250813060) (lf 3440975) (lf 747687705345048612) (lf 954862087250813060)) (node (lf 131403384971407) (lf 954842293893496848) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302181895) (lf 819749698234925100) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 8781587002582412951560) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 1122313) (lf 16443662515) (lf 738678309348737038) (lf 1122313)) (node (lf 8265006124671624741008) (lf 864777994370547742) (lf 9002857878166480322602) (lf 8265006124671624741008)) (node (lf 12148170901) (lf 837761893560287260) (lf 12148170901) (lf 12148170901)) (node (lf 131405666967751) (lf 8265096207105371308084) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 112711552835723) (lf 3227913) (lf 8560036929110215540756) (lf 112711552835723)) (node (lf 128104984289447) (lf 107214866939962) (lf 9003056057440805912656) (lf 128104984289447)) (node (lf 105016045559987) (lf 7084306415907579953182) (lf 105016045559987) (lf 105016045559987)) (node (lf 8117540287063797563540) (lf 954876378753957966) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 97317584773261) (lf 3195187) (lf 801737501433020464) (lf 97317584773261)) (node (lf 103915460059301) (lf 756683910288834576) (lf 103915460059301) (lf 103915460059301)) (node (lf 12819292335) (lf 7527082322370501181480) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 6936642379230459625480) (lf 6241755165) (lf 6241755165))) (node (node (lf 10330573011789929414664) (lf 3318163) (lf 8781442902787499622436) (lf 10330573011789929414664)) (node (lf 3288719401) (lf 6346436649659320827928) (lf 3288719401) (lf 3288719401)) (node (lf 57729259970569) (lf 8265060173910305767468) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 738678309214519308) (lf 16577798375) (lf 16577798375)))))) (node (node (node (node (node (lf 90117) (lf 16040911015) (lf 846764700271607820) (lf 90117)) (node (lf 10268893333) (lf 3514795) (lf 8560090981101837107236) (lf 10268893333)) (node (lf 3288703017) (lf 6420241640352802766872) (lf 3288703017) (lf 3288703017)) (node (lf 99135754527527676485861384) (lf 954857687056285740) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 40134926016521) (lf 66528306045013) (lf 855771899660582926) (lf 40134926016521)) (node (lf 352291) (lf 89620801847326) (lf 936842188229836842) (lf 352291)) (node (lf 134702322573477) (lf 783720896249823260) (lf 134702322573477) (lf 134702322573477)) (node (lf 131405532684431) (lf 7822257256844736544822) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 774698310208405636) (lf 3260685) (lf 7010528441314304147476) (lf 774698310208405636)) (node (lf 97318121808009) (lf 927847087293972544) (lf 97318121808009) (lf 97318121808009)) (node (lf 103916399583387) (lf 6641602572536254922782) (lf 103916399583387) (lf 103916399583387)) (node (lf 729159) (lf 950373879711924232) (lf 729159) (lf 729159))) (node (node (lf 114910844559497) (lf 3391797) (lf 1044931881311469616) (lf 114910844559497)) (node (lf 103915728511117) (lf 7084324422609508073488) (lf 103915728511117) (lf 103915728511117)) (node (lf 35738356260913) (lf 7379517376979811090472) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810645) (lf 738678308946083848) (lf 1810645) (lf 1810645)))) (node (node (node (lf 1204363) (lf 128108407095464) (lf 8781388846397831544844) (lf 1204363)) (node (lf 10671579283) (lf 3375481) (lf 1098968476817391652) (lf 10671579283)) (node (lf 106114751766673) (lf 6715425574329711493144) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560262142083443753096) (lf 7822257252446690033710) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 110511187370117) (lf 8121147447) (lf 7010555459613533536270) (lf 110511187370117)) (node (lf 125905692598437) (lf 1008900880973979692) (lf 7674701315354766327856) (lf 125905692598437)) (node (lf 11437512784544503578662) (lf 1008901980485435420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5436465169) (lf 8265096208204882935862) (lf 5436465169) (lf 5436465169))) (node (node (lf 81605370723245044522893318) (lf 3293461) (lf 9002857866071852417044) (lf 81605370723245044522893318)) (node (lf 90068884532267570048622626) (lf 113262784872526) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 33539064438813) (lf 810734802398773278) (lf 33539064438813) (lf 33539064438813)) (node (lf 2023575) (lf 116011094507580) (lf 2023575) (lf 2023575))) (node (node (lf 12013756563) (lf 3350935) (lf 103364831313980) (lf 12013756563)) (node (lf 34637904994319) (lf 6863008529720864587792) (lf 34637904994319) (lf 34637904994319)) (node (lf 1614019) (lf 8265060171711282511912) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 7674584199774221926408) (lf 876645) (lf 876645)))) (node (node (node (lf 4630814725) (lf 7449731119) (lf 7231916387398939181068) (lf 4630814725)) (node (lf 10551960982613777399822) (lf 107212048367632) (lf 801732000385220646) (lf 10551960982613777399822)) (node (lf 102816619602099) (lf 7822284261949826400280) (lf 102816619602099) (lf 102816619602099)) (node (lf 100344827939109294114947140) (lf 1008901982096457774) (lf 100344827939109294114947140) (lf 100344827939109294114947140))) (node (node (lf 10403029131) (lf 16376365244) (lf 8781695092272004923406) (lf 10403029131)) (node (lf 88859811084653856798556166) (lf 864790088998453300) (lf 7674701316454277955634) (lf 88859811084653856798556166)) (node (lf 12953510069) (lf 918836583665713180) (lf 12953510069) (lf 12953510069)) (node (lf 123709085556937) (lf 1008908579166224442) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 7600842271574581174406) (lf 3473695) (lf 882795697656070180) (lf 7600842271574581174406)) (node (lf 1417261) (lf 7822104113566684741648) (lf 1417261) (lf 1417261)) (node (lf 12685058221) (lf 7822320294045380313118) (lf 12685058221) (lf 12685058221)) (node (lf 15101272265) (lf 950363986388828202) (lf 15101272265) (lf 15101272265))) (node (node (lf 83418980840616371656237060) (lf 3408201) (lf 127554087125096) (lf 83418980840616371656237060)) (node (lf 131403519221931) (lf 7527172381168909221904) (lf 131403519221931) (lf 131403519221931)) (node (lf 117111747289221) (lf 6715425585324827770924) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 7674647250169005228040) (lf 1990851) (lf 1990851)))) (node (node (node (lf 2617368583) (lf 893033) (lf 855760902262603788) (lf 2617368583)) (node (lf 106113677910161) (lf 107215269134364) (lf 9002803834970951778346) (lf 106113677910161)) (node (lf 64324987412501) (lf 864777994168942620) (lf 64324987412501) (lf 64324987412501)) (node (lf 990906280989720716) (lf 864790092555223092) (lf 990906280989720716) (lf 990906280989720716))) (node (node (lf 24740957921293) (lf 3252619) (lf 6493992585651732906004) (lf 24740957921293)) (node (lf 57727649128487) (lf 1008906383028650038) (lf 8560226102284798001212) (lf 57727649128487)) (node (lf 1531963) (lf 954876376337989660) (lf 1531963) (lf 1531963)) (node (lf 64327135043605) (lf 7600977402648716738632) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 88520417992845) (lf 3244331) (lf 1098969579281874982) (lf 88520417992845)) (node (lf 59926672416781) (lf 7084261372214724771856) (lf 59926672416781) (lf 59926672416781)) (node (lf 12953575611) (lf 7822194198753371848744) (lf 12953575611) (lf 12953575611)) (node (lf 1810587) (lf 7674476113383164837896) (lf 1810587) (lf 1810587))) (node (node (lf 10268893331) (lf 3391829) (lf 7010528450110397169700) (lf 10268893331)) (node (lf 7010555477762724118670) (lf 954846689523630104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893165191) (lf 837764096744439852) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 7010402336126691033100) (lf 15638241477) (lf 15638241477))))) (node (node (node (node (lf 155659) (lf 8121032777) (lf 1044923083876270092) (lf 155659)) (node (lf 10805780629) (lf 3309923) (lf 7674692301558441803812) (lf 10805780629)) (node (lf 4362477609) (lf 7379472332187444281368) (lf 4362477609) (lf 4362477609)) (node (lf 128106595147913) (lf 7084360467899201519662) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 79791760605869319544422404) (lf 13724918087124272316468) (lf 87970460565518) (lf 79791760605869319544422404)) (node (lf 1400995) (lf 837761900606865448) (lf 7010564485504485965872) (lf 1400995)) (node (lf 16443220149) (lf 864785690750451740) (lf 16443220149) (lf 16443220149)) (node (lf 1071971074416623758) (lf 7527136373262611120182) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 918828891648401540) (lf 3244303) (lf 6936768486617095995412) (lf 918828891648401540)) (node (lf 128104447385737) (lf 1008911876090232867) (lf 128104447385737) (lf 128104447385737)) (node (lf 102816351084699) (lf 8264916051025648255006) (lf 102816351084699) (lf 102816351084699)) (node (lf 581655) (lf 950352989393338382) (lf 581655) (lf 581655))) (node (node (lf 7674638247921714299016) (lf 3359031) (lf 846774597218435122) (lf 7674638247921714299016)) (node (lf 792728653582860428) (lf 6641611572038928285712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1441187619047702576) (lf 819747499211669544) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778271) (lf 801728703729385480) (lf 778271) (lf 778271)))) (node (node (node (lf 1597587) (lf 7449960491) (lf 8560036924712169029644) (lf 1597587)) (node (lf 12550627467) (lf 3473785) (lf 7010528451209908797478) (lf 12550627467)) (node (lf 797232803100295312) (lf 810731503863889944) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 7181295691) (lf 7527136368864564609070) (lf 7181295691) (lf 7181295691))) (node (node (lf 110512261177481) (lf 2023607) (lf 7010564466812788293646) (lf 110512261177481)) (node (lf 125906229436549) (lf 819750800632234030) (lf 8560226095687728234544) (lf 125906229436549)) (node (lf 93696104730988573316399126) (lf 864790088797028380) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53331750395921) (lf 7527136375461634375738) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 96216999387271) (lf 3473689) (lf 9002866873271107174420) (lf 96216999387271)) (node (lf 102816082665643) (lf 123153356161059) (lf 102816082665643) (lf 102816082665643)) (node (lf 95507501207548606221221916) (lf 8264961087021922041886) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 5973385289) (lf 116012436684880) (lf 5973385289) (lf 5973385289))) (node (node (lf 29139004465171) (lf 3506497) (lf 1044939577892864062) (lf 29139004465171)) (node (lf 61026049810471) (lf 819734305072136208) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734412161093) (lf 954855488033030184) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 6936723444023752441864) (lf 1892581) (lf 1892581)))) (node (node (node (lf 13221568645) (lf 16040911023) (lf 8781442889593360089100) (lf 13221568645)) (node (lf 105014166282395) (lf 878304192119652376) (lf 846767996659007526) (lf 105014166282395)) (node (lf 133603213631667) (lf 8265042148516679974936) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344827939109294114897932) (lf 7822239241346715402292) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 11476787339) (lf 1949886) (lf 792721505279934484) (lf 11476787339)) (node (lf 100617059360903) (lf 954870335466537012) (lf 8560172053591711318066) (lf 100617059360903)) (node (lf 12953510041) (lf 900825483422728220) (lf 12953510041) (lf 12953510041)) (node (lf 1008921229322191048) (lf 8265042170506912530496) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 26939175854093) (lf 3195173) (lf 1071946882005975076) (lf 26939175854093)) (node (lf 59926672416811) (lf 756683904920027152) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738356244527) (lf 918821193455861790) (lf 35738356244527) (lf 35738356244527)) (node (lf 761939) (lf 1044951123436044330) (lf 761939) (lf 761939))) (node (node (lf 117108257235077) (lf 3391821) (lf 1099009161700474990) (lf 117108257235077)) (node (lf 105015240155279) (lf 900799098364952592) (lf 105015240155279) (lf 105015240155279)) (node (lf 8412670170696942895236) (lf 6863008545114027376684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 8560136001704948105224) (lf 1876069) (lf 1876069)))) (node (node (node (lf 11208302727) (lf 892977) (lf 1044912086612508684) (lf 11208302727)) (node (lf 123705863905425) (lf 10939727900) (lf 8560090984400371990570) (lf 123705863905425)) (node (lf 64324987297813) (lf 954849988058529820) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465414) (lf 900818889574252596) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 42334217805837) (lf 3318163) (lf 7231862348601457147924) (lf 42334217805837)) (node (lf 57727112224777) (lf 864793393975787578) (lf 1071960072790048828) (lf 57727112224777)) (node (lf 33539064487979) (lf 116556286296092) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974708232082422267924) (lf 8265096218100487585864) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 114908697059465) (lf 3375405) (lf 855777398426681386) (lf 114908697059465)) (node (lf 59927477723149) (lf 6641584550441164013584) (lf 59927477723149) (lf 59927477723149)) (node (lf 12953575583) (lf 6715398561528040243240) (lf 12953575583) (lf 12953575583)) (node (lf 120960373571738) (lf 6936615357632695353352) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 10671546515) (lf 3539285) (lf 9002776810074652622884) (lf 10671546515)) (node (lf 1450033) (lf 6420178589958019465240) (lf 1450033) (lf 1450033)) (node (lf 44535120453701) (lf 7822284272944942678060) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 6272559594774731063308) (lf 15369543845) (lf 15369543845))))) (node (node (node (node (lf 1138821) (lf 108807751456828358694338600) (lf 6272631652368769122316) (lf 1138821)) (node (lf 119307817394313) (lf 3244397) (lf 8560145024297365651492) (lf 119307817394313)) (node (lf 97318524526761) (lf 8264916047727113371672) (lf 97318524526761) (lf 97318524526761)) (node (lf 128106595131529) (lf 810743598491795502) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 92918464454791) (lf 16443662549) (lf 8560027918612425900046) (lf 92918464454791)) (node (lf 29139809902597) (lf 92369916461096) (lf 9002812845468741419056) (lf 29139809902597)) (node (lf 103915996881045) (lf 954857684640038940) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750412365) (lf 864791192066850870) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 43432789811215) (lf 3440913) (lf 9002803822876323872788) (lf 43432789811215)) (node (lf 15637749897) (lf 105564055994432) (lf 15637749897) (lf 15637749897)) (node (lf 846779546229620890) (lf 6862972508620426952734) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1777863) (lf 950352989795991572) (lf 1777863) (lf 1777863))) (node (node (lf 1204243) (lf 3522871) (lf 1044932980823097394) (lf 1204243)) (node (lf 1433647) (lf 8264925050528321617936) (lf 1433647) (lf 1433647)) (node (lf 12953575601) (lf 7379562412976084877352) (lf 12953575601) (lf 12953575601)) (node (lf 123709890896033) (lf 1044923083607834632) (lf 123709890896033) (lf 123709890896033)))) (node (node (node (lf 1409359877) (lf 15772246187) (lf 6936741460621285212172) (lf 1409359877)) (node (lf 10478164980977407000588) (lf 3219847) (lf 6936768496512700645414) (lf 10478164980977407000588)) (node (lf 1466419) (lf 819738703118647320) (lf 1466419) (lf 1466419)) (node (lf 15772278987) (lf 864786794020339758) (lf 15772278987) (lf 15772278987))) (node (node (lf 7379454313395251101828) (lf 13872496543863466164312) (lf 8560136005003482988558) (lf 7379454313395251101828)) (node (lf 8412526037914533249156) (lf 1008913530592428078) (lf 8781695110963702595632) (lf 8412526037914533249156)) (node (lf 16577388723) (lf 98964099989532) (lf 16577388723) (lf 16577388723)) (node (lf 5436416017) (lf 864793391090106426) (lf 5436416017) (lf 5436416017))) (node (node (lf 113811198713999) (lf 3391773) (lf 1044916484659019796) (lf 113811198713999)) (node (lf 129205167038635) (lf 684626310076760080) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115557187757) (lf 8264979101420431556638) (lf 106115557187757) (lf 106115557187757)) (node (lf 8120967257) (lf 950352990869733412) (lf 8120967257) (lf 8120967257))) (node (node (lf 46731190542357) (lf 3195205) (lf 1044942876427747396) (lf 46731190542357)) (node (lf 34637770711055) (lf 8264979093723850162192) (lf 34637770711055) (lf 34637770711055)) (node (lf 97926681115941660810297348) (lf 6862972516317008347180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 7674611221371986198536) (lf 1876131) (lf 1876131)))) (node (node (node (lf 11074183301) (lf 909421) (lf 8560090967907697573900) (lf 11074183301)) (node (lf 720663361889681550) (lf 83570937061400) (lf 9003056034351061729318) (lf 720663361889681550)) (node (lf 8929061900174174208146) (lf 927825094175735832) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912724033677) (lf 7527109350565335220276) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 7453250302387237781643) (lf 991297) (lf 882793497827508244) (lf 7453250302387237781643)) (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 9002947954557074407474) (lf 8486285992611741450374)) (node (lf 12148088985) (lf 1008911876090232860) (lf 12148088985) (lf 12148088985)) (node (lf 1008921229187940496) (lf 8265060184905422045248) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 44533509398543) (lf 3326245) (lf 801732003874881574) (lf 44533509398543)) (node (lf 33538124898317) (lf 837748699420655632) (lf 33538124898317) (lf 33538124898317)) (node (lf 35738356146207) (lf 954849990474891294) (lf 35738356146207) (lf 35738356146207)) (node (lf 680011) (lf 855780691794182192) (lf 680011) (lf 680011))) (node (node (lf 954862087250813074) (lf 3539277) (lf 6936723459416915230756) (lf 954862087250813074)) (node (lf 131403384971431) (lf 918813496874467344) (lf 131403384971431) (lf 131403384971431)) (node (lf 6912811079) (lf 7600878308063751618604) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 8560172030501967134728) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 11208417415) (lf 1990771) (lf 1098955282677858316) (lf 11208417415)) (node (lf 1008894837821472912) (lf 878304192522305566) (lf 8560136020396645777450) (lf 1008894837821472912)) (node (lf 11363716799950764670996) (lf 783718697226534940) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 100949364644899552838074382) (lf 7822347327737772490804) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 81000834017453136398098436) (lf 3547567) (lf 9002749779680795328532) (lf 81000834017453136398098436)) (node (lf 128104447402149) (lf 1008908582051905594) (lf 9002947964452679057476) (lf 128104447402149)) (node (lf 94905178124558541550665754) (lf 6641584558137745408030) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705007206549) (lf 954875279242330188) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 88520417976457) (lf 3457327) (lf 93469226663978) (lf 88520417976457)) (node (lf 97318390292645) (lf 7600815242275805528080) (lf 97318390292645) (lf 97318390292645)) (node (lf 105015911243935) (lf 6715425583125804515368) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510321693) (lf 6051198663690790535176) (lf 6510321693) (lf 6510321693))) (node (node (lf 12282159239) (lf 3490135) (lf 7674638258362913259556) (lf 12282159239)) (node (lf 3288719405) (lf 7822131139562495524888) (lf 3288719405) (lf 3288719405)) (node (lf 44535120453641) (lf 7822320301741961707564) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 7231790286609372577804) (lf 7047274535) (lf 7047274535))))) (node (node (node (node (lf 1138823) (lf 128108541542568) (lf 7231862344203410636812) (lf 1138823)) (node (lf 1269787) (lf 3178869) (lf 936838889694953508) (lf 1269787)) (node (lf 97318524493969) (lf 7084333434206809341976) (lf 97318524493969) (lf 97318524493969)) (node (lf 7969930299079227113608) (lf 7822239238048180518958) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 110512261111943) (lf 16443416757) (lf 6567806580245934718990) (lf 110512261111943)) (node (lf 88255274414891845003001860) (lf 837764099630121004) (lf 8560136023695180660784) (lf 88255274414891845003001860)) (node (lf 9002857884217955877012) (lf 819750793317302300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436465225) (lf 918834387595395126) (lf 5436465225) (lf 5436465225))) (node (node (lf 25840603750407) (lf 3391763) (lf 8560090972305744085012) (lf 25840603750407)) (node (lf 58827026571307) (lf 109964249989192) (lf 58827026571307) (lf 58827026571307)) (node (lf 35738222026797) (lf 783713204634501150) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023635) (lf 96767761342512) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 3178813) (lf 855787294031331388) (lf 10403094675)) (node (lf 61026184060971) (lf 7527082309176361648144) (lf 61026184060971) (lf 61026184060971)) (node (lf 12953559201) (lf 864783495485456424) (lf 12953559201) (lf 12953559201)) (node (lf 123709823844512) (lf 6125057697579801018376) (lf 123709823844512) (lf 123709823844512)))) (node (node (node (lf 2483134469) (lf 7315497005) (lf 9002776796880513089548) (lf 2483134469)) (node (lf 10478164998020038557708) (lf 864780748316999696) (lf 6936777503711955402790) (lf 10478164998020038557708)) (node (lf 92487031319406406334308386) (lf 837753101628162072) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 59928820162629) (lf 7822347324439237607470) (lf 59928820162629) (lf 59928820162629))) (node (node (lf 1006739467) (lf 1999068) (lf 8560145012202737745934) (lf 1006739467)) (node (lf 30239724199943) (lf 837768497676632116) (lf 8560136024794692288562) (lf 30239724199943)) (node (lf 12282290327) (lf 954863182198259740) (lf 12282290327) (lf 12282290327)) (node (lf 114912858316945) (lf 918836586618650682) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 6420178585566483398790) (lf 3522845) (lf 792723705108496420) (lf 6420178585566483398790)) (node (lf 8633913991695816810658) (lf 6641512492847125954576) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12685107373) (lf 7600923336363444011038) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 1044951123167608870) (lf 8120901657) (lf 8120901657))) (node (node (lf 46732801187861) (lf 3342661) (lf 1044949473497514064) (lf 46732801187861)) (node (lf 91277957943850287122169870) (lf 7600923328666862616592) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713432342661) (lf 7600842279266732589100) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 7674638242969750470664) (lf 1892515) (lf 1892515)))) (node (node (node (lf 1105927) (lf 7449944145) (lf 8560136003903971360780) (lf 1105927)) (node (lf 855771350710796430) (lf 94568939094044) (lf 7010555475006696325162) (lf 855771350710796430)) (node (lf 33538661834773) (lf 756691601501437980) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117504253868195217548) (lf 7527136372163099492404) (lf 8117504253868195217548) (lf 8117504253868195217548))) (node (node (lf 24740957888523) (lf 3162371) (lf 1071944682177413140) (lf 24740957888523)) (node (lf 26940786663461) (lf 864791194952532022) (lf 8560145037491505184828) (lf 26940786663461)) (node (lf 105565331554456) (lf 927853678659469340) (lf 105565331554456) (lf 105565331554456)) (node (lf 1728707) (lf 927847084408291392) (lf 1728707) (lf 1728707))) (node (node (lf 10035389090457605750796) (lf 3260711) (lf 936839992696242214) (lf 10035389090457605750796)) (node (lf 26941055082509) (lf 927820693310242832) (lf 26941055082509) (lf 26941055082509)) (node (lf 34638307647519) (lf 6715389554328785485864) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007643) (lf 116011094081596) (lf 1007643) (lf 1007643))) (node (node (lf 1237015) (lf 3457359) (lf 9002758795676143108132) (lf 1237015)) (node (lf 105015105872015) (lf 1008885489422041104) (lf 105015105872015) (lf 105015105872015)) (node (lf 98531217785703672605851654) (lf 7084387488397454164012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 9002947931467330224136) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 13745036271623) (lf 16577880243) (lf 747685508603494414) (lf 13745036271623)) (node (lf 1008911880453030032) (lf 878307491057238046) (lf 8560145027595900534826) (lf 1008911880453030032)) (node (lf 16443154611) (lf 864783491727163420) (lf 16443154611) (lf 16443154611)) (node (lf 114912858267791) (lf 954862085102796852) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 95117487743109) (lf 3293449) (lf 747678909252026388) (lf 95117487743109)) (node (lf 11342766217) (lf 900825489529700416) (lf 1071971067906326608) (lf 11342766217)) (node (lf 105016045559979) (lf 7379454321087469649950) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002018649834406036) (lf 1008919574282502222) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 114909770817677) (lf 3227955) (lf 846773497706807344) (lf 114909770817677)) (node (lf 95119232770189) (lf 6420241635954756255760) (lf 95119232770189) (lf 95119232770189)) (node (lf 12819292319) (lf 7822230227550390878248) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 7010429355525432049672) (lf 15101305045) (lf 15101305045))) (node (node (lf 1261056275853262868) (lf 3375457) (lf 9002803831672416895012) (lf 1261056275853262868)) (node (lf 35737416622097) (lf 7379454317788934766616) (lf 35737416622097) (lf 35737416622097)) (node (lf 57729796874249) (lf 918828890037256236) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 747685508469276684) (lf 15638257863) (lf 15638257863)))))) (node (node (node (node (node (lf 155653) (lf 16577781927) (lf 855771899526365196) (lf 155653)) (node (lf 10805780631) (lf 3539297) (lf 801730900873592868) (lf 10805780631)) (node (lf 35737416605713) (lf 6641602569237720039448) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912455614661) (lf 1008900882584829996) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 40134926082057) (lf 66528306044981) (lf 882793497424855054) (lf 40134926082057)) (node (lf 417827) (lf 107212987891742) (lf 1044928579286925354) (lf 417827)) (node (lf 134702322573461) (lf 810742494416699420) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071971074416656582) (lf 8264979114614571089974) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 918813498284261508) (lf 3293453) (lf 7674611227969055965204) (lf 918813498284261508)) (node (lf 128104984289445) (lf 927848738507571264) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911276715) (lf 6715389548831227346974) (lf 105015911276715) (lf 105015911276715)) (node (lf 974937) (lf 1044951121154342920) (lf 974937) (lf 974937))) (node (node (lf 114910844690577) (lf 3424565) (lf 96767761547312) (lf 114910844690577)) (node (lf 103915460010125) (lf 7822194185559232315408) (lf 103915460010125) (lf 103915460010125)) (node (lf 4362592317) (lf 7527091329569755938856) (lf 4362592317) (lf 4362592317)) (node (lf 1810637) (lf 747685508200841224) (lf 1810637) (lf 1810637)))) (node (node (node (lf 1335435) (lf 1925227) (lf 9002749775282748817420) (lf 1335435)) (node (lf 10671579275) (lf 3408249) (lf 6494019617145101828134) (lf 10671579275)) (node (lf 106114751733905) (lf 6862999526919656341528) (lf 106114751733905) (lf 106114751733905)) (node (lf 1663051) (lf 8264979110216524578862) (lf 1663051) (lf 1663051))) (node (node (lf 110512261111941) (lf 2023667) (lf 8560081961807954444302) (lf 110512261111941)) (node (lf 99517145063557) (lf 1008913530458210348) (lf 8560145030894435418160) (lf 99517145063557)) (node (lf 11437512784544503578646) (lf 95665565057052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53331750395977) (lf 954863184614424630) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 87420906365067) (lf 3375385) (lf 7674701299961603538964) (lf 87420906365067)) (node (lf 90068884478223274941366282) (lf 1008922877850550356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738221977629) (lf 6863008537417445982238) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108004269683425430) (lf 104464342736958) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 1098981673909780540) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 7084369458605781860368) (lf 61026184060943) (lf 61026184060943)) (node (lf 1630403) (lf 918826691014000680) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 8560027915313891016712) (lf 876647) (lf 876647)))) (node (node (node (lf 9463472261) (lf 16040943823) (lf 7674638245168773726220) (lf 9463472261)) (node (lf 10551960982613777367054) (lf 756694357796782104) (lf 9002812839971183280166) (lf 10551960982613777367054)) (node (lf 133602945179827) (lf 8265006119719660945432) (lf 133602945179827) (lf 133602945179827)) (node (lf 100344237589254090412032012) (lf 6863008549512073887796) (lf 100344237589254090412032012) (lf 100344237589254090412032012))) (node (node (lf 11476770955) (lf 16577847487) (lf 738678309751390228) (lf 11476770955)) (node (lf 88859811120682653817520134) (lf 878307492533633076) (lf 8560145031993947045938) (lf 88859811120682653817520134)) (node (lf 12282405033) (lf 954865381221548060) (lf 12282405033) (lf 12282405033)) (node (lf 114912724066449) (lf 7527172407557188288576) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 7600842271574514024582) (lf 3490079) (lf 936838893184614436) (lf 7600842271574514024582)) (node (lf 26941055131685) (lf 8264825971336519286800) (lf 26941055131685) (lf 26941055131685)) (node (lf 864795044787683500) (lf 900806794946347038) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15101272217) (lf 950367284923760682) (lf 15101272217) (lf 15101272217))) (node (node (lf 99516071190675) (lf 3424585) (lf 1071984265401319528) (lf 99516071190675)) (node (lf 105015240155303) (lf 7600959357463881646096) (lf 105015240155303) (lf 105015240155303)) (node (lf 8412670172896167502018) (lf 7084360466799689891884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 8560090965708674318344) (lf 1990819) (lf 1990819)))) (node (node (node (lf 4764852231) (lf 7315726417) (lf 8560226075896518934540) (lf 4764852231)) (node (lf 123705863954577) (lf 112161125400604) (lf 6936777505910978658346) (lf 123705863954577)) (node (lf 33538661720085) (lf 900806791724777500) (lf 33538661720085) (lf 33538661720085)) (node (lf 1695823) (lf 7527172400960118521908) (lf 1695823) (lf 1695823))) (node (node (lf 42333143965709) (lf 3260675) (lf 6567779561946705330196) (lf 42333143965709)) (node (lf 57727112241161) (lf 1008913531129298998) (lf 936852083834486844) (lf 57727112241161)) (node (lf 34638710399027) (lf 1008919572671741980) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632900) (lf 7822338331533634011208) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 97316511015053) (lf 3260715) (lf 792727003643379754) (lf 97316511015053)) (node (lf 33538124849165) (lf 7822131135164449013776) (lf 33538124849165) (lf 33538124849165)) (node (lf 12953575607) (lf 8264916056523206393896) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 720654014831771656) (lf 1728715) (lf 1728715))) (node (node (lf 10671562903) (lf 3424597) (lf 7674611236765148987428) (lf 10671562903)) (node (lf 8781442908838841073806) (lf 1008889885857382424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15503777927) (lf 7379562415175108132908) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 720657313635139596) (lf 15638241445) (lf 15638241445))))) (node (node (node (node (lf 548875) (lf 8121032745) (lf 87970326347788) (lf 548875)) (node (lf 10268876937) (lf 3211625) (lf 8560136017098110894116) (lf 10268876937)) (node (lf 3288670225) (lf 7527046284777389129752) (lf 3288670225) (lf 3288670225)) (node (lf 128107132035269) (lf 7527082325669036064814) (lf 128107132035269) (lf 128107132035269))) (node (node (lf 79791760605869320014209030) (lf 112434528969722038816768052) (lf 1071944681774759950) (lf 79791760605869320014209030)) (node (lf 1466531) (lf 927848736896958504) (lf 7674647272159237783600) (lf 1466531)) (node (lf 12148056213) (lf 900814488306286620) (lf 12148056213) (lf 12148056213)) (node (lf 1071970524325265550) (lf 7600923349557583544374) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 1171471) (lf 3293455) (lf 7010555462912068419604) (lf 1171471)) (node (lf 11879653513) (lf 1008911880586788928) (lf 11879653513) (lf 11879653513)) (node (lf 855787295844221098) (lf 774706005379743774) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 974871) (lf 1044913185855528974) (lf 974871) (lf 974871))) (node (node (lf 7674638256168252850316) (lf 3408183) (lf 855781796473192498) (lf 7674638256168252850316)) (node (lf 846773498580123788) (lf 6715398548333900709904) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12953575613) (lf 7379535391378320605224) (lf 12953575613) (lf 12953575613)) (node (lf 1843297) (lf 846764700003172360) (lf 1843297) (lf 1843297)))) (node (node (node (lf 7158066364012550996100) (lf 109412288176133265261412394) (lf 747674511205515276) (lf 7158066364012550996100)) (node (lf 837756402512576650) (lf 3506553) (lf 7231889380094826070054) (lf 837756402512576650)) (node (lf 864788446912544912) (lf 7084369463003828371480) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13893214411) (lf 7600923345159537033262) (lf 13893214411) (lf 13893214411))) (node (node (lf 110512261243017) (lf 16577781943) (lf 8560090969007209201678) (lf 110512261243017)) (node (lf 6641602578041397330052) (lf 837765199141748782) (lf 936845486764720176) (lf 6641602578041397330052)) (node (lf 12819292339) (lf 918833285130780700) (lf 12819292339) (lf 12819292339)) (node (lf 5436448785) (lf 7600923351756606799930) (lf 5436448785) (lf 5436448785))) (node (node (lf 113809185431687) (lf 3490073) (lf 882786898073387028) (lf 113809185431687)) (node (lf 96218878664843) (lf 123156242038880) (lf 96218878664843) (lf 96218878664843)) (node (lf 11658630518499585720364) (lf 819742001653530654) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8120901717) (lf 14161281132) (lf 8120901717) (lf 8120901717))) (node (node (lf 46731190509587) (lf 3522881) (lf 104464342941758) (lf 46731190509587)) (node (lf 34637770743823) (lf 7084387473004291375120) (lf 34637770743823) (lf 34637770743823)) (node (lf 46734412128261) (lf 1008898683561574440) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 7674593206973476683784) (lf 1925349) (lf 1925349)))) (node (node (node (lf 10000375941) (lf 16040714415) (lf 9002803818478277361676) (lf 10000375941)) (node (lf 105014166282383) (lf 864780748853870616) (lf 8560172046994641551398) (lf 105014166282383)) (node (lf 6863008549520194945170) (lf 900803496411463704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724082885) (lf 8264961099116549947444) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 13624270987) (lf 16510730430) (lf 801728704534691860) (lf 13624270987)) (node (lf 127005875364007) (lf 1008905279020367907) (lf 882803390747803698) (lf 127005875364007)) (node (lf 12282306713) (lf 918839882200645660) (lf 12282306713) (lf 12282306713)) (node (lf 941365585509941392) (lf 900825486644019264) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 44531361898509) (lf 3227941) (lf 1098968479770247204) (lf 44531361898509)) (node (lf 33538124898341) (lf 783705503086903312) (lf 33538124898341) (lf 33538124898341)) (node (lf 35738356244511) (lf 7822347315643144585246) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 116009886122026) (lf 761931) (lf 761931))) (node (node (lf 117110136316053) (lf 3440973) (lf 6272640672762163413028) (lf 117110136316053)) (node (lf 131404458762415) (lf 7600977371862391160848) (lf 131404458762415) (lf 131404458762415)) (node (lf 8412670172895966150788) (lf 7084369473998944649260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 846751503984590856) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 10134610055) (lf 860241) (lf 8781695091172493295628) (lf 10134610055)) (node (lf 123708011454617) (lf 13087211548) (lf 801734199408476202) (lf 123708011454617)) (node (lf 11363464594523139899412) (lf 1008893184392282140) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 100948774286038799349235726) (lf 7822338320538517733428) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 80999653353768227677749252) (lf 3326211) (lf 7674584206371291693076) (lf 80999653353768227677749252)) (node (lf 57727649128457) (lf 900827140340645946) (lf 936853183346114622) (lf 57727649128457)) (node (lf 34638576115755) (lf 123153356161052) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311307415701) (lf 954873080219074632) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 97317584773263) (lf 3457325) (lf 882798996190953514) (lf 97317584773263)) (node (lf 90671650296583557193433100) (lf 6715371526736136437776) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 105015911309487) (lf 6862972514117985091624) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810525) (lf 7674485120582419595272) (lf 1810525) (lf 1810525))) (node (node (lf 12282159251) (lf 3359063) (lf 6567833613938326896676) (lf 12282159251)) (node (lf 26941189365801) (lf 6715326495137909162008) (lf 26941189365801) (lf 26941189365801)) (node (lf 57729259987013) (lf 8265006130714777223212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455))))) (node (node (node (node (lf 1204357) (lf 128108608430249) (lf 6493992581253686394892) (lf 1204357)) (node (lf 14563942553) (lf 3342701) (lf 855774096402137124) (lf 14563942553)) (node (lf 106114751783085) (lf 774702706844860440) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107668971721) (lf 6863008546213539004462) (lf 128107668971721) (lf 128107668971721))) (node (node (lf 110510650499207) (lf 16443662517) (lf 738668411462385678) (lf 110510650499207)) (node (lf 88253503491431971867082756) (lf 107213658980392) (lf 7010609521500759752752) (lf 88253503491431971867082756)) (node (lf 134702859460773) (lf 1008900880973791260) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465229) (lf 900819989085880374) (lf 5436465229) (lf 5436465229))) (node (node (lf 43433863553039) (lf 3457297) (lf 6936777493816350752788) (lf 43433863553039)) (node (lf 8560081976655523119240) (lf 107215269593152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 855786745484361882) (lf 7084333437505344225310) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023641) (lf 116009483894820) (lf 2023641) (lf 2023641))) (node (node (lf 3422724115) (lf 3359035) (lf 97867273175090) (lf 3422724115)) (node (lf 26941189349415) (lf 783705508053106704) (lf 26941189349415) (lf 26941189349415)) (node (lf 12953575585) (lf 7600923341861002149928) (lf 12953575585) (lf 12953575585)) (node (lf 123709622460577) (lf 87970057912328) (lf 123709622460577) (lf 123709622460577)))) (node (node (node (lf 2483101701) (lf 130857655943338) (lf 7010528436916257636364) (lf 2483101701)) (node (lf 10478164998020038606868) (lf 3416479) (lf 7231916401692590342182) (lf 10478164998020038606868)) (node (lf 32439284441139) (lf 7084387477402337886232) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893197963) (lf 7822320302841473335342) (lf 13893197963) (lf 13893197963))) (node (node (lf 7379454317793767399558) (lf 8255332411) (lf 846754802519474190) (lf 7379454317793767399558)) (node (lf 8412526040113556504708) (lf 95668451344430) (lf 1071953475720282160) (lf 8412526040113556504708)) (node (lf 12819292327) (lf 837769590141796380) (lf 12819292327) (lf 12819292327)) (node (lf 6510223377) (lf 7822320309438543102010) (lf 6510223377) (lf 6510223377))) (node (node (lf 96217938911371) (lf 3440925) (lf 1098959680724369428) (lf 96217938911371)) (node (lf 129204227498123) (lf 5829855753602429288464) (lf 129204227498123) (lf 129204227498123)) (node (lf 12953559227) (lf 837756400163045406) (lf 12953559227) (lf 12953559227)) (node (lf 6510288921) (lf 950362886474530852) (lf 6510288921) (lf 6510288921))) (node (node (lf 46732801155093) (lf 3227973) (lf 107762877825092) (lf 46732801155093)) (node (lf 61027123585063) (lf 837748703581650960) (lf 61027123585063) (lf 61027123585063)) (node (lf 97926681115943859833552900) (lf 7084333445201925619756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 6567833598545164107784) (lf 1925351) (lf 1925351)))) (node (node (node (lf 13221666949) (lf 7449976913) (lf 801717706734059532) (lf 13221666949)) (node (lf 855771900802187414) (lf 89620399194136) (lf 1098969576329019430) (lf 855771900802187414)) (node (lf 8929061901273685835922) (lf 8265096191712208519192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510062301325) (lf 8264979113515059462196) (lf 121510062301325) (lf 121510062301325))) (node (node (lf 1155085) (lf 8120967233) (lf 936836693356052500) (lf 1155085)) (node (lf 8486322021408760414342) (lf 98966986227764) (lf 1044932977333436466) (lf 8486322021408760414342)) (node (lf 12953395353) (lf 105561169854492) (lf 12953395353) (lf 12953395353)) (node (lf 696403) (lf 918839885153534016) (lf 696403) (lf 696403))) (node (node (lf 26939175837705) (lf 3162407) (lf 846768000148668454) (lf 26939175837705)) (node (lf 59927477723179) (lf 864770297587531792) (lf 59927477723179) (lf 59927477723179)) (node (lf 34638576148527) (lf 1008893186003435550) (lf 34638576148527) (lf 34638576148527)) (node (lf 679963) (lf 855780692599488560) (lf 679963) (lf 679963))) (node (node (lf 7822230218758660702340) (lf 3359055) (lf 7674593222366639472676) (lf 7822230218758660702340)) (node (lf 105015105904783) (lf 927820696129224720) (lf 105015105904783) (lf 105015105904783)) (node (lf 4899528711) (lf 7822239236948668891180) (lf 4899528711) (lf 4899528711)) (node (lf 7852630117) (lf 8560226073697495678984) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 13356032135) (lf 7852679219) (lf 720657313769357326) (lf 13356032135)) (node (lf 1008911880453079192) (lf 864777994168983582) (lf 846770195682263082) (lf 1008911880453079192)) (node (lf 12685058227) (lf 810740295393411100) (lf 12685058227) (lf 12685058227)) (node (lf 131405666967755) (lf 8265069185507607035956) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 95117487743115) (lf 3178761) (lf 6494001592850987663380) (lf 95117487743115)) (node (lf 11879653543) (lf 1008913531397734458) (lf 1098986069003436100) (lf 11879653543)) (node (lf 94905178124558541550600218) (lf 6715371534432717832222) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134704470204565) (lf 1008918474770874444) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 97316510998665) (lf 3178801) (lf 1071950180540858410) (lf 97316510998665)) (node (lf 103915728511147) (lf 7822176171160722800656) (lf 103915728511147) (lf 103915728511147)) (node (lf 12819325103) (lf 6862999535715749363752) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 6124985639985762959368) (lf 6241820749) (lf 6241820749))) (node (node (lf 1253401) (lf 3539287) (lf 8560081973902582349860) (lf 1253401)) (node (lf 35737416622121) (lf 8264852997332330070040) (lf 35737416622121) (lf 35737416622121)) (node (lf 57729259986953) (lf 900814491527741484) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 8559955859918876213260) (lf 7449927719) (lf 7449927719))))) (node (node (node (node (lf 1204359) (lf 1049465172316979368) (lf 7674584201973245181964) (lf 1204359)) (node (lf 2080612379) (lf 3277173) (lf 9002947946860493013028) (lf 2080612379)) (node (lf 106114751783057) (lf 7822203197156533583896) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560226109437932765320) (lf 8264961095818015064110) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 84122371432581) (lf 134705544077493) (lf 6936741461720796839950) (lf 84122371432581)) (node (lf 88255274414894044026257412) (lf 918828892922937388) (lf 846773494217146416) (lf 88255274414894044026257412)) (node (lf 1499191) (lf 837765192095219740) (lf 1499191) (lf 1499191)) (node (lf 44535523123217) (lf 7822347328837284118582) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 43432789794823) (lf 3522835) (lf 801722104780570644) (lf 43432789794823)) (node (lf 58827831877675) (lf 1008918479804039244) (lf 58827831877675) (lf 58827831877675)) (node (lf 35738222026781) (lf 7084360459103108497438) (lf 35738222026781) (lf 35738222026781)) (node (lf 1728663) (lf 116010289201200) (lf 1728663) (lf 1728663))) (node (node (lf 12013707411) (lf 3244349) (lf 882808891795603516) (lf 12013707411)) (node (lf 34637904994343) (lf 7822230214356251344912) (lf 34637904994343) (lf 34637904994343)) (node (lf 12953460897) (lf 7822320299542938452008) (lf 12953460897) (lf 12953460897)) (node (lf 123709823778976) (lf 6272631650169745866760) (lf 123709823778976) (lf 123709823778976)))) (node (node (node (lf 4630618117) (lf 13429720636300764741676) (lf 6567833600744187363340) (lf 4630618117)) (node (lf 1302559) (lf 878307490117713936) (lf 7010564480006927826982) (lf 1302559)) (node (lf 92487031301390908245950482) (lf 7379562404179991855128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388872717) (lf 927837188803641390) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 2885787659) (lf 1999036) (lf 8781505941087655018510) (lf 2885787659)) (node (lf 56628540203047) (lf 878304193998700596) (lf 846774593728774194) (lf 56628540203047)) (node (lf 16577388711) (lf 1008906378532012060) (lf 16577388711) (lf 16577388711)) (node (lf 123709085573321) (lf 7822347331036307374138) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 7600770206283894702214) (lf 3359007) (lf 801730904363253796) (lf 7600770206283894702214)) (node (lf 8633859947400709554314) (lf 6715299469142098378768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115557138605) (lf 7822284265248361283614) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101272277) (lf 950356289807319082) (lf 15101272277) (lf 15101272277))) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 114359947591760) (lf 83417800140907063963435012)) (node (lf 97318524510375) (lf 7822284257551779889168) (lf 97318524510375) (lf 97318524510375)) (node (lf 125908377215173) (lf 7822203208151649861676) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 8560081958509419560968) (lf 1990891) (lf 1990891)))) (node (node (node (lf 1006706695) (lf 7449944113) (lf 846753703007846412) (lf 1006706695)) (node (lf 88521357598865) (lf 95668450738204) (lf 7231916403891613597738) (lf 88521357598865)) (node (lf 64325524299827) (lf 783713199668314140) (lf 64325524299827) (lf 64325524299827)) (node (lf 936861435992506508) (lf 7600923348458071916596) (lf 936861435992506508) (lf 936861435992506508))) (node (node (lf 42333143932939) (lf 3187075) (lf 1098966279941685268) (lf 42333143932939)) (node (lf 22542605918217) (lf 878307492667850806) (lf 855787290541670460) (lf 22542605918217)) (node (lf 100067639099544) (lf 954875276826345500) (lf 100067639099544) (lf 100067639099544)) (node (lf 1990867) (lf 8265096213702441074752) (lf 1990867) (lf 1990867))) (node (node (lf 10035389090457605750792) (lf 3309863) (lf 1044926383753330726) (lf 10035389090457605750792)) (node (lf 59926672416805) (lf 1008885487810871312) (lf 59926672416805) (lf 59926672416805)) (node (lf 11732417495893935570990) (lf 6862963506918730334248) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 104576584825608356753915930) (lf 1044951125986181200) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2080579607) (lf 3490127) (lf 6494019616045590200356) (lf 2080579607)) (node (lf 131404458746023) (lf 756688302966538264) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893181639) (lf 7527109346167288709164) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 1098953083654602760) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 13745036271621) (lf 1108019665060905138) (lf 765699907113009166) (lf 13745036271621)) (node (lf 1335331) (lf 927848736225869854) (lf 855777394937020458) (lf 1335331)) (node (lf 103915996995749) (lf 900812289282998300) (lf 103915996995749) (lf 103915996995749)) (node (lf 131405666967695) (lf 1008905280631341108) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 112709673787525) (lf 3326217) (lf 9002758786880050085908) (lf 112709673787525)) (node (lf 15637749927) (lf 900827140743299136) (lf 1098992666073202768) (lf 15637749927)) (node (lf 105016045559963) (lf 8264898036627138740254) (lf 105016045559963) (lf 105016045559963)) (node (lf 9002984002601856041108) (lf 1008922872817385556) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 114910844559501) (lf 3277107) (lf 855780696961564720) (lf 114910844559501)) (node (lf 103915460059277) (lf 6641602564839673528336) (lf 103915460059277) (lf 103915460059277)) (node (lf 12819226783) (lf 8264952085320225423400) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 7674512142180183867400) (lf 15101305037) (lf 15101305037))) (node (node (lf 10330573011789929414664) (lf 3408225) (lf 6936777502612443775012) (lf 10330573011789929414664)) (node (lf 4362477615) (lf 7822176175558769311768) (lf 4362477615) (lf 4362477615)) (node (lf 99135754527527676485877828) (lf 7822347323339725979692) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 765699906978791436) (lf 15638257831) (lf 15638257831)))))) (node (node (node (node (node (lf 548869) (lf 15503777959) (lf 882793497290637324) (lf 548869)) (node (lf 10268893321) (lf 3162467) (lf 9002812838871671652388) (lf 10268893321)) (node (lf 4362477613) (lf 6715389545532692463640) (lf 4362477613) (lf 4362477613)) (node (lf 128106595147973) (lf 6715425586424339398702) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 79790579942186610048679940) (lf 66528305913909) (lf 936836692953399310) (lf 79790579942186610048679940)) (node (lf 1351843) (lf 783718705078321192) (lf 1098971775352274986) (lf 1351843)) (node (lf 12685058213) (lf 819749693805658140) (lf 12685058213) (lf 12685058213)) (node (lf 936862535504150670) (lf 837769594302578742) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 918828891648401546) (lf 3326221) (lf 765693307761541140) (lf 918828891648401546)) (node (lf 11342749833) (lf 954868685058244672) (lf 11342749833) (lf 11342749833)) (node (lf 105015911276699) (lf 7084324430306089467934) (lf 105015911276699) (lf 105015911276699)) (node (lf 729111) (lf 116009215295500) (lf 729111) (lf 729111))) (node (node (lf 6493974569610265067656) (lf 3506485) (lf 1071953479075741744) (lf 6493974569610265067656)) (node (lf 6936768500368374268044) (lf 8264916043329066860560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4362592305) (lf 7822239234749645635624) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 765699906710355976) (lf 794719) (lf 794719)))) (node (node (node (lf 1597579) (lf 7449976939) (lf 6494001588452941152268) (lf 1597579)) (node (lf 12550660251) (lf 3424633) (lf 6567806593440074252326) (lf 12550660251)) (node (lf 7084346957107568115856) (lf 7084360455804573614104) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5302231115) (lf 837765196256067630) (lf 5302231115) (lf 5302231115))) (node (node (lf 92919001391241) (lf 16577880247) (lf 792711606990929934) (lf 92919001391241)) (node (lf 125906229469349) (lf 94568939716652) (lf 855780693471903792) (lf 125906229469349)) (node (lf 11437512780695877238806) (lf 819754091852234780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5436448841) (lf 1008906380142968886) (lf 5436448841) (lf 5436448841))) (node (node (lf 113809185431691) (lf 3408153) (lf 8560145015501272629268) (lf 113809185431691)) (node (lf 90068884532266470469812234) (lf 116559172272212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738221912093) (lf 7084369466302363254814) (lf 35738221912093) (lf 35738221912093)) (node (lf 1777753) (lf 104464342835262) (lf 1777753) (lf 1777753))) (node (node (lf 1220629) (lf 3408193) (lf 882809991307231294) (lf 1220629)) (node (lf 34637770743847) (lf 7527091316375616405520) (lf 34637770743847) (lf 34637770743847)) (node (lf 1663171) (lf 7822347321140702724136) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 6494001586253917896712) (lf 942183) (lf 942183)))) (node (node (node (lf 10000343173) (lf 16040943791) (lf 8560081960708442816524) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 774708756306296856) (lf 7010609516003201613862) (lf 86441664369572064459407374)) (node (lf 102816485367955) (lf 864774699392434200) (lf 102816485367955) (lf 102816485367955)) (node (lf 100344827885064449117683724) (lf 7084369478396991160372) (lf 100344827885064449117683724) (lf 100344827885064449117683724))) (node (node (lf 13624254603) (lf 2015470) (lf 747685509006147604) (lf 13624254603)) (node (lf 88859811120685952352403462) (lf 918841538447507508) (lf 855781792983531570) (lf 88859811120685952352403462)) (node (lf 12282405017) (lf 1008908577555300380) (lf 12282405017) (lf 12282405017)) (node (lf 123709085556881) (lf 7600959383852160712768) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 1187857) (lf 3522847) (lf 1044925284241702948) (lf 1187857)) (node (lf 33538393350187) (lf 684626316250775568) (lf 33538393350187) (lf 33538393350187)) (node (lf 1564735) (lf 7822338308443889827870) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 950373881993625642) (lf 14564270233) (lf 14564270233))) (node (node (lf 117108257235091) (lf 3457353) (lf 130852622024812) (lf 117108257235091)) (node (lf 97318524477583) (lf 7822320286348798918672) (lf 97318524477583) (lf 97318524477583)) (node (lf 7822338331541218279556) (lf 8264952087519248678956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 801715507710803976) (lf 1597603) (lf 1597603)))) (node (node (node (lf 4765048839) (lf 7315726385) (lf 936825695555420172) (lf 4765048839)) (node (lf 123708011454623) (lf 123156241842204) (lf 7010564482205951082538) (lf 123708011454623)) (node (lf 64325524299813) (lf 918821190502694940) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523106831) (lf 7822320306140008218676) (lf 44535523106831) (lf 44535523106831))) (node (node (lf 42334217707533) (lf 3285391) (lf 6936714443421567451156) (lf 42334217707533)) (node (lf 26940786647049) (lf 100066497855542) (lf 1044938474891575356) (lf 26940786647049)) (node (lf 34638710399019) (lf 113257751363612) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762089264516544363790356) (lf 8265060189303468556360) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 114908697059469) (lf 3309867) (lf 801734202898137130) (lf 114908697059469)) (node (lf 59927477723173) (lf 711647914015047696) (lf 59927477723173) (lf 59927477723173)) (node (lf 106115691307167) (lf 774711502937882664) (lf 106115691307167) (lf 106115691307167)) (node (lf 1728667) (lf 6051171642093026263048) (lf 1728667) (lf 1728667))) (node (node (lf 10268893319) (lf 3473749) (lf 8560054952304818077732) (lf 10268893319)) (node (lf 8781505959783715651726) (lf 83570937004056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8486430125394151096454) (lf 7527136367765052981292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 6051198665889813790732) (lf 16443547845) (lf 16443547845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7047028777) (lf 1098966279404814348) (lf 77978150488493595035746308)) (node (lf 14563877013) (lf 3391851) (lf 846766897147379748) (lf 14563877013)) (node (lf 4362477585) (lf 7600833261072361553944) (lf 4362477585) (lf 4362477585)) (node (lf 114912455598217) (lf 7822230230848925761582) (lf 114912455598217) (lf 114912455598217))) (node (node (lf 79791760605869320014209028) (lf 13724904574675183108148) (lf 1098966279539032078) (lf 79791760605869320014209028)) (node (lf 1351717) (lf 1008898686447255592) (lf 8560090987698906873904) (lf 1351717)) (node (lf 16443154597) (lf 918828887084204060) (lf 16443154597) (lf 16443154597)) (node (lf 1712209) (lf 7822284278442500816950) (lf 1712209) (lf 1712209))) (node (node (lf 43431850270731) (lf 3375377) (lf 7674638249566820237332) (lf 43431850270731)) (node (lf 15637815465) (lf 1008911876090257472) (lf 15637815465) (lf 15637815465)) (node (lf 855787295844221082) (lf 6641611579735509680158) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103367511432038938879508502) (lf 1044951121556996110) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7674638256168252850312) (lf 3424567) (lf 882803394237464626) (lf 7674638256168252850312)) (node (lf 846771849111306380) (lf 7084333429808762830864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 106115691421873) (lf 8264979106917989695528) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510288977) (lf 855771899257929736) (lf 6510288977) (lf 6510288977)))) (node (node (node (lf 1089541) (lf 16040943819) (lf 6494019602851450667020) (lf 1089541)) (node (lf 33537050976269) (lf 3539321) (lf 765703203366191142) (lf 33537050976269)) (node (lf 864788446912512144) (lf 7822239225953552613400) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15772262603) (lf 7822284274044454305838) (lf 15772262603) (lf 15772262603))) (node (node (lf 6198790635083801870468) (lf 8121147509) (lf 801718806245687310) (lf 6198790635083801870468)) (node (lf 8412526040113757855906) (lf 927848737299611694) (lf 9002947953457562779696) (lf 8412526040113757855906)) (node (lf 12282388647) (lf 927840484519739420) (lf 12282388647) (lf 12282388647)) (node (lf 6510223433) (lf 7822284280641524072506) (lf 6510223433) (lf 6510223433))) (node (node (lf 96217938927759) (lf 3522841) (lf 936830093601931284) (lf 96217938927759)) (node (lf 129204361732267) (lf 123153356161091) (lf 129204361732267) (lf 129204361732267)) (node (lf 11658617006051033448476) (lf 7084387480700872769566) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 5973385241) (lf 130856044986478) (lf 5973385241) (lf 5973385241))) (node (node (lf 15944596496389) (lf 3547567) (lf 1071961175657136190) (lf 15944596496389)) (node (lf 61027123585067) (lf 7527109330774125920272) (lf 61027123585067) (lf 61027123585067)) (node (lf 97926090784102505085681668) (lf 6641611587432091074604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885)))) (node (node (node (lf 11074117765) (lf 1076488969238724782) (lf 6936777489418304241676) (lf 11074117765)) (node (lf 105014032031887) (lf 878307490654584856) (lf 8560226090190170095654) (lf 105014032031887)) (node (lf 8929061901273753084066) (lf 918817894920978456) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912724082829) (lf 819754096281436212) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 11476885643) (lf 16510730430) (lf 846764700808478740) (lf 11476885643)) (node (lf 6715398561535624495238) (lf 1008905283517022260) (lf 8560226096787239862322) (lf 6715398561535624495238)) (node (lf 12953493673) (lf 927847081589604380) (lf 12953493673) (lf 12953493673)) (node (lf 1008921229322190992) (lf 7600977398250670227520) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 26939175854089) (lf 3260709) (lf 765703206855852070) (lf 26939175854089)) (node (lf 24741897609229) (lf 810727101253779472) (lf 24741897609229) (lf 24741897609229)) (node (lf 35738356211759) (lf 927828392710619166) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007709) (lf 1071972721200316458) (lf 1007709) (lf 1007709))) (node (node (lf 810731505810817156) (lf 3457357) (lf 6494001601647080685604) (lf 810731505810817156)) (node (lf 131403519221903) (lf 7822338300747308433424) (lf 131403519221903) (lf 131403519221903)) (node (lf 1630279) (lf 7379517379178834346028) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 7674701293364533772296) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 11208351879) (lf 860209) (lf 9003056020057410568204) (lf 11208351879)) (node (lf 123708011454609) (lf 774708756708950046) (lf 7010609518202224869418) (lf 123708011454609)) (node (lf 11363716799950764785700) (lf 86869471903772) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 100949364644900102929465358) (lf 8265060178308352278580) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 8560027921910960783380) (lf 81000834017446539126980612)) (node (lf 97318121824421) (lf 927848738104918074) (lf 1044939574403203134) (lf 97318121824421)) (node (lf 94902964506261946789871642) (lf 6346436652957855711262) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134704738771093) (lf 1008916275747618888) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 114909770817679) (lf 3506477) (lf 936842191719497770) (lf 114909770817679)) (node (lf 90673421238059478307651596) (lf 6862945479326081286160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 105015911309471) (lf 8264925063722461151272) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 8559928836122088685576) (lf 6510321749) (lf 6510321749))) (node (node (lf 10671546503) (lf 3424599) (lf 6936768495413189017636) (lf 10671546503)) (node (lf 35737416622125) (lf 6862900447727854010392) (lf 35737416622125) (lf 35737416622125)) (node (lf 40136939708425) (lf 864785694508711980) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 6567707499954620760076) (lf 7449944167) (lf 7449944167))))) (node (node (node (node (lf 1335429) (lf 128108474212521) (lf 6567779557548658819084) (lf 1335429)) (node (lf 14563877001) (lf 3285391) (lf 9002866882067200196644) (lf 14563877001)) (node (lf 97318524526737) (lf 6715398552731947221016) (lf 97318524526737) (lf 97318524526737)) (node (lf 128107132035209) (lf 7084369475098456277038) (lf 128107132035209) (lf 128107132035209))) (node (node (lf 92919001325703) (lf 16443547861) (lf 6936723447322287325198) (lf 92919001325703)) (node (lf 88255274414894044227608610) (lf 783720904101576748) (lf 7231970450385677025328) (lf 88255274414894044227608610)) (node (lf 134702859460757) (lf 94566053412892) (lf 134702859460757) (lf 134702859460757)) (node (lf 44535523155985) (lf 7822338321638029361206) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 25840603750411) (lf 3522833) (lf 7010564470111323176980) (lf 25840603750411)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 1548349) (lf 7822203200455068467230) (lf 1548349) (lf 1548349)) (node (lf 1777815) (lf 116009618112550) (lf 1777815) (lf 1777815))) (node (node (lf 82814444134824463330082835) (lf 3391803) (lf 1071954578587369522) (lf 82814444134824463330082835)) (node (lf 34637904994347) (lf 6862999522521609830416) (lf 34637904994347) (lf 34637904994347)) (node (lf 106115691323553) (lf 7822284270745919422504) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709823844560) (lf 1071944681372106760) (lf 123709823844560) (lf 123709823844560)))) (node (node (node (lf 4630585349) (lf 7315742797) (lf 7674611223571009454092) (lf 4630585349)) (node (lf 10478164998020038606860) (lf 3383707) (lf 8560081975002093977638) (lf 10478164998020038606860)) (node (lf 63225610018867) (lf 7822257240352062128152) (lf 63225610018867) (lf 63225610018867)) (node (lf 8634004080183119200394) (lf 7822338317239982850094) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 7379454317793767399556) (lf 8255266875) (lf 8781496933888400261134) (lf 7379454317793767399556)) (node (lf 1368103) (lf 107214061633582) (lf 1098975073887158320) (lf 1368103)) (node (lf 12819292311) (lf 864791188308672540) (lf 12819292311) (lf 12819292311)) (node (lf 114912858317001) (lf 7822338323837052616762) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 96217938911367) (lf 3473693) (lf 747687708834709540) (lf 96217938911367)) (node (lf 129205167055019) (lf 6346364587667236257808) (lf 129205167055019) (lf 129205167055019)) (node (lf 103916399665325) (lf 7379562407478526738462) (lf 103916399665325) (lf 103916399665325)) (node (lf 8120901705) (lf 116009483468836) (lf 8120901705) (lf 8120901705))) (node (node (lf 29139004465157) (lf 3260741) (lf 1071964474192019524) (lf 29139004465157)) (node (lf 61026049777679) (lf 7379562399781945344016) (lf 61026049777679) (lf 61026049777679)) (node (lf 117111747322053) (lf 7379481350381815316524) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 6936768480020026228744) (lf 1990887) (lf 1990887)))) (node (node (node (lf 13221798021) (lf 7449976881) (lf 7010609501709550452748) (lf 13221798021)) (node (lf 855771900802187406) (lf 83570937323544) (lf 6567833617236861780010) (lf 855771900802187406)) (node (lf 1482805) (lf 954846691940007960) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 837768494790950964) (lf 121509793800333) (lf 121509793800333))) (node (node (lf 15944059559947) (lf 794689) (lf 1044923084413141012) (lf 15944059559947)) (node (lf 8486322024707295297670) (lf 107214464286772) (lf 1098976173398786098) (lf 8486322024707295297670)) (node (lf 864791196094234776) (lf 954873077803057180) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 942163) (lf 7822347334334842257472) (lf 942163) (lf 942163))) (node (node (lf 44533509398541) (lf 3211559) (lf 855775199403425830) (lf 44533509398541)) (node (lf 59926403964941) (lf 900799095143366672) (lf 59926403964941) (lf 59926403964941)) (node (lf 34638576148511) (lf 6420241649148895789096) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 1044951123838697520) (lf 1007691) (lf 1007691))) (node (node (lf 954862087049461892) (lf 3408207) (lf 8560036937906308562980) (lf 954862087049461892)) (node (lf 131404458746027) (lf 8265096187314162008080) (lf 131404458746027) (lf 131404458746027)) (node (lf 6912860231) (lf 8264961094718503436332) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 936823496532164616) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 7305658333200028598407) (lf 16577896691) (lf 6493920524759159963662) (lf 7305658333200028598407)) (node (lf 1008911880453079184) (lf 864780749256523806) (lf 8781496949281563050026) (lf 1008911880453079184)) (node (lf 12148170917) (lf 819747494782369820) (lf 12148170917) (lf 12148170917)) (node (lf 114912858300559) (lf 927840487338524724) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 112709673787531) (lf 3211529) (lf 6567788569145960087572) (lf 112709673787531)) (node (lf 97318121824393) (lf 102265521111098) (lf 1044949470007853136) (lf 97318121824393)) (node (lf 94905178115550791936065562) (lf 6862945487022662680606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003002018649834406084) (lf 8265096221399022469198) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 114908697043081) (lf 3162419) (lf 1098971778305130538) (lf 114908697043081)) (node (lf 97318390292621) (lf 8264898028930557345808) (lf 97318390292621) (lf 97318390292621)) (node (lf 12819325087) (lf 7379508369780556333096) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 6567707497755597504520) (lf 6241820701) (lf 6241820701))) (node (node (lf 1261021641035644936) (lf 3440987) (lf 792723701618835492) (lf 1261021641035644936)) (node (lf 26941189333009) (lf 711652312061558808) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535120437257) (lf 7822338316140471222316) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 666609717912698892) (lf 16040927463) (lf 16040927463))))) (node (node (node (node (lf 1335431) (lf 1049465172316979368) (lf 8560027917512914272268) (lf 1335431)) (node (lf 3959660571) (lf 3309941) (lf 1044925280752042020) (lf 3959660571)) (node (lf 106114751766697) (lf 8264925054926368129048) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262138234951729288) (lf 819750797746552878) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 92918464454789) (lf 1103514964915290292) (lf 7010528438015769264142) (lf 92918464454789)) (node (lf 99517413531813) (lf 1008900880973791267) (lf 8781496952580097933360) (lf 99517413531813)) (node (lf 34638307680295) (lf 864786790262095900) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223439) (lf 8265069186607118663734) (lf 6510223439) (lf 6510223439))) (node (node (lf 43433863667727) (lf 3178773) (lf 9002812830075578630164) (lf 43433863667727)) (node (lf 32438747488267) (lf 112163273244748) (lf 32438747488267) (lf 32438747488267)) (node (lf 33539064504365) (lf 7822230222052832739358) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023623) (lf 96767761440816) (lf 2023623) (lf 2023623))) (node (node (lf 10403111059) (lf 3277117) (lf 936852087324147772) (lf 10403111059)) (node (lf 26941189316623) (lf 8264952072126085890064) (lf 26941189316623) (lf 26941189316623)) (node (lf 869299194305052832) (lf 8265042157312772997160) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709555343520) (lf 6493992579054663139336) (lf 123709555343520) (lf 123709555343520)))) (node (node (node (lf 2483200005) (lf 1957999) (lf 6936768482219049484300) (lf 2483200005)) (node (lf 10551960965571011592206) (lf 1008913528579162128) (lf 7674647266661679644710) (lf 10551960965571011592206)) (node (lf 92487031319405306755432466) (lf 7527136356769936703512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 59928820162573) (lf 8265096203806836424750) (lf 59928820162573) (lf 59928820162573))) (node (node (lf 2885804043) (lf 16376365244) (lf 936826795067047950) (lf 2885804043)) (node (lf 88858040197222780681601030) (lf 864790088797028387) (lf 9002857882564526833714) (lf 88858040197222780681601030)) (node (lf 105015642841255) (lf 100063611633692) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912858284177) (lf 8265096210403906191418) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 7600842263877932630150) (lf 3408159) (lf 846766900637040676) (lf 7600842263877932630150)) (node (lf 8633913990596238000266) (lf 6862873421732043227152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12953559221) (lf 8265006123018195828766) (lf 12953559221) (lf 12953559221)) (node (lf 14564368585) (lf 950357389318963242) (lf 14564368585) (lf 14564368585))) (node (node (lf 83418980840614172431630340) (lf 3342663) (lf 1071971071261786192) (lf 83418980840614172431630340)) (node (lf 105015240155307) (lf 8265006115321614434320) (lf 105015240155307) (lf 105015240155307)) (node (lf 117111478853765) (lf 8264925065921484406828) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 792708308456046600) (lf 1925315) (lf 1925315)))) (node (node (node (lf 2617319431) (lf 909393) (lf 9002857861673805905932) (lf 2617319431)) (node (lf 106113677910169) (lf 107214866432028) (lf 8560081977201117233194) (lf 106113677910169)) (node (lf 29140480991253) (lf 810734797835190300) (lf 29140480991253) (lf 29140480991253)) (node (lf 990906280989769868) (lf 7822284277342989189172) (lf 990906280989769868) (lf 990906280989769868))) (node (node (lf 42334217674763) (lf 3195139) (lf 6125057704176870785044) (lf 42334217674763)) (node (lf 57727112241189) (lf 927848737836482614) (lf 8560172059089269456956) (lf 57727112241189)) (node (lf 105565331456152) (lf 1008918473160097820) (lf 105565331456152) (lf 105565331456152)) (node (lf 1728659) (lf 954868682172563520) (lf 1728659) (lf 1728659))) (node (node (lf 10035389090457605734408) (lf 3162411) (lf 91270203408422) (lf 10035389090457605734408)) (node (lf 33538393350157) (lf 79172890492944) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115691405487) (lf 7084324435803647606824) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810643) (lf 720652915320127496) (lf 1810643) (lf 1810643))) (node (node (lf 3691192343) (lf 3539279) (lf 6567806592340562624548) (lf 3691192343)) (node (lf 131403384938639) (lf 774702701744455704) (lf 131403384938639) (lf 131403384938639)) (node (lf 15503794375) (lf 7822257251347178405932) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 720654015100207116) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 22541666230281) (lf 2007157) (lf 792721504877281294) (lf 22541666230281)) (node (lf 303139) (lf 954870333990141982) (lf 882798992701292586) (lf 303139)) (node (lf 134702859460787) (lf 1008898681950502940) (lf 134702859460787) (lf 134702859460787)) (node (lf 131405532717255) (lf 7084387493895012302902) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 112711552868493) (lf 3178765) (lf 6494019607249497178132) (lf 112711552868493)) (node (lf 128104447402121) (lf 918839888039215168) (lf 1071984262045859944) (lf 128104447402121)) (node (lf 103916399648939) (lf 756691606870229022) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003002017000365523092) (lf 116009215262728) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 97317584773257) (lf 3309875) (lf 882802294725836848) (lf 97317584773257)) (node (lf 103915728511141) (lf 6715389541134645952528) (lf 103915728511141) (lf 103915728511141)) (node (lf 7084410014100092207262) (lf 810740299956912168) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843421) (lf 8559955857719852957704) (lf 1843421) (lf 1843421))) (node (node (lf 1261056275853262856) (lf 3440993) (lf 7010564478907416199204) (lf 1261056275853262856)) (node (lf 3288719377) (lf 8264898033328603856920) (lf 3288719377) (lf 3288719377)) (node (lf 99135754491495030974873608) (lf 927836089292013612) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577847527) (lf 792721504743063564) (lf 16577847527) (lf 16577847527)))))))
set_option maxRecDepth 524288 in
private def p38014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fe4a4831705523e8c01d80d511fe3f549ee8fc327c24f9498282d927d14fb62d082a91f46252401d930505b228444d888290c824e6c2d88fdb0bd21f8440e53e988ae0aa41c593e9071d4fae02a86f503ad4fa6257859909b14f9e303881ca7cb0aa47d193e38fb23f5a9f0c7fd05523e8c13f93e0a7bb23fc7ea87fd12920aa47d1803b04fe4f749f0c29d052a1f2c9efc2d910354f7647f8fd50ffa0aa47d184611fb60bf49ecc7e1103523fe144894911fe02f41548fa3007609fc3e99305053a0b641748fbb27aa16647eb88511fb2200c1e4842f05a2051c25780ef1f8618e432093d91fa14f6e03a82d4a7b30aa47d1845f08c23df47ed93d780aa4d529eac45705120aa47d18fc9179a11642338fc31fb612bc43c9306a7a708ac114802ca7a30a0c4aa895f0586002419253cf8f0a22fa9e6c83d1fad4f2e4b188e326dd4f263c185cca78f20ac7ec48db91b6003a46fc8df001d4f1643c8fdaa78709347c849778b02136a46ec97711ba286c44753c18b421f6c37185b4a77f1cfc37d492f946225da479c8f3125d4ef644781c1277723ac50f53b992f628844b153b7a72a13829dac0710e494ece2d185cca7631fdc40d53af8b4216d444793ad936e4eae50b8a1ca7530a1c027838505594e9e4af8a3113614e9603782d2a7470b3c168801b0f6a0d029d0c7e9050e123c1575379850e4de2477c8ef14294e7e5188954a73b0a1c02b87eb05654e6e3ea864110790aa615493999fae21ac7dd53978586018c7b648e391c625629cac20b1f214e4e2d280710d0620042f3537ba6f63eca9c8c82906450aae14387e910f20ad400a845085530aa4155538f92ae28cc4b04439832a10e29bac3a726ea3eca473c8e712f94dd61c983b507664dd2295c22f017a0d4c295832126ee266a9c6d37711fd4e2e2d180570fd61722491c5a300ae1fac2e548eb91d6248a9bbca3112bd26d64ab8a3312f1198e00d833c8cbb198c3b0865c85530a1c1bf838106e63f5c7e48f631f660aa44da8fd10fd64ddc18082b283ab00742f081d527131d1c3105377936a3f443f58fd706fe3f241c08f6306e63ecc15488290686115c2468f7d26ee11dc7e1538793f224129bbc039045e168c05e828309d60654193895f11ba23fc48f80f1038218e437085cc936b0e047b183731f6602f47eb882905060dfc7e483430fae19049bb89b51f8613ac193895f11ba284441e49b5807a168424084831efa3f6c11786e301e216d44808a2113694dde1c08f63007a3f5c32087d70b420dfc7e483731f660aa405e882905060d0c143830105661ebc3f48fdb107a284450988dd11c6257c4da83270b6a138c27586e31f864ddc7be42a9817a20a41418343050e005401780570552014c7e88f7d0b421f5c320822f01e223fc48088dd11c6257c4da83270b6a138c27586e31f863f6c9c2c87908a50aae180828727063f449c28013005e013c0298f631efa0aac157845708ee123c2438fc31fb63f24142819510ea1b8c11781c1123e23744bb843f09c613ac2728fb31f9e0efc19c42ab80a63df40278f63005e005400985a1050e1eb43d787cb0fca1fa41558fd51fae3f6c32086e30b6a26c44da88dd11c625545038a13270e3ecc414835710794e1e19e839307860f041de8fd91eda3eb441387ef00c60a043d482c710ea12742288fc2a70b0c049c18fd1050e0ab41588457091a11dc24784870f5a1f2c7be8fc31fb63f240ca86e3050a21d44478a1b11ba25dc21f84e309d613947d98fcf077e0cea9c1c28700ae1fac1585381944225329bfc7d9007e0a729bec83301a20cfa9bdc4ff1f914de63f4887908a6005415a5377833a114a9bacf6d1fb2032c9b9c83106794dc63bd873d0f314dbe141806307520b0a9b6c90f26d728dc49e41438e1e250451489ee8283050400d8142979b3e8c7e484651ef92f165e286b30d4e2f325e2d36b179a1a545e2536b8d5a1a8c77152f78d4e202c97b5369974230ac0408e6a979b2f3434d8bc2a6cf017c3f982c2a6cb359c4078df4a6bf03443b54cfba6be33ec4068d44945728ac9b1ca19138d4d863a186c90f314d7e407880b19fd208e41187ab10414d7636c873d0e493e9617182db1f494d6e35c93598c5a1a1a308c0c506ee040a303c6110c0e1c9291ac831109d48b691683a9073e4972916d235073248b29abd32904b6188e112802c8c3b188c389861ca6ab168c37a87e70b991f3e3e788b110254d4e417876aa6a327f49a7ca3513c5034e11280d2a69b1ddc3738233269727949a4ca2912694d1e3b982330f224d164998a3513f94d0e3138644a683450c180917e93bb3fe41808ffe91e323c44ee533f8ec21e5a99ec5dd0c5a1adc343533b865614ec28853398bba1a2a99bc6c3266b1df43cb533390620d02998c93d146e2492997c21f0a4213ca996c8330ed54cae28180cf067d4ca60f5822304b54c9e4228847027d4c961ef82d6a6471f8440c451ba646331c28d8c94a64714742938de0a643103c35680e502b54c7e3c5821d26254c761138254a637152498cc43509494c5e38f8715015a187a98acad715aa1f22989c551261d4c4610c80a709b11c0636a87010e921ba2987c1e104814c367ec8fd710ae3eea063c0c3018e1daa985c7c10f5a014c15a530985060ebc2738322a60f0674228530584fe0a62981c04d0209) (ReplayFast.packedGroup 6 0x4ffe1178f7d1f2211e410581d2a78b0a341548fa308ae119c9e28450a7fb4e7c4a453d58f6a206a9e6c59305ea0f142144a0d85523e8c3e9827f14190c861548fa304fe10c421682d9061e0e4c7ea83210fa6258c9c08298941b0a7414c93d50f9d208600582a91f4620845068fc909fe3ecc9cbc3511fad20867eb819d055220845e68fc91efa0054011800b09c64e647d1827f0fb24dfc4a68a2114262674297822f1f223d8c0bc8611020a3ecc31c800c90430aa47d1819d1efa00fc0058447003a138c9cc828d04fe4f9427f84f90b323ecc7e782c11fae4e444b18a21129a0a6416c84d88f9f0b7c7d6442785523e8c13f829d129228c44af93911fad0b061c983a71f5a0bd4167400ba7320a341548fa304fe002c9cb82c1089e11343d787c310e621e400a819d1fb63df43ee803f08d60a744a6894f1442285c5098a1d084e3f242cc854506ea3ecc7eb888f10521b84371883d10423f42213d39927ee4e641548fa300160a34160844f10f23f6c226819d1efa11ac9cb827f0fba00fc14e894f142e24840d18193279a136c11781f51ec61f3c0df42c1a72e002c9cc82a91f4609fc25684af1f9e3eb416085990a8a0e0c1ba8f631f663f5c1d38829017a23fc9bb8324858312bc7d684ad1f9e12cc258849d272e002c9cc828d05523e8c7818fc927f23f6c43c9385004606747be8bcd007e109c1608fd527ee4fb2160c2a91f4609fc3e987f305be0a741608a3112914fb618784e1113e1e0c9f653f990fe22f29fbc59d1f210ed602681ce85830aa47d1827f12aa257c160881307260ed47d993331fb14fb63a093ed0df14fd6328876a884f0aa47d1827f0f5a1f2c3f0829d1faa25243f982df1462255421382c1074e3eca9e6d39700160a341548fa304fe113c2268879032606747ed8f7d0fba00fc235829d129e285c49081bd03ea136a9cbd39900164c261a18a0d1f9216642a24a0d855203b47d1400b85523e8c23a8fc9001603b61b38fd680170aa47d1847b1fb61f7423c8f7d007e11d47e4845727320a3413f829d129228c44aa895f27ee002c0768455093a12b42578fcf1f5a204c7d98377018a4ffc19c93751062281e1e08fd91eda1fd403182c690270e9c273832306421e9400482c681db0aa47d1827f0fba115c01f829d129a28845098023002a3e440bc8611020a03b47d947cf805600540118f030dc21b8c7e888130f9e3eca409c37727fe4df43d685cd0cae1daa3e7c6e31fa20aa47d1827f0fba00fc14e894d1442284c3e787e31faa218c7eb47cf8dc63f44370802b002a0aa47d187dd0b9a03b631c8fd7001b20a441e400ba7ee0aa47d1827f08f63f6c3ee845708f23df401f829d12a227e44dc894f142e24844a68a2114262524518895f08ea3f241468f031ec608bc00680ed1f5a002c16f8fd51026115400a802b032606840e086e10dc63f443e787e30b96181c3fc87c88f9f1eb43e788218c721732409c2a91f4611ec7ed87dd08f23df401f8f03096212cc41185e90c0e4fd2076d399051a12bc22a801d059e0f241e283bd1fb23f3c9848fb280173d8c00684791efa11d47e4822f27ee0aa47d1827f08f63f6c3ee8457007e0a744a68a2112022524518895527320a3400580ed084e1fb43f987f51faa3f641e19235068218d406586870bba2082213c28d05523e8c13f84270682008c06584551eda127403182c4884f0aa47d1827f07260f049cb40ed9ec6257c4aa8fc905523e8c13f8fb3017a03b40a38427064a4fc43d284e726de3f3c7b68593079610ba213cfb307260e9c7e78593085d002e7b1800d08f23df423a8fc9045e4fdc1548fa304fe11ec7ed87dd08ae00fc14e894f142e24844a68a21133a240450989491462257c4aa9399104a1f3c31c800b01da051c4098fb3064a0e4c1d38fcf0b260e3c21348138a621604218832f085d002e3df87ad05523e8c01f828d04fe002400580bd03823ecc37086e310623f447ec85cd0fea0054162849d08a91f3e41282a91f461f749e6400d88f23df423a8fc9045e4fdc1548fa304fe11ec7ed87dd08ae00fc14e894f142e24844a68a211202252c5198a0d129228c45039399051a0b6418782f5098a3f547d684550fe60054015819303821b843718fd10f9e1eb441285cd0b9618e42f480f11026003444087a88f9f1b8c7e886e10fe608bc1548fa304fe1f7401f829d129a2884480894b146628344a48a3112aa500407886390b8e17a43e753f788f63f6c22b84791efa4e649fc93f7061e4ff2a00c2a91f4609fc05c8009017a0b0c7d9839306814ffe1bb833ea7ef115c23c8f7d08f63f6c9fc93f727fb22c47ea53fb8bc200b29fcc87305523e8c13f87dd007e0a744a78a17143a222a9fbc7b70f5e206a9facfd127e7168437185b2a61320ac98453f192be255419183210f4a00241614a11929a28844ce852c91ff25241548fa3007609fc47f93e3053923fe47f8fad1422252418b82a91f4600ec06a8f0308ae3f5c1c5838f10521f6498282d905be3f542cc93e91fb61184235939b1f863df47e893ef8fc6136427084b10966083c9f6c6070e4a1fec40f53e99f5a0aa47d1894900761f6498282df1faa0b6422b8f030fc2136427081e927d23f0c260845f115a229c7be93ed113e1bd47e853e983d21f8443c84b3113e1d0439293e18ff6206a9eec73f0e49)) (q (ReplayFast.packedGroup 6 0x9fc0038a2112c6042c7dd82db1f5a0f741ed852e800f000c16c839300163f0c1548fa304fe25344ac8a0927ca0a5c1e283cb079a3eb47b68fd900c620ac3fa82c70b2612740038fdb0ca23f5a003c27f08c221d4003829c8ca30aa47d1827f0ca10a5e00182a91f463eec16d82971f59194626c845709224dfc7be400380063eb41e2829787ba4c32001c39300163f0c1548fa304fe198c7d98fd70fb220a41a8829708ae117c2308f7d1fb6194421a86571442258c192800300120a649fe82be8caf09fc4a689590532000415f465185523e8c1a887d904fe3c0c9f88a3112920a64017804300763f447b183218dea4d5432b865103ae066c3b542978cc63ecc1548fa3052e135c4a48f6d14620f841908fd8800f001c3d44663877e0f5c986429785523e8c13f93e3052d17363fe85cc82170f349e382a91f4609fc1c983cb064a02fc7b64107820e004c085455d8b021572303c8031062198c16b45cd80de0b5a25fc28d097e1ff417c83c505a10c8641583208a5f3f647b6850b90560ec405f83248a0b0f1c3fe82f92749135e03183a904fe135c16187a10f4a0a5ca04833089af09fc4aa8957146228cc4a48961052e1e8c198444b8e2a231a224ca17133d0cc605f83a906490c861d587f527a10b06126857e83ab1dec37d407580ea0b4a076c0cb2801002e9cc93f706423f2416084af1f5a12b47e7800b089612cc2588443093a4e6414682a91f46075407683311f660aa45e68f7d1f92138c7d1827f089225244a68a31144225544ce84d726ea36bc1e18a0689af0ddc7b1822f0a5d11261548fa31efa00fc5e6827f1e061122198c2a91f463df401f8bcd1f9209fc781834d066228c44a48449853a28343ee8fd509ae3f6a213c783117d0cc64aa895f102507561908fc9058212bc7d684ad1f9e002c2248443093a4e6414682a91f4609fc7eb87d906ce14144a4894d146228844aa895f1426109c4098f631f6607549ba83311fa219743208db907863f64413883c8663142c41041d585523e8c146800b0582110c25884ad089212bc7d683211fae14144a48a3112aa109c7b1803b04fe12747e4836712be3f3c4098fb312a227e44dc87d909663c0c198860707663db40ea86e108f23f442d180550dda4ed401641d585523e8c13f82c1093a0c847e483670a0a2524518895f095e3eb42568fcf12aa204c7d9800b06560cc41469399088611242138f63129a288448093ff12d218e43208fd10b4601542e685c7005a1f8c0ea496985523e8c01d827f01e203cc004814712d20b1416c842e92d31fcc7ea8905861e10ba303c2a91f4609fc160849d06423f247eb83670a0a252451884af1f5a255400584430892109c7b1803b12a227e44dc894d1442240450987d90c0e4ffc4108fd10c8203c4004883d11ff1e94163482180aa075a303c2a91f4600ec7eb87d90dc211e47e8850b8dea1bc4461450585523e8c160800b0892110c282803b084e3d8a282c3211f920aa47d183670fb20b04005844b088609fc781829d0532283423382d91faa3f6c3f093ef113e206c41186ef0ff6186a23cc5a10c8216d2213c04d272a073a190c2c1095e3eb42568fcf0016112422584b30962110c271939905523e8c13f8f0327ca13fc2cc8fb3074e11e47eb88292722258c4b48a211346253450a83211ec60e0c2138505009a04240eb8783018d14161548fa304fe3c0c7be803f26fe11ac14c8fdb05be3f5426bc7e127d9109e31c883c86430aa47d1827f1f9e3eb41d3939112d2268c50a896713f224144b18a21129a257c51888290b323c0c01d80bd11fe109c14c93e905be3f6c7ea846b27363df47e883210b46015430387e3028e172431c80ee88f3002c27f8fb305524e5c7d142c180160aa47d18fd705820d9c1a8937a85833f5c1548fa3104250147ed87dd0016138c9cc828d04fe14147b1803b08f23f2423a84ff09f216647d98fcf105202f41608327084e258c2358a211efa253414c82d9272a135a23cc2a91f4614147b1803b104250147ed87dd0016138c146827f278a0a744a6894f1442285c4ce8a1d0a5e08bc9ff8f7d0dc211e49838873111d14167eb82a91f462084a028fdb0fba002c2719399051a09fc282838306ee3f247d993c51052142c14e8949129a28c4510895f14264e44193883d07260b0405c80bf0c723f3c7b68165020a00449e1813a8a173f5c9cc850506ee3ecc4148821280a3f6c1c18fc9278a0aa47d187dd0016138c13f8003007e0c9c7be896312be11e45108a31129a266c14b852d05b2160426c450590425014005828d05523e8c7818505005e010c01f8fd11efa168c23c93070f5e142c46187852791142e23c850103ae1e0c283c76b018e142a282c821280a3f6c1548fa31e06141c282845708d63df402681d7039e083c3c1876b018e1bdc285c651021114161548fa3104250147ed87dd0016138c13f829d129a28844ce850b1f6613fc2828fc91f9e1614296450b929228c44af8fd705523e8c00584e327320a3413f882927220c9c1c982c1017e3f3c7b6859302ca10b2283cfd705523e8c41094051fb61f7400584e327320a3413f85010a16141c7e48fb31f9e4f1441482c1053a0c8ca04d3771291501e008813aa80b0a3423d887908a10b061d683a705823db40378fac90f721ec464540393f226e2a00c3c10679) (q (ReplayFast.packedGroup 6 0x1e9c48849e9940627a2a15cd0d11a6341a48bc9af122d50a6986891293ab28dc4ea49938a72264a100c045020507de100870703ed509e1328b82a84b1dfca11c26119dd50863ad874f0469507e98689a8a83b1a843b987870c4e50644878915146e28644ea8a010cda1c0c3c8541b8daa1cb40dd88870eee1ba27b6c6d91ed95066072869702b514be36c852ea82f204439b80830ba21a74300541587ea504e2a7858a8def1e1445d45bd8b7a1bdaa08cded281f23446f753bf83f607fc0d381b1036602146e28deb1bca1b643c1889b277d5036097827aa7c71cbc9f153b58db21e0c9da540b8f0a2302a00c2b9095125ce50c89729abb06cc11a49a19342357c6ae5349941207ea494c77901ca24a49a48232a7ff21fc45f53fd83e24fde113825aa7e3202c30053ef843e14840d88234a7db18b43b553e9912e224c3e453e783761ddc4438806a7cb1ddc0d981dd104d4f7e3b1850e8df71b6444d86faa7a319f40a04d67a69e28926b2c09d012200b26afc8ab0aca23226adc4a509e626344cbca35132d356636a85ab0dc9262e51b898a99df1d143cd4c71908e2da25fcc1ef018200b24f6ca3713da1c3a5b4c8a511521f224d6c9af1359276e50c89da936b1b7c23a81a49343356c63889b51aba4f446778d5f16d24f7c6b2826d17f2359c39d81e1043a1e2c6ac81fb124a28dc49e930f047e151c2ad81131342232a6b1c08103fd357e6b3826f1abd35660d881b31ab2358c29f84279136109a9e8cd6704ce357e4688d649abb357c4698d66936b31c46ad89b519de1e2c10e81e127a21c9c9f28d5f27be35943a2873d17f2358c0d9877703f6209c492887f146e24f43bf930f2732155c6ae53e58e4e07846b3931f127a28dc49288d51aca1d1439e8bf91ac64f8e0d981faa7a34f7c9e853db91464c629e4c5630a6a167a4dacc7127921c5438b8727136a35943a2873d17f2358c3bb81b31fb2356c5fc81df03f6249c51a89331abe28549db8d5c936b1c547ec89b4a7934f6c2b593c927bf23446b35395a72a23229edc9b527a31e8c6b253c99aca1e6c3b193c791924f163918254a78710d499753b78aee4c729dac1cd0df54e6e098933ca73314d445f53978fca0aba358c7310d621e429cac7232723158498e537b82664cf20eac6d903a9251e4d78946a6eb1df43638798931f28a44c7537383f64d564ff930d945224a2984c70f124a28dc4f64fd98ad623227ebc1df0aae3f424bdc78704421e444fd8a3703ba15644bd497d92fa24f27e8c7350f0e08844f282409f9316348674fc3809a073c011810890fb1b7443e4fbb87624a7a7d9c577119d3eb609886869efb1b6437d4f6d8b6e1bda781c6d90ded358623a85449aaf24f451b89a5179b0ff42c54a1d833a113250ac21f0a3a08d2509c1fb141b08d4504c7a7124d281e10e81dd0dda09024f2d33103f502de0ee894c816b02d400880b693c71dfc45f49b9908e212c3e449b591ae357a4d0cd57109a35824cfc1b3100f1b5440349938886143a4beca3713f525ee49e824092f308940928252904f1cbc36a882692d326bc4c94961940626aa4afc6d50e5e07740da81fb124a249c51b8a35127a278c12087510dd1256e0a4823292b315bc0f8931c859b0b3426049558ae20b1a4a6c78b0a9a0884120492d886a11c2485c60311ff278c51a89c291c728a44f248278dd207ec410c9e3146a249a409c9e3146a24fa403c6e913ca28a449a82348fdf1fdc46347ed940625123d3ca3512651e8e3bf879a8f4324f451b89a48deb087498f86ed846a198e49e8a371261195e0f2931c8ca31cd43c8455d844a095214cc043053114be3c085b70df1110606283d326e510ee0448955146223d21edc807100a1c92163c8ab11910afe144880727b501d614484d9097a1c9440380748217280c496400380064e62005d3811215001e3f193e6800b0a2c062837d067d000e0018fcf0726002c7e182a91f4609fc0858fdb08c21f7443a800709c613b42728fb31f920f041de83c31eda3eb47ec8063093e1fd4163895512ae28c4519894912f210f40028195053a3df42449308800f002c7e1810b1fb621d41548fa30fba11841c9827f07b63ecc0038fad078e0afc7b680bf0652258c510894d12f610fc00293970539001e1ed8fb300163f0c0858fdb10ea0aa47d1846100063f3c1c9827f093e10ec4be8a1712b625942208f6d079e3f6441587f5000d110605f806311fe0ca21edc00b1f86042c7ed887505523e8c23080031f9e0e4c13f83c1077a0f0c7b68fad1fb2127c03187f5087626d4163410b82161e942208fd907b63f5a220c8271fad0afe1de83c9278e3eca085c0031f9e002c7e1810b0fda0afc24f8fad07920bd47ec87ef27b23f5215fc7ed00063f3c1c9800b1f860aa47d1827f08823f641e183c9079e3ecc7d68f6d09da1fcc03180bf1faa0ca43f08963144225649ef82be88831e9c0018fcf0726002c7e182a91f4609fc3fa87ef1f5a3f541de83c705f23ecc7b684ed017e0ca44b18961144228cc4bd89a1088210ec2ae819508ae4edc7be410b9fae0f6c0858fd887b7000c7e7839300163f0c1548fa304fe0f0c1e483cf1f663eb47b68297093e018c4b188e3058d0a5e13f84ed06a24e42085c8531fad00260b28102800f0b1c004832880070aa47d186631f664e5c00182a91f46) (ReplayFast.packedGroup 6 0x24cc3bb81b314664f8a9d1c7430f2d28ce10e8925124e4dac3d38a32a6ff13146e253678fc617229a6c8510cd5208641081f8a68f37ac992c77b0e7a1e5a301c80b0c053e9602b87eb056936d6313866a94731dcc3c84a3780aa172251ac5ab0dce27ac47993e29467090411f8233021a03540c5841b1b6a156c2ac8dcd12aa376a518c1df27c528a63bb879113fe289e98693e2926724cc6454a21808e012c37c4a198bba186a0f6c1ed0059285e3c49484941f1a749df4a0b8eee511a503c78b140d267e3bb899e8a571f6c9d74283850614aa501c6d5269927e63c3934692f71cd44bd495f8f16257a358c7870d610a663ef829893ef0a2c9d1433185020cc223cc7d708f1181e145860693eb0b847d24439850a10e24f9c2e526cd27c613f937e84871e2c12149af85124c9221ec285087910fe142843e85870a04161432585060c92193c283064d0c8e141832286530a0c19445b18b4216c22d9c5a10b6516be2d085ae8b6b16842da46eb8daa1baa14ec27f053919b63c4866c8dd31b5437446e58daa1b92123c78b048d08fe3c5823e848b1e2c12246738f1219ca338c7890ce119ae3c4866a8cdf1e24337429b84fe0a6a14ac27f0529065e4d78196931326bc4c4491d9406247249cca031271238651088e091f3288447c48df9466237a4d9ca331365252e519894a939f28644e7496d943225b248aca19122926f651489bc939728a4513498594522612416ca35105923b651a88ec934728d44e54983946a260a48cca371231265651b899492e328dc4b8491b9346246a4ddc9a3137524364fc890c91f727e447d49ef942e28e2490ca171241176e51885da91b728c446d482d941e20b23d4ca0b0f511d764fb875c8e1f27c438749bf93ea1c3a4dec9ef0e1d24764f9870e8bb726f42ed491b937e176a0cbc91d032d246648c819691db246c0cb400f91da003a472c8e5001d2386470800ea91f1fcc162c281058951be0f082418f1609023c8c73509631e1c3c841a188f621e40d084b108a13db639f87811ed94c4e3c593128b7b1e0c2de53c18e8e51ba50ec28d14394e9602093c08b9b0a242e6450b8506142a076c28b01d94e1614493a488830a2c2205379851a4e12241c48326f10aae24182aaa6670a2c99942b5850e0ad2159c287056517162d185c48b97168c2e5532b85164caa0d2c6df03490abe14382ae85630a1c15842ad850e0ab216ac28905a90b5e14482d686730a2c19c42d385120b4a168c28905a10b3e14482ce8dff1b6437f46f98db21be237ec6d90df918de2d386368b8f168c2e345c98b4617222f3c5a50bcd0d06145834086770a2c19d433f85160cfa19ec28b06793e8e1548fa288a70a342294455851a1152228c28d08a11136146844c889f0a342275307851a4c1aa3dc74328f54ff62b793fca91b229443e4505851214129bec28b26f94cde3a19336a917078c10c548982664d6aa43c76f104d521611f87590cd9520e0ef86518e6a1e1c0ff93550ca15206316865e9fa307747e8547f92f200b22dec6d9112e16f23f7c8a90fdd51f6451946b1b9951860da9460a8f71df43618798a84f270c49381f90e1607743008d070d66509a4e8ca0313a151de47f85fca8e7359c4595451824a04a401653e18c3a186c3f093e0a81f07949db49c5941a07da32bc2610cad24f64e2893d126651444d09477281e51ec4698e050e861cf4a39547b91a63052a07c9331342102c4e2893d11a63054702877f0f461e5ca0782710d9206040c288231bea4d940428fbca8f31e2c0ee8240a81f24f4a07542b8eee06cc50a493d926624f43a288d7287d4e5e1439396927b24cca3c851d043e235c4d0840b287e1e8c130826b28561e2c2a6858b134a28dc49e8243263e234c5c48dd9022222ac6e08579119151e6a28893328ef234c6f149c591ae24ca4b0ca29138925164a289610b1551d6a2e858aa8d351a42fe493b935e24eaa39cdf51c0602143bb81b303ee282450a54718a2e22faa37c1e504ba02a410c49c7926a4c340fb4933934237bc49988d11bda271c683940fa8d6137a499d40f1a0e37bca288ddb043e26844688ded0efe20343a2879b0f2e09ac3478b83081a51c46f48113277e379499b8de70ef250644888a35126651ba9dfc083277d51c64d08b83081a10c435e86b91046379c08380e5208d503ea0794251bd93eb62ee86bf1f5951be0729417046d0fde1fb946d857245429dac741276951ae2bd82c6a8d327544e046e78daa1b9aa33c0e5046d51962ba88c8a8c706c43bb9461910e209aa2fc1b3104d51763d389a6a8af162ca0bc51711814efea0b815d138a28a448949c79812077410e878b047a1cec9df8925125628dc50c893d138e09042a38c090e7620343bf945728b71c5446454598a2e08d2a2bcc090f361e5c138868f0d921b046f28de9010a51562e88600a8a727544875451a8721dfc4aa84d9289f14e4460544d8a8e20fc465544b84d64d82a24c40b0b15201e3bb8806a88f06ec40354458b5617f2a21c1bb04695106231845d046950e6a089439287f234c702543d928250ee4c784a8a873235ca0848e9801e27e447453b591364ed2a1bc1dd03f550d603f81fe9ba32dfc0728dd0a77f07749df5433843207a426c530f8f16156c98754318e8e02a40c8818f01820424028804d0c3650be3908218a85b)))) (q (q (ReplayFast.packedGroup 6 0x23829e7c4b111a21aa49e78dfa96ff28c45bf551d87fe0572a8dc67d0da1546641883d30679545ea5b8670a6ab07ec9aa950aaa2b4c340fc5513818a0cf2a88c98b1249543e2d3876aaa1b047c11f45ed8bda22caa85c76f0961504627494112a131dfca83c59b118154164688e02aa071c8c12d54ff8ab6044412254bd8442520e2ac8242a82332544688c969327089c4c9538b809e0ad240ac815102e1f226f7c91b001d16e640b85b90c3137ae08994bd0cdd37a6089823e9bcf077c0ee8b7f04c634126f2cde518221cd47004de58e5e1ca46094dcd80fe520a515c9bb12a513a627494110e8a28ac3d14dc5909221143e44d07914622ca645c72311912e0e28b93fe945713a4a0887450efe1e5ca7f826b191624f45c18de701ca1de408382611a0e0874102820b09a613346f78dc51b9a0784a808de90d7a379439b880b1456173ca818deb0df23df444b935d0b924e2c44988a9002a4c8c2288ff5203e117c82955038b5606ec5014a2b89d250446458def0e8a1dfc3cb826b17060984683821d29fe379c3bc80e5127a13346e681e12a0237a435e8de510161cdc45184d31b8a082c35695031bd61be47be85a910fe17f451588b2aa0706ec37d55018d5a189c089823f127e250c4d189db0c92214c33754ff89d25044645893d04c2341c1358b830e8a1df43cb86b91bd2044c99b8de50ba21a3c10e878b099a37bc6e6873711460784a52823f137a250c3a989db0cd953e646388c9107e151ca7c8670a9fb087412054fb8bce1c92a3bc6e528ee192aa7cc9df128e090aa7bc93126d62754a63d4c7047d53d6a0c88570c9153ce9b58242a9e31f9c2e254ef8182040aa76c71f0c4153ae3fd9322a9d3177434254e7812e079c10c54e58eae1922a71c21d046953861ec9234a9bf1c543918218a9bb01442e354db8fce172aa6cc5d11b69535e12d8135826a04dc01649af80de26baa6ac97d0961534e3f593b2a9a31aac25851bba376456c16f91449403276c50054cda99a1ba2a67c6e7299b4d3c4fe84b0a98f1c2c33654bf8aae0884a3754bd8eb208fa604c5dd0d9d28d62a388c889d3504451a84e91706302435986ad1bca51ec6f34c09a82228d43bf94bf146a50446f7877f298e30242748b83191637ac0d994cd1bca0204405890b1bce1e7435c8de90ba218044e488f32979533651a941129971dfca3e54c98af60952a63cc090e7637ba485c5ab0eea242c3735373a6e612c2a60c0510b9152fe39e879aa967077408981f9261a5292a50c5d102265284a52482190421ba2a50c9610c0151f63a1879aa84f16a40d386f89bb722ac2bd88ce946b376c34784e917063024a5087930f2a52fc6f38def0e76531c6f594b328fa322c3bc80e5146a530449a89370f4e272c4e794c91bd21af46f280811016509aa64c73b0c4e4d0c32485a91e0621fc43188b2a98f30246f7873b297e379c6ed94a10f2613a45c18775191603940d994c1126a238c374887f1bb652843c988baa98b1924a61c9cf126d5306a0b823aa97f376ca5087950f261a3c2748b8318121b0c35c8de51bd2020439c85d11bde202c30089c911e6322ca5e8deb146a07daa5ec1b303ed285e0ee8113142d52ee2bb88c8a97323244638547107e091433794b793b6250aa5ac1b5104d52ce2748270a963196406080510205376e60494a10efe37bc39d84e91706322c13893250f2e37ac38a87430eee06cc6f2946b119202044058dcd0aee509c0ef8ddb0f4e209c10f887f28e351c411a54af84921a1aa56c7590c8952ae0268102914f18bc32c4445914e111443e470f8e1e4d8c30054a98046073a47fc8ff0dc9529e418833ca94b25044ec8a16a947236c4a454a189d209ea9d7d3530d0218da318c6310cb54d1e0ef81fe9267174433644e989d21a3ca088933288d28ce060810892674d1c6f3941119161de460482651a0e0774274868f12661a9c6f28743015637bc39d877f275e37ac51a8a3303f507b60f981eca68f5044274868f0efa1e74a08877d09d21a3ca508de90c5a4d1c0b9865ea68f13a434794111bde4ebc9a354a1a82213a434d93371bc94ebe604873b2822099468381dd191613a434789330eee4ebc0d98a3303f1527e0ee821d047d52764fd936b047d526e331823ea90b16ac373864328ef273c4f342b7856e0c5237dc77528ed13a62749411290a1b1c6f386c91bca1b046f48c090e7237bc40586fb0ba2322c3bc949b28ef16aca3b86e68df7069c3bf8c8b036606c46f586fb1b89526e6f594998e7a1e8a9f8c5d127e1525e0f5802ca92b1da434654938fce1722a48c62d0d0952162749411288f1dfc3ce53bf908619c29bfc7590cd937b60f581a492074d4c42744e989d2322c6048def0e7650443c982650d8e1b2436087951a0e379c6f28de9043a077431385d1120637ac51a81fb124a4dac4ea8241289a19aa51ac1a703623df444d8dc492071de40d98a348ebb23a43d446fb8e7a1bea274cded19164efc6f7934704ca341c10e8c0903ba1cec0ff892526d6090411f8927269e1e9c986878b0efe051c49986d50eee06cc373941b138a28cc11985a9007a05cc05580bb1bca16ac6f380ef0cb6240c31284490eba13a42964ded9bda30246458a3913fe4c343b993bf126619440fb81df03624dfc6e653bf991650441328d07268e4ebe60481dd00f2) (ReplayFast.packedGroup 6 0x16645eb8887283606ec4f5898908e22dfc9e488d1269155261ad836922214d26618843518712dfe47684c9099e1354a9c95090b362f5ca0d89eb11e628c447685170992133c26a95392a12166c2cc8bd70376221ca0d89eb131211cc9a789fd127623cc3bb85ed2692542caa490cb04761a3c03c815906b603540c8854116fd4d26695939527de3a125fac1b10ee62f3a5ebc8c90a6a2294227957103622344a9590cc979f4d249f748ed91da2f3c26a95092ae12f3e26484d52a7254244768bf50b3a2f3c0d895730a4223446a88ebf04c6230446488cb044e144499d8bd70f0a1c8c45492351c7e3bc412d867d07fe1ab4887557d8cfa1b3a9b9c6ab26e555ee0228104aae717b44689572aaf3189c33755758ee655d40fb815902aa12c49a2823aaaeb1dcc493930d0f4e27fc11d8157147155ce0d88d511d46098c0ef8bd703f6249c3d388c10eda1e1411d80e51de12f3e2c088af0a5255c40d8910b2ae6098c5e7840917ad55ce0d885290bda354469487731182077c3c281fb1a8e249c07587a704752f3eab988c10f0a041c5e780eb1fe155ce3b980e3047624d43d3930d13fa55d40fb557191a231525fac8ed2a1254e426a859f083e2fd40d890cf0a52234470048ed89aa54242f69539099255c4ab9859f083e10944765573899e54e426a88870eee06eca0d89eb127623cc26485810b3a07dcab480790e1a51cc40488c111921d8c45488a5119655cc44f87ad0fd20c54abb88af0a52442c873835b047555de1c4839107a6031416b8341003a1144287557582b228e2ab8c4d52a1254e45fa859d110e1ddc0dd88c9114255c4a39557390de444aab8c86f10c644425fac8d117ea4f1446048eda83627ac4798a310376433c29488ed1bad55bea9b953d297d55b6195850caa9b08a42285509aa125532ab5c77f118155a63bb88269823077c6085497a92e33ac0da8be6a92f06c40dd8c56a90b07bca4b534d8d4e189c9a69484aacf163412a55438efa550aab2c1b30e5e08744f255638d82314aab0c6c10f39557e3968737189155769c887170f45556e0ef81dd18c155662a389e4aaaf159caaac12f04b1516ea2d87a2aaa71dfc3cd87151fb14f163b1856b278a3f62aa4c72d03ee3dc44938313269e552486b55518e86553e364879e8e1f1e242e8870eaa9b1dfc3d1871511921634460554b87fe460aaa4c8b10dd151ce39694730dd1517e3bb81df28bd551e10e9478aa8b22fc2c688c8aa871b1c3ce55418e7602049a3553f8ba2050aa9bc1e12a6d54f63f68990aa2f545c12354778eea16aca3b553ba19e1164862553989aa133c0e955378aae4f6a4f2c1e113ca51baa38c5d128e154d644395338dd254c64f48470aa5f0f6419c552da7022402a95cebf086a3a8aa94c7170f35548ea91952b2a5249641b2902eaa570d141ad8359206554a61a6834f207d548ea9191ef202a0d4c8ee5523aa46404c1af91e0aa4f0d141ae835924e954961a683512539548e1a48347203154863db889eaa3f014ca80c7e9056952ce2ab918ca79f3a8c4438e4c8bdb1ccc9e741fd8daa17b44f089eb269e27b44798a2503fa17d4459549b83ba2794a3c470180aa4eca375c7750c4e1bec43194848bdb1b5438086eb293607f449288f313da28bc2f6549b8bde17e44f68a23116551c604094b2a82307840ef8bf6a79f1cb439d8c54a6ab1dd437446098c2a182439247fb8ff61fe43924dfd8ede1ba2496c51f1259312e6fe8df70e661cec39b8c4a9bfb1ca4397872b189537de62b87351df9377e4d186489bab1f8445e4dd192d227aa6e7c1df03f5359e2d586e69a13004c19e4c1183ba34b24f4c9e9130d30364c8810b03f5302e7ef8f6502aa41fa5c2c1b103f5256e3d3823683b325f4a8541d383b200540e948afa82213a4457895b18222e146af8dd4970b1dfc1338d0903ba09bc5c28c0b1be61ce4040877f04ce342459b8ddf268e4cc4a5f4c0b843a1d0c99b87971bee1af43bc80e52a0237f259bc5351181256e27488af2822357c59b482183ba087439781b30eee208437489e113d64dac49d895b047d2cde1338dcf17d2301c0f0826f166e1dfc3bb8c150e5a3034605880b181e3014a0d88871ace341a607c77f0a7e2302606c21d0e864cdc3cb8c0d0d7a0394a808c0e9b9f06cc3bf877704ce373c68281df1a1a209c43f8887117e14fc6814dcf8e5e06cc3bf877704de08740ee93cf26aa37446e78081104221fc45f851713894d560ee821d03661ddc9aa8a30a79f06cc3bb8b7f26ab209c9e789269ba721fc4134dd183ba08743a187971ba21af411993551ba54f3e43f87a728e14d56089949a9bf3090440986e89ba337443be93370f2e373c34786b90102374c2e894b2915f22bc6f3d5051c0122be2748d5f115d2e1e07280d70b6226ec0074a9f809e040a457cde5282222bc4cecc1311a23052457c4e9115e098c0d987770b2a166c4768dd71c0a2e1c0ef8a31104e24ac43f88871192245445f8dc70e461d8c3c284cf04b637e44d0810d0d5a103403f815c91db23446ec8b8903be1ad49aa48af89d209cc0a38de703661ddc36a84e90b2a166c0fd8827124a249c986887f26d61e9c9a789ff0dce16849e78d0b1c0a1e2c10e823f115e221c11a823313da02ec01e806511c252fc6eb48e1953e13a46f0852d27324f7c4ce843311da)) (q (ReplayFast.packedGroup 6 0x7bc31154419ba2555c09781ef04ae061c112809f0059374e2aa93951ca9024e04f8093005931c6060813e8b5b232463888ca81c30384a8484d5099e16b461588d11851158629a82630ac2167a2d6c0e12a12133ca2085ad1961238611382568b5b374c26794412a12038473c84c91c9a39f445184d50bda518c7378a31124a249c2d693491a4116b63bb81b3269e1b9c2d687a726d6077c36a8ad10b021e2c10e9565297e27b4987823f046a08cc2a38e5500ca384405d851701d62cdc47087632675521e38b87210c3d374e26794412a12038473c81b30eee132472681df1ba5518e26794412a12038473c81b30eee132472681df1ba61bdaa20c0e12a72133c264873511a2393c73d81df0ede32cc0d993e3124e4c349a789ff0dce542c2d4868f10e21aa435a869f0d5e39c45d08e771cd61e14212933d0c5a432c0b1865aa6934d2445e53738bb6199e47a80888bd7077c451876f0daa1cd43c381b314620874ab28925124e4c342ad936b13da1e9c9a789ff047e08cc373950b0cce019405d803d029a17ac31e81210b6224264d98908a69322ec2cd93c4825b178c0968686a2070d748f142b783be4c344c781ff095201e415b4bed8f7a227a413c827111354ec22f845b227d209e866918b08ca44f2070c88911a20384675888901c254e426a84cf0992525c65f8be703be209c6648fd718de440c65f8cc91fae31bc21a8bed16be15ac6e8844d222e15546528c8b2aad374611181eb04a92fb665f8cc91fae31bc0ef8dd1219a33842268785044607acab38beca2071dbc394826303f62d7c98689ff0d6a12c2413c4d517ce132465f81df0ede1ca441381fb10fe4c349cc89ff0f0a12c46f6c6a919c137463b7872926e5315621a8d3491130384a84888919d9304e51585b0981b088c6f64bed889e21e445f4b878aae0784a9b822113221fb41234b838ac2095a476c1eb27212226070950909aa2f9407095092a72135426784c9111223b46748887036a14d465e81df104e1db446048ed99d217b444381b511da151c2b58d2b1a66077c60693da91db06d44648cbd198e22940ef8435089e209c866876d2a0d2226a8480e10992222465e956f198d2226a8480e119d206d40ee8887104e1db459b40e1aa12135426784c901c222244768b8717052f5ea0d8dd12a6d2e0e5c181e12ade30e4a318ebe970f158c476888901c2542426a84cf099214d446087630eda17b410e8b83170e3154443941b14162784294936b18264c3c99d8c1e970f078410e81b103f62794493855b0f4e4d3c11a941b0a52380499d8e3e970730c475193cf03ba295e0d8956893d31144011833c91db2344444c0e1043a1354264949711121dcc4768c331d4a077439a8bf503f6521c7438927261a21fc9cc87a7269e27fc3c282330dce28e431e8e9a91db1354070823d282222243b99497043a54e447689e90e6a27940fd8547124e295c3d3945893d323b426a80e111121dcca4b821d18ae1ca44f4893f125a1e9c9a78c4f046a1ba43c28b8293d31354a5f930f1876308420c93c891db13540708889292e08742cd859511da315c39488c10ec61e14627892d297e4c3c61d8c212676305435480eb13f124b63948773127e4dac3d3934f13f608cc373863d096123b6a8480e1047a1354139859b0b3a50444448773292e08742c0873503f62494493930d26d61e9c4ff823f046a08cc51c810d0a52035434788af03160c1c1c8488989aa525c070823d2a1213247538c591dfa5044ab285572ad23b0c43f853511790386a8484d5099223b4a4b80e11112166c5c38d551d4e3bf43bb872f0a8214d47028ec3125a21fc9e288ba925b1ba44f4892c970f22242c685990b36038426a88ed292e54e426487350a2e432caba85410a6a2e1c5d58bef17692e1e5c381db03be3044aab855d1bb23a1c70f8339063243225c3d0cb0e6a1dcc5fa81fb1bc6249c3d3823b06c64362444c0e109aa23b4a4b9509099222246aa8d5318221cd45fa93e32ad234d4986887f13fe4e6451c87850d52352a444c0e12a1223b426a949711122e1c5eb81df0e6a2e1498689ff14721674a9c887110d244425ebc1df1dfa4fe4ab44b87911254e4a8488ed09aa525c070856b14ae167c20f8e050a52433a52bc1df0e6a2e14867930d0a5227fc2cf8a39083e109435a8b8891131324a9c950911da1354a4b80e10ad63a9c7528729111214a46ec841f0b3e098c5d5819728163a6a444d0cf0b3a098c88595751755038626a88ed17ee15ac07088890b36294e645825891131354a848c5918ae525ca058c4f032e2d1c13184250b3d065e39487770d5612c44fe934f27f21ba2070c4d52a7213246199509292e03841318425024a04bc2cf8c210a8214d460a8c3b06720c642aa910281c3043462b8c590e521ddca4b8b470d6a12c44fe8a05269e245c37385a901c204e461083ff02b603540728c4f0f0a18b433040e198ae316439494970eee2d1c35a84b113fa4d3c37488890dce1e9c4fd89d5140a1b545298a5718a6232c41f866f0ce21d6438585d10bb251040cb823301c22e1a476c4d52a1217b426488ed17ae15ac2b18bed1aa234c46948bef83be2fd25f6c777283627ac479893b27de28c46924bd78ad6158c5f98bed17de2dfe443941b0376148421a953091db1354a849539099e132447685170b36) (q (ReplayFast.packedGroup 6 0x18403280d71ba22b4c567807b1f1e0c3417d80a5013645f48ab802d072a032c8b5407b80ca06a42678061173e01ec8ab82f50dad01ee26784d5185201845cf807b00fa06a407084c91c9a39f439d88a300ca035c6e8873f0bd23c9c792839303be2b4437082bd0fe218e429785b7034e073c8d381fb0022004c2d78925027e26c44f686650bb51fc66588b9f1cde03948028107083e1b5e1ff917c81af1cfc2f48f271e4a2e7c1c981df15a22b343708d21022253fc841894102824c344c789bd0cca07ec0ff84a9094a019c0d3819500fa0af429785db1236247c00781c10172035c09d9005002204120d4c06109aa09cc2678061173e0ffc0d445f587b60b5a0d4c4cf09aa038403080650b3a166c0d48e7d18522e7c3f88e69014a16fc39f8ad3159e17d42ee861f102e3f64465884516d117d60098011173e0e4c73a813f022a428a0d4cb9f185239f40d485f50dae39a43f8c08107fe202c7dc831325491b5e6588b9f0db21adc73783ff01ca410408282250c6a05ba2fac3931cea17d43f8813f003a1b5a3f8c0230daf073c340c6d1056e1b3a2facb9f022a0ffc85141a9973e2b4c56781a92652073c3408e75022a17d485c4681a65217cc12d93570ed2178c34345f38e4207bc3438635005906be3b4825a83530e4c12481af0352232a0d7ccb1173e39d40d780230182073c2fa92d9224a08bc83041af9cea32c45cf8c29027e007403481cf035e17d496c8fcf045e418404085f3020917d634b869d1cde17ce73482b78e7e14ba0d7d125221a05647bd41a98db21a040b7c7830ed501962678061173e0e4c2648e4d01c21b642ad85551a42395411380650b3a166c287851111963f646588723114a096c22880cb003a005409f867d0d021dac3c083ff1cde041435680e52089019626784c91c9a156c6e98d2080c313242678e4d15a62b3c6f781a900c2156c6908263292d01860d480611bde109426784d51852132472681df1cfa228c39d8ad115a62b3c07086e105b205bca4b917d1e4a3c9c69081af0952455c4c882f105fa0bec3f6891d228246ac7c7824500ca00d43e9829b0fe217d408f891b12a506be1d0839f235e420c122816702d619f44a190051f1e39d44ed80310dae189ca98416f83be166c131817b02de32c4690821d13ca51bc4768941131e12a41cf8fe2835303842c681178f062302030c4cf00c2045c08dc56b1a41045e03085470236045c21284cf1cfa132472688a309aa30a439d80e10352063c1838313056e2504aa38cb08353151c72681df0e760434122894113964c340fd81a71c9a228c3c1886f116621fca204061823637bc26484cf1c9a2b4c56794971a42156c08b84cf09aa30a42648e4d03be39f4451873b00c207ec492936b131609141cf84a880c3133c26a8c290992393473e873b1146109408b811b01c232c47938f252352051c1c981df15a62b3c16c821d035206bca378941261a263c4de81ff095212942e780610be601e41d083951cd202240c78191235e45ac39f862111ea03049998831102a24bc2718873087d046e08b84cf09aa30a42648e4d03be39f4451873b0b3616541318cb11a42156c10e89e528de25044c784a9073e25a4117811b02c621c485c496990e24b6208dc87120c1045e21284cf09aa30a473e873b0992393408b811b0b36098c6588d210ab608744f2859511db410411792948237064408d9180822f37bc26484cf1c9a2b4c56781170a8e156c2aa8d211caa098c476939117f2518a08bcdef084a051c26784d51852132472681df1cfa228c39d8ad101c20b6408b858d0b2a3c7c78d91810236063c7c480c1145a39a439f89690b9e0184310861b05fa0c242db9151227639bc15e80350d2a4dca4b4c10d03be2b4c56789bd137e25044798969048a07ec2528d21034e10cc0948251049e06940164a2d9e363c7c2fd85f3123a28b49fc88b282373c6c78f81df11461cec03c831301564d1c8c18e69124a17c44f64117828e077c5688acd1ea64a8c8be8f5504c605cc0b18cb11a423ee4851821d0236045c4f2946f035e06a44a088db137a23d42f980889bdf109426784d51852132472681df1cfa228c39d8ad1159a00bc9e2859b0b2a098c6588d210f16156c10e89e528de06a44a0930d131e07fc25482bb057a427c7a99295137a08bc820816300a205ec85192a12546047c08b85f71bdd3f8e7f1822f2161427e9e2859b0b2a133c65884c91c9a098c690855b09aa30a473e821d03be228ca378941131e12a41ca839307420e7c84f8425217a0a841c850bd87e6371a84fc01302c603ec85e94a7213d4f1604f8425099e135461484c91c9a39f407093c501f603f4a9d5545873e4582a9dcdc71cde20ec1f99184a78b004c008839303be228c39d8187032204349e28d21028a156c35f82451cd2250440589cb261a22cc0fd887f034e1e0ca20d5450e2a3df29e2c187021a064401781df11461cec37081311cea1b5c313953113b24c340fd81a728821cfc2df93c50df151063c481df11461cec73495670ba216344de8dd31e491b5e3c4868f1cde1b1473488431016174433889d9139625844de88b30bfa1b5c2954567884a159c097955704ae54eca2055678ad6167aa9dc7170ec654e602680510df154c634788430cdd525e6e89496aa1315a47085497a8a2518e6e8825904ae) (ReplayFast.packedGroup 6 0xb747da4aab90d647b2550c7230e2a0ab40248053043129760dd947294b70d444d082e905be48c2524d28f2482480c1a5856185b626820fdc0671abe14fc26e406791921c543d18d5f0a7e14d42d785411196166426a80e101ae1e0c45d889700ce499c93692570ac2489c1ce81fb094e0d74a9c82b523bd1586178807b23be426c1ae83a303f5019e6af88cb0a7e14d42d788c90e46166407087831176225c26a806707262924144807b1236096400e801b0e3615841169352949329241cb83a72461292694583952479019e6af88cb0a8214fc29a85af11921c543d1859901c21e0c45d889701ae135428b871b00ce07ec25380c714b629242b087bf108a4d4ca9c8a5d25160d2c9634a5d84360424a4b822d003a066c0a286f90ca6063c03c8a5d1a3238742ab8e2494bb2a8464d8a5d182d2a865508a5d18ba155c64e4aa197d6155c60c4a5d8ee606c44e245618e2a13dc4428b6900421582524caab14ba2ab45588bef1491296e38d80c70e461c54aab884709ee221408481cf045a4fd437c41fb912e1e0c38a8a471e36211c27b888516d2073c0fd4a4795422a645238a9b14b62fbe3998bee9e3723446df406791a2019a0d4c0c72a72040a033cd5f1196150429f85350b5e232438a87a30b3203843c188bb112e035c26a851700ce211c27b8885039e1be42d181a9004a2a8408184a680cf39a46518e2500ce307a734c8d11c3937be4688e849bbf23446eb4c8b91a2371a568c8d11bc12a8e39693e6935f234468549199bc63764a598d0c91db2a844688aa68e971d2c12c4885805200ac5b44873901a51ca3a5d5570262213a3a4c88728e5194602681d689ef005c00c8b68894f129c818903d06964152253c4a706920d5c94844a7a4ae0d8c93643b583c208842ab928b094a41441a4823b931a265c27741ff8ef203ac11c407b900626ba033d49905b210d40338e050b5e46342ab8435036252642d790cd00f62f6c6aa80e31ba20ed48004067886a077c10f81b10e76228c0ff8925124e262c4ca87a7130621cc253942104624fbc238846d09ee1d243a58885007602f41a789ed12324c145518067294501ee21a81df043e06c416c814700f607fc4928927132a1e9c4c1942104624fbc238846d09ee1de4442803b017a0d3c077952d260901eea4c8b31165a35542d7807b231a1554721423184621d4411d45db8c320c4c30d4561839e00b40fdc5a30df1035e0328061099e135406b88d11855035e06b806500c2133c0fd88d11a4514be44b88ba83f7038426a84cf0a5e07ec01580190b4615ac46487830e2a073c37c452f899e019403088d115a907ee07085db099e0384032806111da15ac2b08ba10d6a132456884d503f6107c20c93951ba6322c2ae41fb9742077c39a859f0a2e32cc3b98a390ca227f44ff93690f4e4c3439f81fb034e14bc7389467043e14d472b4abb8a82167a2b0c4c9099e0384032806115a210941318abb00f6167c00985610a82374e6e48e131cae0ce42aa8bf8985319bc3a684b097f30c648b54ad191a2393a566c56b292d2aee56b8ad5292d28b602880c10209279602986fe92d3014c02b86f8923f1ee43df884e923b1eb4427491b85ae22a440188ce81af035c476c06511a20182439c281050a129a3f8cddf13f9035e0328061099e135461584c91c9e03843f880d7034e21cc2a3947926d627ec4768a39196521ce26780e100ca018426a8c2b0992393c3f880d7034e21cca3c936b13f632cc26784d51856019403080e1147223b635786a91cd60adc738487b8a1a143c115833c90e7133c070806500c2135461584c91c9e1fc406b81a715aa2b5c2ad81a91c25035e39a8ad515ae3f5c4f28e570a8e156c70988cb108e212c06b47f1899e08746594753851a0a2c2868aba8daf250c4ed89410f161b5a032c0e100ca1deca8346d7822617444de87530cd917c642688ca83ff1cec0fd4065a9320382030c0e109aa133c26480611c22106403281ff0be239342cd85350a8239546e386d71a42155c204917c8daf15046e38cb101c6166c5698acf1ba206a40e7804d08123ffa2f8c4cf00ca018470884190b3e03842edc7832a0d16be43d844e8acf1d8c28841ff899e03845678ad300c238440328b9f00f634842648e4d03fe24949b58783297e2cdc72a407b84c601ea0ffc4cf09aa30a42648e4d03be39f439d81fb034e133c03280611c222b4c56780e103531e0c464871511963df4423889716d1035e3c193e9273101ee2b3949680cb133ca848061899e01845cf83ff00ca164c2ca80e1099e035c734873f00c2135461484c91c9a077c73e88a30e7601ec511892503f607fc0d3807903522024459887f0f063df20d4cb9f0726046c8c3856b1a42044483f81410bba19f4310411b90b2460a03dc065099e01845cf84d51852132472681df00f5035e03284cf00c22e7c26a8c29099239340ef8e7d0e7602049a3892500f74daca7f811a80cb133c0308b9f09aa30a42648e4d03be39f4451873b00ca06a47928f2700f639a404093471f1e249418682fb062627b48be9157235617441d0839f0be239d48d790830cfa46a203dc1a900ca133c0308b9f09aa30a42648e4d1cfa228c39d8ad3159e038406b807b28c6420c12c85bf014a521c7c7830f029e45f203dc1a9099e038426a8c290992393473e873b1146))))) (q (q (q (ReplayFast.packedGroup 6 0x387493c889f0fd249d47f1c36923c13f5e6b58e1b101a221ca3981bb19353d5618c926f206648a40b283b321390db62198f7b00ce357c7aa8e4f1d0e147c7dc8c5d0eda1e0c3bf8785043e3a947538e9b03761ca4075819703fe2eac49a89371f9e238c4b683eb083a1ba470f846106320db27aac43306863dec03388c91152357c7aa8435199214a47dc87830efe1e1476083b51d7606ec0758197176a3f3c212841d1b220b4471382910572474c814804f05593f3e2cf826901c213727dcc06711813dee03393df11813d5621980671eaa4f7c59b4f5599660d0c03388c91152232c6af8e570a463d545fc8f7b1742038c7da903309da415a7dac0671f1f502c0834f7b884a10746bf8e1305a20ae42aa831924553d5672b85230b3e3d5406b84dc9eab395c10f825f04d209b44d78ba1076a52fc0718f278ee6256e4ad893e9e4b372421a8de29a1f23446634c199952038c5cb4a138aae155468740678b36019a2aec7730e5206ec403823510fe1e9c4fe84b10d521bdc74d4403924e1e9c118407ba68a08da033c53f11921c546af87a30aba100c5fa859900f6100c509855d11921c543d18d5f00ce0a440fdc8d11b11019e6af88cb11921c6c29f85410a6a1c543d180670aba284c201807b09ba2a8460c851703f63c9c45d887f13122b8c7a9889716d2211c7348f251bdd3d4e4688cbd08e654aa571c8d115c926264688ae288e7506c0dd89eb131211ca792c8c90a7e150403d8d5f09ba2a84509831923ba478c1ce8f249e4f357c46488cb0a7e01ec26e871b0a8214d438a87a300ce15745098403154230643c188b91c3a374e8f59223069647ea60cc831067e0014297801300461e0c45c878503ae30646e98e1d91a24f3a6e9d02524460d8c8fd4c1988be11841489135107636125fcc3c31e3514be9be883126561daa03dc4031426157446487150f4614d42a088cb1abe01ec5fc80e111a2232c5718ae51d0a14bc41888471c3a0c641f9925a97f3106478d88d11d0a2fe470e407b9abe232438a87a30aba100c50985350a821c8c4658dd30832234478d8e851c3a1564695825900f630626e9cd5f11921c543d1855d0806284c0338535119603844688ae315ca3a1429784ed1062211c70e83f322c9100e6e980d708053c962a0853f0b3213749128aa1239a0d749174f1b90620cea201cdd31426157446487150f4614fc4688d7d08063c6a78fc55725493c6e033853f1192232c6af859909ba07ec78d4dd380ce10d450988c90e2a1e8c29a85410a7e357c6e98f1f1b1e166426e82911542100c89d4f1f9ba6157403384351426232446585350e2a1e8c57a8cc715e622842cc84d501c230e43c1852f0e76077c5c2884711e622ec7128a2f10fe0fcc4598863230914be3c1852f16d1374e468855c99170d4486c4a138aba232438a87a30a6a15045098ad096fb0b948e74a138aba15046af88c90e2a1e8c465853f00ce377c2cc843511421c8c06b84dd154226845098d030aae52fc0f0917d2282250416d943a942710d412c807b1e36284c6d79557081a2df2509c5550572455a2aec0670a6a150429f8d5f0aba378c6ec84351b9115762cc8d5f11962324391853f0a8214d40338a130aba322c6e98e2704b201ec1f98f1a9ba7096403d83cf2aae3c7c5da455d9916157412c807b086a374c1e7955717423c7e2048f1ba2fa127c8a84c8b9d0e157412c952f00f6306470f83cf2aae2eac204917d09da459260cc31922d6453c1ce859922c9284e6af853f0a6a019c46487150f460ed42a089af1832284a62eccb3199210d465f4a13935e145c26e8c5d01ae078421a8cc918761dcc10e81b10e6a284a62ecc331c9e32fc7438c11156130662cc8c1898ab0c0c1564c1989aa2a8462e8c191cae31546c84c5d9c9e362c62ac403052244ea60cc4350aae35fc201917c935f348c62a8d2c876b39f476184351d4d019e46487150f46357c29f85350b5e150428b88a10e361c8c4658067062e4df4418833f000a0cec99580130aba0f0c3b5878311721e1407082ad135e30641da8cff1916352a1dacf1b076a31746c54f1b9b22317620191789833306462e8f1b11a233f46458d489e3708ec4688d8f1d72322e201883b252131764688d89279e0a449034c1995562fbc1da8bf591a239325f7c8d11ca92aae4688d20935f246464589af15a2377c11dc2212a6e155c11d40678b32019a253c4a715560d441a79054955748141ab9016894f49b48ef83692061019e03388c90e2a1e8c6af853f0a6a16bc2a08aab09aa038406b87831176225c5f78a492716129a5f7cc15192e378c7028dd917d7077c558c73517e92aae4648d5f0a7e14d42d785411196137455081fb149226848bc915305b644f2524ca4915564a441a2920495570d2c1a891ec94b7008c0eb4a49a4da495c1ae91de83f722a4391871505120b4416a884700220074010806b14922da2033c53f119222a439187151196357c03381fb05120b4416a884700220074010806b16d21374524c21903ae15863c1852e83f7019c6af853f0a6a16bc2a088c903f616645508a4923be49b492b922706ba1582524c8c90a7e150455085991abe14d42d78a492522490c90283450ac1292629f8541154216645588aab14b6292443588230c2e21a49464ab195422aac558835113412ac6555886b2462) (ReplayFast.packedGroup 6 0xdb403385810b3e134446088bd0f06123c4578acf959e2b5490a836124112b561ac835d25b92b3e8f892a706ce4a522aec0670aba230253fc03f008600ec7f9482189d613b49234787891e22f22aec36d0aba123c308c06711791576033843306da15749ef87850efe1e0c3b188c91152229439187151196357c45e887f113218440088013003213dc6e28831108e0e241c7891b083e108c022805115424c9c36793e104b62082308c36d00ce22f444c887f086615749ef87850efe1e0c3b688c911421c544658d5f276618442cf8389072203842688831018a2da41a08105109a098c0b9817b27c21e1c53f86af0d522c5a53fcb190d362c823c3cc4b00061e1c5488a51010a2c623c3c787096227ec4fe936b269e29fc36a86e5159e2b540f094bf13da17bc5764ad591a22ba2567c8d1150929fe5708af1297e29fa308c36d00ce22f444c84330aba4f7c46588c9083e10542118611071e20c49998989804e2da2308cd5f119222a4168806715420db445e88990f0a1e0c9d9887f08664f7c3bf8763114a1c7c39187151196184408280270182371412d86cf0c3220865e2882091131ca4a6648218b3a134444491bb16ee31fc5ff8da9104233f2444c8d122de467c8dd84eb1b2115763c28025002e0a1c1458389071e108c082436d8866019c6af8fb90efe4f7c1b6855d15aa2344567455d931210d457b88d115e50db67dc878301c2157403384331f724f7c46488a91abe2a844448ba306da10d460c852118ba203463b4c1998322224033855d119222a45508ba31b0f218c96e4c199112019c2ae88c911522a845d3cba309da1394431927497472e8c27684e524e52e8e96d84eb24f50db646488a900ce2a842ae84331f724f7c3c2877f0f061db41b688a50e3e1c546af8ba3076a39ec6bf8dc91ce21ca440786a91cd622f444f87e70fd2187c30c838f071201e40c180d507d62e84258815f122e28125d1cfb90efe3862444c06708663ee49ef877f174630644444ba380ce10cc7dc93df0f0a1dfc3c1836d1abe0ed462e8e571bc63a042118fce9113232403384331f724f7c3bf87830eda228444493f928e6343c0dd8b8a9557097c12a488991a23afa2aec06708663ee49ef87850efe1e0c46488a91196357c444859f1f9e038426e825f04162a84555855d1b0e2e8c21a8bf5174e116c893849f21f12fd61e982d0974710cc9ef87850efe1e0c5d18e0d17ea0a3c22d84631ea5361e2ae8c19101a10d46c38d8518ee2db47aa8d888abb0ed44d78c5d043a3a0421a85210aba3a92740cebb176a3d547604aab955635cc5c58e19174239c41da89af1cf61ab4a5f81d98e52076270cc80d1c392aae5508e19174226bc7278e57155635fa70cce191c3b23446be4e1991a239545cf8d211c9a2aae2068f1e91130c5c03384331f724f7c3c2877f0f061d84465883f119222a4452871f0e461c546af83eb17f20f0c211841f06e64ccc91a8aa1117a006c0098023004e032c44f87e703ae4d5c343868f0da6187c03c859d11122aaa6b9ce4f101a35ca706cbf508b6117c9064bf5a24e13948904ba3974632d47418e811eaa3a125f7c52114152aae5558bf51c9d2aae5c58b4f155626ba5c5cbef1cad2d3ea5f8a13128624544b98b4f171632647068b9781ca057a5a7c3bb0772044415c8b6a93132624573436d80ce0db446048738d721e5a200c26d0f450db621983431ef6019c6af87830f0a2d3c4398e1d1f6a0db42cf80e109ba082c5cb903f1fe2100422f84632032417c5d7c7e9055d2e5e5cb80eb01c62eba1b6ce1d10e62d3c3bf878306da10cc7bd8067119222a46af80e10686232c2158aa1079238627aac1bb032d38764398b4f0efe1e0c1b684331ef6019c46488a91abe3f3c212841d05a22a8470ccc19174d11ce4438472983320344688d8e974f492496d849f1bdd2a866ea881a90e72d3c3bf87830eda0db42198f7b00ce23244508d5f15423f3c2128bef0a52117422d8cc510e631e25cdc59d04a92d460d981969543357c465806708660d0c7bd836d0f061dfc5a78fb50f0a2e6c5a888c901c20d0c5fc834309ba16745508ffd069a3fe25a8c59f01c213741058b50973730642948b9796a6039c6614b5196a210042948d0e88032e5c2008d7496a33fb422d8bee969f1e143c1843306863dec03388c91abe2d442cf8fcf01c213741088fb51736147c2728523169e32b463a80e7080241025cdc7850efe0d0c38f871511962e9c5cd828b10620cfc78d8013004e21341568b690d9e37543108bc5241641641ad929897374964819836324e92d463c2877f08660d0c7bd80671196357c5fc8e1d1f6a3d545cd884d079e0f243678b51174e49bc24f9228974f13b482b835725b92d465d384ed20ae42c45a892d8974f40cc84e927116a32e9c0a68b5097373d545cd84351c3240cc5d38b5101ce32e25d3c0eb01c62e9a70cc4ed0632415c64d80eb1c312e6e7aa8b9b09da0c6482b8c9901d638325cdd26f20663f5c07580e317353f5e64c8555194d3d5628f84e50a4613ac5a78cad01ce40d270ec8cb068610cc7bd8bf90efe0db403388c9115222944508d5f084a10741688e1d086a3f5c2aa83191eaa48ac29182b918e93f5e4688e109eab155418c926e9c3b1e1470e8ca71c0e392429180eb1ea938763bf87830eda147c7eb83191eaa)) (q (ReplayFast.packedGroup 6 0x3a6a52eca5d0572393c7538f55175529767098b951eaa390a4a9c953057223447088a5d1c7d254e4688e4d14ba3a8a298cb4f0a6224664688cbc8a630ae44688ca287d7019c45e887f11821dfc3b687631192229438f87230e2a232c6af83eb0a1e1144983801d002a254c57b880f101a14c416f8919162e06ec5a7ccbf0572329258bcea505723902298cb17169e14c45ec81bb10c643ea298c0e51dea3bcc35a8530969f32fc5af8cd9194a187c30c80af0cfa2aac637855b0222426258bd0111fd211948144af79ae620346598e711742384c07282b910c640b24a9c95315a338746bf49538e9620940dd88630b3a436248cc86321e1209664088d118fd1d2e6d585af91a236a2298c1bb11110fae18b806711821dfc3b1876107d60db4465883f11921c7c39187151abe16bc99980130046032c0eb825b0d0e1a3c369861f00f214c43a5882510c64812412c82508ca2c5a412c86322391d2e6798d73169e35d2298c59d12a5112623290f6883b019ca05853100060c8c41288c90ac2019c6ea87ad06da22a445287231196357c212841d089226843a58ad11f722fe49ef8af712322034625d26b24824aec96284e7074e36ca5fcc451089e008c19e8566974f3e4c8ae82dd228d2e8e4d0880d26c92e6e5cd82eb05be3ea25cdd24105ba3f124a9d13d22a60b7c8c9453180060c8c412853100ce232438a85611baa0db438f88cb2ad618443f387e912a6213420c86cf134218645e2923f259e0b7c90045318a620c8c03388c9114a357c5688fb90ace113a568c0670abb226445e45318646158446583c312a5135e41288c90e2a0c8c2b080671baa1eb4001836d11521c7c4658d5f118222f43b0877f0f0a22643f387e90aba107c20a842306ee213c2b385af174e2b4433e86d30c3e0114298802303ae2e6c26b926721564b1491e911705be0ea42328d6889af357c03388c10ace16bc1b684d724d6490488d90ad09ce0ecc2328e0889af357c03388c10ace16bc1b684d710c649b226bcd5f0b5e0db44319243215e447416f846509ad2e6e902886324052b4603388c10f0a1d8c3b088c90e3e1c8c34380c10a6200445cd813a904b209419149e993d22b44932836520612b461a6834f209d27a68ef91fd06a6405a4a9c0e1085520961a187ad06da019c46488a51196357c46088bd0ec222643f4855d104a2bdc1e189e8904b159c2d784a68abb2324454871f11963ed420e855d109d0c8e001836d00ce232445488a50e3e1c544658b691b8a20944188847118222f42b387830efe1e1444f8787103611ec191483d907a254c81983512031254e1ab8fe2907b4174907834f24e92086410835306ca47a2410d039069a4082298c42b020a0e3a224c581084609a44574323913e123c22b8581174e208419180d5071e10ac568852d13361f6401d829d129e254c22488ef0a6220f4117863f17461b2c0c181850c3e1c048664ba7a5762c5e43192bc8647227c247858110422c5c5d1832310d24b52191c45706462194296499ba3fe139c8ef452da58e139c93643238a5a266c9bb8865258e490c93683a706452e8e9619201247e4b3c93483a705be139c6b64b178d9e05f42118ad120a2139c81848218686129c410817d15da218c43692d095db49ac1aa92d48f0f019c3c3400380ce23244658d5f00061eb4576878791821e0c070400380ce232445488a51196357c5b48003118222f43b188990fd255dc20f841505a1000e46485611196357c454800307920384168400391921c542b080671baa0db445488a50e3e232c6af859f01c22fd416a82d10022006c00e806b109a541c3bf87850ace042422a80030f0e0ab2001c0e12a4630644d08fcf0d9e18845e2920100060bac9674acf901a48da4c4c6a903be28a2410c1070856548a2aec16502fa1a1a1b6c55d00ce23043c28d5f1192232c1b68acf117a1dfc21993df113226242678aed10422b4458b883b1d72234475d4b17a45e492c1aa834d091e4762410c821245613949144aed91520b4416a884715d92b3e033836d0aba10cc46488cb1abe2b3c46088bd0efe4f7c44c89891152127c267881b174e2b520fdc1fb1b152b8616f82e323dd032612480c895ab37bc74340c9819204ea567cad50aba0db42198067119222a44658d5f118222f43c193df113226245678c1915c2109420e8aa113422e8c6e582b91b652b3e46488cb0aba019c21988c127be0db445e889913121e144548b17020e2b3c2678aa105622fe2567c067162e2324454804f159e10945508bf9a4f6484c1a692da9703009c00c810893130a2c4188989067d2b862ae806711821e14083836d117a226421993df0efe1e0c56a8457119222a44658ae118322fe45c0903509d62b465688de297032fe45c084eb24f6035c40d4c198b02167c26888ae95c32b541b6845700ce232445492db01ae2a8256ac55d0866019c4658ad511821e149ef8bf915c2041c58b8d8710c6041c93e906309d62e065c08c8901ca377258bcb17183249f41a9906298330d541b59034962f4b74937835720ad2b86465855d15aa019c21988c127be2fe41b688bd084a2c5c570848f242a48241aa91e2962f268416f848f10c6485257bc3c310f62fe2579c22d0ed52bb600f802116d12b860338ae124de0d3c82b817923352b861b2834d206a05e48b54ad58aba) (q (ReplayFast.packedGroup 6 0x15a4559806109520ae41c3475b8b4e1694086811f0d1a2c8231ac1270c6a1a1a37dc5d10ef21ce42d581b30dce1bec4f089d5269913c63bd86f889df13c43ad84ee933f1cbc4cf4fa78e8a1e8a523c0cb1062291a7cfc7fd15413e6e008801302891206240850e9dc70ce419d80131dc527ce14089f29ef70b2403b4447888e06927aac4750a293d4e03580ae9e3f0a2c19f87bf00593b8e3d682b09d07031419c4e818fca387602782b09c3305b41e581409c1b12d46f7c7fd05a1377643a843e9b4b235464b4d9f844251e26c3c0a704e930663f2830b00920ac217fc2ff1831360e0448d7391f625426b4c20b04e933ee3fe82d499e734f42d58d3698ef11d426049638a16258c9c089f0989721d40ca843c98331ff403582d497f7200c1684bf988ee143a5d1c06f059d2df67168113171d2d3e0a4805d010d2bb63988ec895a31f7443a888a9537017c54d4aad90060b4a553c3ad017e0c9254ec7ad10352a6e3fa82c29533032c9994a978e52542a545c8032709128e24788c28943128c38684a09513032c1e8833c950f00d49824a6f80764c12523c3d9067927a604488fd937623f24cdc74504d64dd24bec8430d3e19ba476c87908a11e1e354869f0d5e3b8a2e5c6130fc6012c2e5460b8e42182c10c47538e5651da308c06f123517ae381870b096225f4120452d8e8202740e5821889af40fc8f783692539112619d8341018a0e421b6c80d1016367a131d1c7230e219c8e2406786f6013c08440039192229403388bd04c6000c3d888c10f06227c43f87850efe357c268836d074d10561e1833c87d70fe415c9236874f2ba452c8b29163e29b44c48b30870f2a544688a9086db2344191cae514a229a4a2f8b2484c7019c3d9801704c6230413ec7830f0a4eca131c28b050e0a243d9836d00ce2324454871f0e2a09f41918423070e167c137817302f6186c40c831504c621ec54988d1151d0c8e19188ed0efe3ee2191c28b00ce0a34143836d13d2230400b80250f0a042213ec067119222a41918aa106460a2c033828d0a1a0a1c13e87b306da232445482d907d60e9c4f48a9b082a47fc96092b920a2010c3ef829912a2500c2248a9d0c8214b2224c6390b6217a440c441580ce0a2c146850d1536357c54c8aa70aaa155c54b8a6f0832167c133825f148e035a1f5c28b050e019c20f838886471e1c19143a7802e0094081432385160a1c00b8025051a0db403383230686040c4f4432380ce0db4131886f00ce0db4145828d0a1a0a1c14483eb064647b48ef91fd23fe47441d3899b155a105454d43eb8516019c146850d06da357c5448a8b134211242aa83eb150e1054944444995260a341b688c90e2a4a2c468859d0f462a3a1f5c28b051a15542738a87082a495a191c2630516005c144828d003e0b7c5cd9227247a48ec05784e709a20834224875284c70a2c146850d050e0a24901924125764b14935834d09ce0e9c54d8a8b155a0b6c20a928e80070db403388c9115222944658d5f00060c8c2cf84d701c22b445508aed28160fac42695070ec61dfc2d782630aba1b2c30888991f9e13745e282112556493c9719219259e27d41ac844f267626822aec71f0e2a15722d7c7e71179098e03383230b3e0faca83877f11962134a0588c91152135c0708aa10e3e1c54131855d8c3e18640c086ce84c7019c191859f2a0e1dfc57687cb09ae03846af855d0b5e09a41318cfb10162c5c2f5880d1b3917ae40685ea962f203463e45eb9b06367c2f58bfa95ef202c63e45af80ce2bb4a0588cb07d60c8c2cf95070efe213436588c909ae038456880031abe2f142d784dd04e622649a445af81c21344105821110f62aac2d78825037621bc8874aab901635da2aec0670646167ca83877f2816232426b80e115a2000c6af855d1f9e1374108887b1afe2de46408da51b5a3d546d5455d80ce1574576487b90f60ba417182ed1f3521ee55582eb05be3e9a1f5c06715da2324454832309ae03845508ad107d621ec45e4aab96fa3e7a43dc06728161eb4070859f119222a438f87230e2a232c6af88990fce2304ab58fcf09ba1d843b18aab0422187c42786d30d0e21ec1c48391018a501c082487b80ce232445288cb1abe3ed45fc8ba310f63c6ca914aed9192232c033832309ae2b441b688a516d220c445e8389113e306423d8a4895a3229445e89538fd2123c44f43eb89ae0c8c03388c9114a232c6af83eb12a60e2446088bd106203143b1878516d20d0444c850f1f9e114452ec0150209254e03388cb1abe10744a98c191f9e3ed24a9c74b24e648341a2929a8e971d2c1a3835923cd1d2e8fa834d24bd1076418951287d7019c191800306da23241f5841d117914c6298920d20b60d6c94d45318a62411c1ac901e8a630d941af91f487d70fac26bc7831f711076465889908f62da495d883115da23041c8856718950fae033832306da23244528d5f1f7222f444f83910f5a2fe496a886b251d0c8e001836d00ce232445488a51142232c6af83230f5a37542b084d72816107420f84150846230445e884f0eda1dfc43f88990fce1fa41c783eb12a614c4568874b104a06ec52e8af728e6369257bc0e516ee23445bc4a5da0a64c1c7fa4953a482492481591d724a24934983864121f208bc2328cac8a631dfc3b6853112a62c5c52e8e390572) (ReplayFast.packedGroup 6 0x5322a66c83f28754d6635d9358a99315644219516a77f17449df54c581f623faa59c74d046d529e32994dca6e31b1c9b854a38ef203ac11b548b886613ca955d2ab048502460489127031951de2ba85678a6e159a70ac5531c29519e31686bb0cbd51860718236a88b15b429b956ca88354e408245bf8b7e2884a9c896900b150ee34894d8a58b26e4962542f881e0ff459c542981fe0642a03c6c926e14feea7989a4a7d319e439253e1930a11c29efc1130c4e53dc11b4b8d881e2e329eec93b13bd4f5647889aaa79f0394a6290568acf0cac2b34d93901a202c6c953498c4e4d229e2c80d1b194ebe0f385e0a733189c95c51d7a3ae1daa9cac8ab0ae2233a9c8c5dd0d7e23fa9b9c899112a1f229b4c11f29f14d9e353944493a71ab407389d325714a8e3a192a2a3af475c2889365906618da9a1c69726854d364b085fca6931a5c33653458e36231a0eac73d03a94ce62d293fa93a7056c48b89d2a64f49c45dd531d921e057298ac90f02b54b760d384f0a5b3202c72c52c591564b062bc88cea577238c37252b98d5a039c41d8648a5574db40ad52a59156231a951c6bd0f2d10ee4f9805f08754a8647d8088a52b3b6431386950c914a2644c8895137149fe44b8f7ca4f71afc99c5279a80616ca938c695023e46aa937c695023e091ca5b91aaa4d70f6c16a4bfd8f621ee440c406980d204ea5a1cbfd01062d0a934c05729a516be2d785c495431fbc55052678f5a4f52932c48d24bb014c15945e38bc600b2928c0c10275493616782d100e60f6a923c73d03aa524c27845c98c1e28842e44fe99076102407390488c9703441a045e18bc23fa2323c6470e9a192a555c80d155548fe3069366a47b04441ff815a9c3b1fa41c08e1ca46f1f9c02893b2a4631fa4159522fa6d64102916c5e30d19489e2b1859ea4271fac9c5520b8ac6232a904c5591b3d0fc608883f102b5302630f8c090c3947ae08994f8a3c7177431a51df8d121a342ee86d2a3af4d7c2884bed8f5a2fb28e2c111048546ee2b4800289eb0c6427a51af944208628d5c8432af146a600880130275469ea14815ea3371d3ca7251938eea51828bec579058d45ae8fb904f24c1457619f87ad05692c5e2d286db0e492bde58b881115ed449e07a80fb005944963a081c7291544861e483c5119d0b2e2f186ca825704ac1658fbca2371c5439188ab26214436388871d0431374e6e9910d06ba0d14943510da56e0d4493150bda17a0d8c1a4927ea17b4aa41ab925ca163078c0d250af83ce01da7bdc5e11ef542b67fb8fe706ba3fb2855c713285d3ef62f080769f5f02a47d78fbc91ff188430d87e32765023e3a38219015a1362046c8ff0bf900060468001011d42a60f380990431428e2b988e0a13f1e8c38a9062a13715cc98e509984ae09643b19528a0c715f446450618ac216b282fc8ab114a1142345c133109a1a2a82cc6c10f321c4c38b86870ed2094a6b3c7751acd08ee21a823aa0af1de4a334b8583be2e12485c72b1215414639d8d0691131dbc444460b8e26182a827c3452a4937de2f68df6a0830784a7f50358e764d1a818c77329c52fd64018bf490e71df4439441590621052033c0c500cd31560248c54a0571cecaaf502983e253224c9c56f13250a6613f829888f300f423c460787a6181a812c7290ede533a12fc1e504bd13c639e84f088031d14200500584ce554a800c4992a3d16f639f85bc9fe714e4213425f84be4e427f4c6d927b93f8e34c85d10cd53f5e33f884e819b1dac06693ae9f9f089c3c2876a9f93089c1294fc5810254727d7c7b90f62206a563c73d0ef63c0a55ec5a30b4a1ee43d887430d92186430d80ab103527d63628ac690f721ec55e89f523ae0b9c7d74fbd8b4616943a3861e96430a3c41e836710411426284876a963324ec11c4af388920e22571c77716312ae64558ab89597168c0d381b10df21d0452747f18ee21a4c31387f1152d2b1e2d185a501521d1c30d4abd90f63ef48fa82dd246d29c63b7807b152d01863e4806115c6235c5388b150f9214fc21380030ad6158c2a38d5f15d22ca457c8a8503c22af411081d8957b169c36d802b004e1aa458f878515e529c657188d70f92018458a8b2114e12ae60f4872494e300642d386db0056009c6af800308a2158c2b5822d0ed61e0c0eb8a6d0f0a1e0c3b68d5f000615ac2b1854714e23f145944a71957a29c455c8acb158e087ca3787290d5253527e2c1bb219a3f1422e8fc89f8b1db4444886921b12c863e48b2116293ee6290821f04692c86015802700422c84134825f262a2a145218d5f14da000c57484510ac616442b48af9156e04ec2908435022242a2590cb211f6b15ac0014fa994724d149f74df9843a24b4a5f4b21a62a2a1452c8d5f14da000c39a8ae903620874aac41d983b2090258cc1bb043a37e2571c7c900c22cc248fc525123d2a060758230923f06ec3bb86f48eb7433423090c4870f157c2cf4061804e234c4688b11000615ac2b4856315020d0455983870eb601821c3c8d111a62c440018569156600846af82d70ad62a042d385a5123e018408681110d0e28fc35d86bf163a2c642c980030ac615a4559856b0b46169c36d802b004e48b42d58b250f062bca030c8d111a62c44001856b1502357c57181e10ac62bd41108547048e25044c78b871146)))) (q (q (ReplayFast.packedGroup 6 0x577465247018ede1dc43b98cdc8bbf09a405484230e8e08642ef80fb00a615041c845df8bbe1eb413484230e02406c2a093c900060e242b4844890fb1f84380c5411179177e13484d101521d1c10c85bd084650a4380887d0bbe187c3fd86df03ad21f62a0826909a202a43a382190b7a075c0ce84cb003a0b5415982690152108ca148747043216f438081a7103621ec30e861f0d1e1c7c268887d113e22f243ec87d10fe23444448daa951f234464047bb8b7a09a4054842328521d1c3d987bb002e00a426a93b309a22a3c0eb8218951f02a440d94868b7b02a421185bd09aa09a4a038a93050e0a243dd87b3151e206c43d4a938b7a0a1c14487bb0f6602a421184d5103621ec4688a928b7b16f426a8fae8b7b09a40549125084650a4aed80fb01ea449c99c90a909aa16f43c195d927ae150445f55e18c92530c11c55df81960d02aeec22124dd576e21185bd0f06548c9da854109aa0acc1c855d981521d1c30d861f02ce206c3fe90aea6c309949b055d7a7da18b438d865f0cfa233a47ec577044e23244658723148e096a000c7d10bf2000447e85b0abab0e3415655d3809257463f282b2ab9f032c19c55cd8dbe1b640eb51af8e82072c8d755cb90f2113aae4c22103c2155c123525d89324972a81c05d0062052404449578fa227cc2d889b312ad475e1c8805305660e343d680cb07aa0d0280cd41b037627ac49d823086cb0d9480c491b8aee089c8eb4611819a540a240c493090107be48d861103de096a2dfc73f0b7d571e11781c09b5f36fc6e08daf1a01571609793fca1d7006c169501b891e48c253fc4870559135e031839f058500f653f803d1fce010480d403d807200f48754365ab8a0d941ac835b20b90d96ae2904906ca135aae2c36706d20d7481f5019ab8a406480a836b09ad40661b09018ab8b47dc810835f241d570e8a690c50dc6450a2b6c55f0ada136aae0c1b1140d520e4ea936b290519be3138697022a19bca29d453283153d60cd81ce9f8b1acc7e250418d56535482054cf9146500282cc13120b209943b087630d0e1c8412948df8c4e1a5c089877901ca087411f94cf127e250c4d1891529e903662d0895712ba26cc46f88fb0b62036404455bb802a004c27f8379067e1ef4229407180621f3432085f90b6101b603680710e4a083c26d559b828e566c3598eca97df087c5f754699b723e9c3d1877f2932554481587150f3a36f46db88c70d1e1b0440585ab107e36eca1d85d128d136ce419833c9b5f56ec641821d0e6636bc29f80030a8e36cc2138c031b7a56f60d9949aab7756ec6d98c02ab77320c10e8733036256fca4d4db39f6a34040fa8c832b7a36f49da8daf2b8236ccab795baab833ed46808c832b7a36f43c18b36ab7b357cade8db0ab7f151c00155bbab7636c2adec1e12b7a1cb4001854715c613446d755bd843a21fc4438daf080214fc6df95bd1b6207840018547117e07643c286a91b7156f60fa95bb8996300aadcc1b3140d56de110854d04854b06455884d258156d64ea936b182d30a64a18c2913b61c0c3384f7b803e009409d409b81363dea8d5c6952355416613290589bfb1ca46fe55918e5256426b3c72b1acd42a63a390a88c9720cc32541fd8e7207f20d4c6d903511bae34d86eaab671e0c45d46d78d3a1b5a2f9c1eb0be51bee34a86faab6318bc41a55af91ae2f02ad6c8d71db556ae08981111c7956a62a885531c3d533e08994cf0cdd1d6608f8758a0330d8c80c4d9d96ea02046ce55a78dbe1b742284133909a04ca916c62d2459569634f811f108630a4122557f8d5e55fa9bfc9d526d6044c12282430e164dfa962c8ab0af2547c962412b8d7e04aa8f1c6bf23c5568e38b84c0ab43156473f559f909a3b5aa87c6db2a1d5676202815aab371abc35a8bb6ab33200442755978cc2197431686d0ab2b1b7444f413382661aec3168688ab2724844db55918ede1b92164c2c9215d563e05a882310f537ae314875c982f044c6f545658aca15a460b4deb9bd61c2c338558d82223f12ac5c84d2b11493e110924eab1318b435b94e8ab0f15d42d6558586322802ac1c77112f5280612183bb12e6250a3acc8c7119220fc2a38c2904861d443ac84b1140219baa68c77129a1531e31394838226531a614c94326d6276c4fd8c28a49f0444a41521983ba464a7eacfd524320b7492755818a463ac2abfc69f1d8d55de2ad821d28dd542e313950aaaeb09f445d55738a4613a2166c56d059955c60d986e8aadb005c01481ceaad33a248be8e28aacf031c084555f8a46528aaacc0ab084250a2453c7850d8a02ac7b685b7112618744538814aaaf1abc3548ec4aaa70d448b445c38e82539c37c85c3005954ee02981d6aa631fbc99188baaa5f15d429d956caa57449c0c3552986d246124afc88712bd38562a88e14a9271be4a498f7ca8cf1e1407f9466aa4b014c15655238e8e072c2df551f851a0a24260551d909a1b2aa85c18703220434347866ca88b226c0ea444388865112a83c57528b553fe10e81b1293507ce9b5894c825717743454095812a07cc09554f7851a0a2c28654f3896a2322a14c6c52851539629394a2a7a704b49e954e38aea232aa6ec955196d5366892802ca80307842ad9400a87b07842ad930f057250f2a69c04d03a1533e4ef8947047d532634d85d1023e) (ReplayFast.packedGroup 6 0xc9a06ec8d922a2037429ec7e5057f1ff440d40df857e0b54039872481bb432c89d91510ffa00f446c80dd01be0b5426f90a91045037e3fe8f1d0a790376865913b22a21ff478e803d11b2037406f853d893a12ec257800722f245fc29e93d9231114f63ef819508be1b8c43a84bd91ba10f206fd0cb007e1ff478e82d509ba007403981f52152001c40f917f0f5e1f2c3f08451231245e4235894a81bb432c89d803f22a21ff478e803d11b2130c15f82ff05aa004400d805b00de01cc392800722fe037429e848b08ea46248bc8195001e3ffc0818615031d03768a888d90ffa130c16a801d0b02206c8bd84572276432c3d787e10936461422a836709c628444f8403d807a037446c84bd0e2a1c8c10c84df09ba1fe406f853f0b3d21f64a886e324f11fe63fc84bd05a20f141e488ca807b23648639151007a21f2490c46b13e121f67c280330ff2457c38f87151046206c2f487cb0fca1f8c3f0913722b2186c8b1846b0dc616cca01895113e20d0c1b483671ff645540be84698b3210c2215d15f1046206c2f487cb0fca1f8c3f0913722b2458c23586e30b66500c4a889f11a920d0c1b4914f1ff6031420a403d91b21fe48a8915f218e11a48ac804110fa10ac01e915712420f3c1e1907b1046206c8a786170fca1f84414915b226e458c31d8351274a4e9c553492191b2457c8b088230c2e239642a915a90fb1fe4234915922be051c0b48175030641ec7fd915b017618f43eb8823103617a43f285b1226e26ec1b4890701dd10ae3fc881b085e21f4215485f8fca206a06fc7150e46236442f8219118a037a01ec3cb079a00f246cc30f05fa454242fc4b909be164c8a885691c19184e10e943c88d3184c5eb40df8626208c30b80de84ff09fc8c39545211909fe13f83a5076e454213fd07f074241ea06fc0df10be21a48e340dfa37e214c8de403d897203743fc831301be163426f84d903ea08341088457090e122c23a84691046206c30b86130f5a1f2c2ba827f077e001401e88e510c221c443592fa84ff0f94690843104fe0d0c1c1804112ce065446c829d129e24840df86e3192a403a46cc0412292570c7fc864111b1358e3eb894a84ff43140219075218e432413f90d89a930d444f84d2b8082459c2ef91769a43450c8da908521a645648b6803f04ff0d4413f4c95a39245dc847914d22c60da413f4967a32a129c8b3913d22a609fc8404469862612e406f858d08d2137a472d17f231245e44a590ca88d302a441140b38036004c059446788d223944b3846708b2447a234cc9508d2484423191fc88d3116c2349206992b4394873845d21e5259e472911508c2448a472c46b08ca117c95f483d829a3ffa410c01b002602ba3ddcda5192909fe3ec829d12924ddc4148330838320f4410836b06aa404a06fc3131baa1fe440d40dd897a0bfa007c46b0dc609fc3ed85a101ba0a7406f800f11ca26ec49093a501d6070206fc0db01be1eec0e040dd8dc616844a4894f12a2236c4909403038203749d241bf832a06fa30ac615104510f643a843c921b1f74235803f0535142e05f850b024224344b34cdd84ca5542122c11f03c209125ebc7e3103d2b3636493a2957709ac6774a938e72358a04cc747267200b404c861a93df044cada9314936709b4677498593aa4dac10e94c68c631b0482c41e783ce0974094825281ef02a43a387810b6e0adc36295230c36071c99c80f70c6100361a8800c929706543718875037e4eec44748d9837e1eeeac985b48bbf1b8c43a852a8b7b03344634533895a11320dec195037912163f394c08527121498341db8086252c4d98299107616c20c9c6330d19047600e8023027d046608c8269084614cc913411989a2076c13481192aa204747da8d20823b134408c81db04d2108c05494290b7a177c07d95511caa32c410f8e6f099639343a393911cea07842ab800324de542208cc4d50f763ebc2ef80fb159a09a4aa884cb03b616f405484232852046477a8e9919be352475c8bd71de1046613495510bbe03ec26885bd0f7613547d78d2b03ae064c0d38423015250a40ed80d515261d1c9c884cb0b022aec6aa8ea716563bec5978ec3076a3bf467682210eea148411c8931126a4dac4c295c911b211b408e811913de0a4c4724abb84d255440d380d5157635447518ce91d7e0884a9b87790a4208e449c8990957709a40548423285203ec0d38cdd157534ae0548747215208640f1912699bb221c3969355269e28944f089d504d255440548747272215a44068d071a563a7c9388e68959b09a45664b19886a148415c923a95271d1c13484d109aa553c6d48da31b5a31fc6be8d8f0eea06eca0d8521043e1dbe58c89ea8bbf13547d784cb09a2076c3dd842304d202a40c38191021a1b242a0876f0bbe02a4134842309a2135426581870a821d1c0018aa10ad2475c5d190ab0c3e4e7443d476f884609a405481870ede4f022efccfd0bbe36b23b7d1d7292e014c1c84701833608b22efcd891afa2e1c6c741db8b7a03843dd85bd04d202a421194291f5e177c0ed81e503c6079c89381910d7e1c0446885410ede2a4c6a981e903c607942688d2304064f240dd8d35135e11342909114952706443478187021a087411f859f1286151c4ed85eb03b23bcca858ef88edf31bc6708ce72792000c2b48cc90a8e)) (q (ReplayFast.packedGroup 6 0x153470a489186ae477243ece211a2a155c70b481f8e4a4d4cacc47fb83d207942bf47d59b7e1fec60187d504da13a44698dc08ff736fc6e081f50faa1fe42c0826f04ce22bc5bd8d0119064c940ee87fb1b6e1af43618dbb11be36e23fdc7f90ff6357c6d847fb8faa09bc5bd8c8304ce34040ee9541124a4dacadf94fc8fab3e9c60187d528f61df46db87392a861e745bd868f0d7202046e08dbb10161744a2a89c126d6275450b8d01200a1fe646984e88fab36e47d38c031b8251a45bd86ad0efe5264a3e8dbd1b6e202c040890b0366320a3cfc9551e36231a334c6692a4e413c92c4669a3de483c1a591e08c17041c3c280c68bbf0c149cb45b38ba21a74089951683e71c1c0f989308ac71ddca21455f8d4656d229ec6830281142e12e940e8873098421c44f5849a3862275c2fd19f512ee10a82050e490a0e180828280eb493425d807489cf1f641b48a6e897f099c5c144bd83ca09847e4443f8ac6000a193c43f064e2ef42b1832700062ef223dc8a3287911e62ca8002887f10fc5d88327177a03842618b7517b22ea44518fb500062d942b48221287a2e4221fc43f064e357c5de443f887e2d941938fb5177910fe5d48bb1173a55bc5ec43c5843e148c27a42ff844e0bfa1d7d3db2a222e12193c8d317b10bfe2b9933a852f4f749f742458a9e162c3d0824484ab0c5c1c5423b8a3e08ea0dec53b118106860d88bce82432514a3741019442524a078c0f9020200b206fc255281a096a06ec33d0abe0cfa05cc51d2ae501ce9e5833080b71f6c193403d807a3674042807f178d00f65a18c48801f18ec2fb85b0800f236401e80dd01e2003c05c805b037a1ff4003845700e60b4416984af227a209c2358599233213843f090a9103d01ce1e4800702421ff4039914b01be0a5c42a914480e7115c09087fd08d6119403984e109b207a425791990fc20f1440f40738b32209c0d091a4800f04843fe843f05fe0b4467d83bd079201cc40d8297000e1f84429914b22ea3e5c8e591b7237e0d442fb83ae887f048428287fd095e12ec89e9081052e001c01f87d92322463c31d843f05a6006c0358f8b0bee16c4a01895113e2352442a834322ce54648cb443f877a0f248b3919706a2258a0dec05b017206f48a944398e8a1e7a1e2c7470c161c920dec0f1226e00fc0de91611e2e208c2f481a122c60f141d791590c1a23921e2c34306ce0d448aa914f0b3211d427f85448343208c3f081a108f621e440d87fb0e7e227a1d7c7d9007e21f4490405b817203c402d915e875b160426f43278dc64fcc9d68890857f1b8c9f993ad111904863fe86df0dba1d9c79084af097e0b44ad38455077a11d4288405b8a0a1ff48a491951e5a422c01f84af01be0bfc1688cfb052e001c7ca8393077a0f2400e805b237a46d48b991c7280a17dc0a887df017e19a48e4812112124fca05cc0f1218a433486384af01724362007c8d9007a0374078800f218a431c86c94f30173141483a8f110ffa037c17f82d119f63dc41c983bd0792016c86490db052e0d4486a81510cd2142a007c8d9007a037407883af0ffa4f6415f85050ffa0654142842b001e3cc48a6908f01be001c01f87d92372168414b91c10c760c9c7cc805d0bee16c44d89403125e236c4a880b9017e27c48bb8343077a0ce416884e3093a10e2193c7fd05fe01ac25a82d307260ef427342978c12208a007c42b057e14143fe81950faa003c16882d31c1a127425d8011003601ac21e897f125e500c4a48297064e27c41a18a9d06790c9e78a8f83000e00ccae191430b6a11e431c8ff906ee042214bc8750856065421982971a9241e48a083ad087d0a5e89c8f19064e001c8b484eb22d9003e3ea88750a0a1ff40ca8393078a0ef421f82971e32037c003916d0dc6003c24e84bc801f3c643fe80df000e45b401f819519f6004400d805b001e3ff42ef86390c7645bc0be810481bf1c5c25d80de89d734ac31c86410c763ff48b7838302fa041a14bcd4910520d444a49377052e0c9405f9082887f41e48a09139105210fa273c42b229a46c48bb8d4928120a5a215c45f08c6453215fc2bf0a0a1ff40ca87cb0fc61f848da91c92292422c235887508560e4c1e283bd079246b48b991c7105610fe05f84ed06524ee421f442b88d61b8c020819505a20b4c24e806b087a3e544bf892f280623ac4a485b3037e021448643afa2be236406e80f1226e00fc0de885322c10c9e1b389f08567164c46641bd8fee10aa078c2b30a7a431c0de80f085671f94141853d22a90a0e1bf8487055d06f63f282bf08b606543f282b3050606f424e843912fe239c4758965075e0d0c1c083731ff6453c8af80bd10520c9a1d7c7e5055e0ac49c18e81091e00bc8ac8ffb22c61b8cae342838566116c0ca87e50b26455c14182af05624e0c740848f005e45647fd91630fb61b8c117887527790a0e2c087e507020dcc7fd914f10360a0c3fb83af22c106f6159845b032a137c26c81f5091e458c43a843f12fe23ac27383811ff600e411781bc89cf0ac49c1802f22b21b8c0df42b389c613942759157229e0efc1b98ee281e31f9407882b3057e454a159c7e508ee0acc00a881b0f6e1142078c7e50a7a454c256847722ae0acc9ce82af005e013c8ac834306e60dfc7fd914f22aa457c1178641017a20a427380f1271a) (q (ReplayFast.packedGroup 6 0x144283400987922ab2003c00f00120d5c1a58355000e0d0c0208e75233a36ec8bd40418082015c80389dd2705015e243938b27521fac9a04041808244ec7fc914300b621948a28653020d0106020913b1ff2451c8a18599061e1f8c043914510aa4ec48a54041890e02fc8bf92131ffd003e00483570696001c1a1804110c6015c0078487017e3ffc21e9182817f121c18085df2752402a007c0370fae20a489d8ff9228e16641878087228a003c4d89377086210a40b2839320f202fc42a83292296138c1e6914109da358489e408782fa10c202bc04100120d5c1a580070686015c89d8ff9010e3e0a02bc48700ae4ea415680491ebd015e180805680e31d04781405b82fa21948a24057860e3e22020c00906960d540038e7522f60c040038e751b72013c0048355069645ec3eb8343055a3a0470e84572342469402b90cf008211dc8c5887500b617a445882be80b722c443a80410dc61f5c02d888d0bf2287c7c688eb02ea06fc0fa80b480b7010402d40578686013c0384009800e0d0c89c80090bd2015c8b682c51b7245a4027836122ca0c0423482ad091a4322162c05722da002400391390686121c74c82c506020c82162d177090e1f5c2f482ad27520abc008801500a601247fe87ab0f5e1f948648f870c8245c4371827d13624e7c49782c522ee223c172914f05aa12742578c4b22cd223e6bc8f6d1af511a6020888e84fb01049f94057800e44e402b83430fd60ad49c18301090e45941b091688013001c89c8469060211a40039139068600248b885df1d0209f2004c00722720d0c004890d80a601c624682ac801300247c3800722720d0c9c1916d0bf200dc23490c9111e36e47fe864100e226c49cf8a7f002a121c5d782af22ee1ebc371890d058b118c8b38451093a12bc8a7805f0fe60b94162490d9cce39943c089e4911f4e0c8b687d7009e3874156917708ae1b8c9f989b72756223c43a847722cd11a600391390686368c8b28d9d06c2013c8b48a7f000e44e4190c32122c910f63f2938a86430c2443391708013001c89c800922ca0d848b483070686012453f4009800e44e41a1804918aa0c0c004827d890e36e2004c1750011001e1a18dbf06ba0d441b491651ffa001c7c3808782ea11a2004c0b30205001e1ae835122ca36fc2cc828f000e38641b48ffd068637741878431001205f42fb916e801300d43ec8431085205f4004916f05ba453c1e4885522e900260a3816502fa41f48b7805d13d2003a003c3431b7e39a41ae835106d23ff4003800903ea45940438c8b0b320c84737846b121a25244a7892f275609f423a9167032a10f424e8ad109be0c3c4588e1484fb24344a4892f08d60d441b48ffd1cd236fc1a1854509c61bc48b3827d0fc637764318e148de306546ee432180a222e406381090ca621a48b74087868636fc734835d06a20da47fe8007001207d4028848903a653d47e186f127e9001e02882eb000e45c43f18489064255d2004c35106d23ff4028803506ba45943ec83431de2432474f8f1d0536254447d8009010d3c760288e6908ae0c84737846122ce0674ad981d6864301441904ef186a20da47fe835d22ca1f647348dbf06863bc422b845f08d6459c8bb85990fce09f6028854504fa14042834ef180a200d41a18ef10535001e17582dd000e45c2778c95111f600240438e9f828e014408394ef0ca641f40a8916e8013017483e80c10011386670c91429d330d0c5d787e927163a641808da29d330c046ce4db99b72400c7fe8355201939d689c914906aa44fa737d17706a24722734cf1906a23cb270cd1b506a245b2645cc8b219138568b88351238536fe6df83672aa536fe8b9834d234536f6186820d09c111a618684689b6f36dc07180e719c136ee18093829b7336e48b98353234536e61b5835722d136de5e980eb16bd36c61a181069b571254a804da58dc601040ca887508c64ef2295c6e3008221d4231852a9b47368c1b1835722c9368e8b98349230936767ff900d06963ff26a4c113043a038c202815b1223243c48894830f4e52ca695d41f0b152d962a6822116c934963a186bd267e53a2515ca2b0531279602b89e49a4309ec13b81e527ed344e2a895649a231ddc0d9854d0a3a281a680c54d128a52fa67dc425014e061a64ac5d10d3a19c2641c785037931262938c0387de162a5ecc1b30dcd2f5e39c949a979f1ddcab849c78362271c1184bc7834e51125dec01b020908ce3bb81b304652ec6a168230832f03941188517032d2ea69b594fc84531434288822911d92e763bf8796972351d411b4b83843a039434b93de96f709ac7d34b758aa647125b2c1b529352d0e4178636954f04bc8514a27944e24d22ddc7690ec61b142dd80fd0cb528b63298a2c953b1fa492e47a5844e15dc2884331a73e4ddc9b787a506612076187881c944349cc92483a92165285e50b91d505ca3f5250bc28f05d63f52508c62728a619b22dbc7810b6e19624f8c57d119d26ee3528a9692ff1ca42e886ea92cf342c4688d0c92cb14e44f14963818604124a5c5510a9a3a1a490c82900e5242e146828b0a292426186821891cf1b7422948e5861e208a46ec1e504a5236e5e083ff1c65236645181e10aae1cdc08982210dae091a466cfff02923e22457c8af119a34942a58d10919b15242a78d12915f) (ReplayFast.packedGroup 6 0x16943a08ab89b8f1dfc3a44cef84425322590cb2109c61dfc3a4946b0efe0b5426d4b2189c61dfca12874880f7087c3b98a3901c6148c03d41c1810a2c840e04c4ba9aa53f2591c11318952c163be8cee9523126c552829f15212bbe10e8a0d286d2b7e13087a294fb2c8c53e88d316092b263a086f8955f089ca874a7d887e29f2546c77f200a1d2253ecdc715922b7c5778b231f6a46ec53e8aaf297e25044c794cf01ae2a32564cdc709862b226e3caef1b8e357c56f4dc7964655bc7da8a7c86170c2cae94dc38f861f1c3d887bf0f7201826e0c52328c136fe3b188c09b771dcc7d44db98f063c0a603c1dd180d36be0758a709af30f1c9c24d6180a6124c1564d5b86f211f427f915c9aaf0c1c80d4d2b8ca60412685c521278606eca104d0582963d7a681c78527d9325e12987691f59324e43f896499234d4c5b44c8f8aea4182222c89508890ad600982b4991b077c98c4c8b836a221c0fe4c89879e10b2508c113081e237c3858a10990f079484d47558dae26f43aa8de8963306d4a1b424783ba044458c824693671df44d94c4b81ca3f7a607c9692a01301e39c80812941256e3bb8d5c8d231de4072821d12b64c4a046c72b0b561a442e8808c9343087408889a097d308744cf4bdf837622225d7c21d2062198c1204b898e522fba5c1d32d0a290a4e43c829296cb12545d7498d9306263258cd36d1f892b463b8904095631dcc10e94d5261d29fe513942a93cb49bc34a870b29f126861ff80e52555253e44d95b28f7734ac54947a18b161e8498f458da46642841d4925888f7087439795bc86431cd45c2408783be50d2042c321010a021c4d0847b101a3812190c8d1064237642c6847b129e021c4d0886f2376000c4b38dc10b2651b22c6c085287111ee042847b0b1a1eea4eec20f04061c922c6c321010a27748dd80871342000c7da858d0b2636bc550896707d527766ef8dd892cf0b445fd88a9118d24f61fc91828c271fb4a5f447b88f6021c49e89670c2626762c6800292cf02146f34613810e021449e8613133a13443a087830db20c844d080031f6a10fc45f85690b26224c6d7924d089e2a844b38dd71b8e2c646f0496791a20fe46ec8f25251d1d26013802b045a543a309c087010a24f419081f509ba14fc23d8613084e3802309c087127a0c840fa84dd0a7e109ca82447b810e021449e86e10c2637943a480850dc2184c6f28087127a0c844d08fb513ba11ea309c087010a24f419089a103ea1344309872d12ce370c30a870d08f5259e309872d010e021449e84d103ea0c844d088a30c2a3ed44b3847a8c27021c042893d03ea0c844d08e050e5237647da89e508f7000c7da843f0a8e15a46d7847b09a230546038be91146184a23dc47b1a0634346828a1f9146185223dc21d08f637646e18dcb0a424f9a23dc21d057211ec79284a12a7a53f24f2c1e11a19277660381e117d1259e6e181e11a051d260d980031f6a151c40e8966810b021c19080850802303c26e470f90fe278a30ac1bb0e9102160428087127902164a78321010e02142c08fa709bd0216274894f0642021c2008c9713421dfca3e8c8d10221e7434787a32932324c39686d5190e228c26e8bdf03be14fc042870f19220b1435c80b50c2a323c2d785ab1fa5253e4a7847909d2234c64b47bb8f7613a24a7c08708f224f23fccbaf11790c866af83208e931ddc3a443218ff20c823ead3fb0b150c860438d5f127a325a162c26f2ac106fe08995b52639021e04382c7037d0afe3bb95b8837f021c0df894f13ba195c26a84e913ca0b1415f88c90e36232c41f85170e8a1dfc3cb8abb09d21e342a881e10faa0c8499b88d3192e2e246fa8dff043a16ca190c8d3192e2e241908dfa93d31de45c147d589d2154428b884d0cea1f543b5821b1aae4c4a4f2d56b037d27760df894f09a613542a2956a936f1cbc5b249b19eaa1e924a7c087129e000c26d494f837e16563bf82d488d328c4504942a85ab230424588ba837f0b54274943f037e0b560018087810e035c26a84c905aa16542c9899d27923ed42348e051bc630445588c9688d33ed44688468903b0874a4d408789d250e404384d3098a234c40e488f92ca20a643f945e903b13a46ec8c15192e207421e8e02903b077ca2f93e310fe249c3d3942b12ca378a043d43909d2021c2a3881d09b61fe46e48dd9192e14943bf9425157634344148b88911b1cdc36b4829843a0fec090481da87213a404384cd096e12e446984e91b92305440e8e030e5e15c42bd8de316ca343240ed32526ba173c34785710af6231c6f18d0d0cf208849b48dfe8fd7158c49887a7131626544d384a109de0e542c547d78e0a356a283d3d50b15068639c81a0891b1de4ae041bf91ae13a2043c0870faa37043c688d509d23ed46d74087810e06fc2b487f888d3375c685956f1bc106fe0df856909d106fe46b8e04810f0b5404387f90afa3432043c2d509d2234c0df84d305aa13a460a85751bc6021c21ec42706531224a2241bf85aa06fc27443218ef22e0c6ff42d581c21654a4c41bf8b0206fc2bc84da837f13343bf8abb284a151c2ba82bf037e0b164698d0c857f234c6ec41bf837e3224642956f192d06fe10e88d31b922e2429280bf881e0482043ce031a22325a02dc4f908ea113a02bc60d10390106329923e801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe861ad902d074241c237dc6fb0fae1dc404247d7a39e47e41db90908ee30d8c80883a120451bee8fb91d9073e42521ecc3d915311b6e63a82b9194d1a869db87231f65195e42689f08adf15f42f844bf909a07942be813913e2096c38f9494897b5214016933900ed0c8e29084350aae08840f095c1103a1d3c3eb4243823e154c121425f8d3a51c2057cc8309d100ae3bf879d173a1d141384019897e0c8c12f802b003202bc53e8b1114c6110c10d878912aa2b7445181e1097a28f45bd8abd1bbe293c57e8b09205617442b3c6d5261228c225ecde911be2c0499b888d15f90c8e46880ae84cf038c0ad425f887e00ae00c823d151a378c6e38af480332a3425e8de304be006457a8a5f1496169c36d877f1bbe51ac578876b15b21ddc0d9821b1462517c493887f0f4e51644f140199bc6097c1338a51097a02bc00c87c300561ec453485b3164a07440d9856716220c8c4ac856f27fa264c13d816d15a6227c443912b0b0e444a191ca6914a216cc59281b3003200ac0e885a70db63f3c58e873b15ca0c8c45181df1b9e21fc4438925124e4c34569898b0f4e26a429c865715660bfc55285271501195e2a784a9094a312415c84331521159e7da84bc84cf099c25e44058e4652ea12fc4bd0d42097c0f28de314fa009c01085770a16195c9fb8a3f027e2c440868567154a1014557876d0b4e1b6c7e78b1d0c4e274a350c4bd1bc62a34a128af48c33228c0ef89ec89333c0c24c86f88b671e0c55745a39a42238229ac577044e519439180de897b12f453d84bf91a602ba25eca8d087e29ca221c5a70db61dfc3b54311843a090a133c77f155d08fe08a8fc4827b001c11940af951a169c36d8af9027a02bc7e78a84846745cc8af83a9072a422c0b29184815f29b4133823f14b2077409e80af0b4600642d3802b043a378c59886c726ea1df49b8947b0e4e196c59481d1163603540d98a030466435449a85f72a29099e11f8a59047a04f40578a8d15f229f45368267087e09d2133c21d0b46169c363877d04de196c58a80d501fe2aa4293826712624dac136931f156e45f457442678b4608cc59492dd046108fe5468af9015e04f44cd8b3114fa27d458d86990e6229b43b984b113f64dac188931f12aa2ba209ecdc3027a2dec057413d94fa2c7c31380af151a2be452c813d16621a4c5368a3913f64dac4ea823f04ce2adc1368a8512fa04342d9426d83ba0874a864267963e1a4c5368a3913fe4c344fe89a30f4e27ec9b587710c4e2a9c542821d04ce2b5c1368ae9263e0c4621f8b1484db29b458f80190f62131422182b115522e0407594a30c920d9c7fc42678e6a099a11fca8d15f210fc11f4267836250da11fca59163e29f45468af9015e04f4598869314da28e450289ad13fe4c344fd89d50db62c5413a823f156e099c57481df0642153c5148ad718922ca455485370f06246a133d3fd021a55e441f9394847f089c52c8b3114da5714097857315d2096c0ef871714523774594413d94da296458f8abd16361bec6ef8b28815f2a3457c8a7d0b4600642d28027148609b425e8a6d047e2c54351840f015e04f458f810504ce28440728743150a3ffc4ac84df061a0c3c30f413d815e29f45468af904da12f45218a590032009c010947b163602c40408311150a04f46ff43118b4e1b6c7e740af847e2a3457c826d0b4e1b6c1388fcf04da08fc1388a43162a29f45468af9097a103c3518a6d0032009c58f810501ca099c3a180af0f262aba057c5a30032169401090450c36186418880ae84cf29b45218b1f01ca0064013810514fa09b43518a5900422c6c05886cd1be908fe25e8021004e08fc09e8a8d15f2099caae423f94fa2a3457c8a43097a14d41368a5914da12fc54281dd043a08fc4a189db11be2c7c99b920b163620fc64a4535821a044c54284bf844e12fa25eca8d15f212f454282270d42043453e8a43022a2adc2b9825b0e2e428c598826d14b2169c36d8fcf1bba29b413d8b1f165214d45a846a1897a2a14521826d14b22cc453e86a1151a2be42d386db004e008454a813f1f9e2abc17f8a6d163e1e0c5548a3901ca507459489fd03661fc43d3836104612a565468af9097a2a149fe8ae9148609b452c8b3114fa1a845368a390ee627fc6e6930d152a0c842d980d704f516ce2bb88e0897b290c1368a59166229f4350811303ba29b410e949d147109b66e18a7d097a2a140108027027a09b45828a6d148600640138b23163d09b670c8a8d15f209b441f94e284db12f45428a6d043a09b458a8e1914861d1453e81130042009c09e8a8d15f21b6c2d286a314222ae42ba8b1f15d207842a885b3164242e270cca43097a2a1453e81130042009c09e87bf0f722adc7d3826d162a29b41fd821d16ea250c4ed891528322c7c42786a31086430464a8b218d862c6a25eca8d15f2009c0108de31662098425e8c87027d159e5578577044e1f0c0158567065645f42288514951b1efc3e187c70f721ec403084e3151a2c8270ac1e103b137fe0898f64964704145914dfb84de52626aec7731ab937d60408f629bcf3ed43a44ddd8f06168c00c802b0df2377478143ed85720fb49124de184ba07946f04de582261f526f1c78d1b8537862be955496432c846e14ddf8b46006401584f1158e377644d81ce9baf1de49e74dcb8db6) (ReplayFast.packedGroup 6 0x2d6435985b0878f1d943af80450182196408242798d1e3d143b287190ebe1a1c7a686590c7616c42f487928193032478c828f0b2e00d40bf838a8193258c01a4057830605dc1c540358eca1c643af87111e02032402b8f4704f23c2c0a883c7006a1f8c7a686591e8a186c31d85f7178500d60648f01006a0b7479c87fd15323cf4187881a806b0f1c02b8f471e0209e4785815100ba1c643b2868715323cf4064830f0fba00d414a8b7316ee254434c92a0878f015c7a38f0104f23c2c0a8805d006a0f1c2f485fb1b060a522fdc0c90b2e2a6479e84171e021c6c16e8f39133623221e3c0c91532239479e427995323cf45528f0101922a6479e85051e720b7413c8035052a25249cf83c7120909e654c8a8d1e79015e54c8f3d01920c3c780803500ae05c42828f3905ba0a544a4939f078e2a34217405795323cf45468f011e1601740648a991e7a0c3c3ee80350b2e0d0c3b387650e321c74428842f0bf63c6414a895111f6015c7a282790bd21b4c368868d079a096c51c4279806a1d9c3b287190e3a022c14c81f50c7209e4367825b079a1a3202bc7650e3218343f180570da21fdc346485195322a1c79e45fb9e022a6479e80c9061e2a9c21740c98fba3c0401a8f4b05d60a544a888fb10b6051c06485e90bf62a140408f471e1228447858f4d10a21b4433e8f4e81933d2c4328f4701922a52432c8651e9903267a5885b028e3c0401a82eb052a254447d8a991e7a1f740648f0b00ba022c78c81f50b3a09ea064ca991e7a3d2c42d81471e0200d4175829512a223ec4a4939f0fba165c14783c72afa2abc78480c9071e3d0c2cc842f05ea3ce402f948f0116127424f81f51512136a42dcf01006a0bac14a895111f64e1c54c8f3d0fba165c1a1885b1e8e21647a78ab30112017402f8f0b1e720bd44018d7895673c042f48a851e122acc31c80ef01763c2c0b8951a956717a454386d290b717ec044805d00be3c2c79c82f507be216c7a74aaf8b2e0d0c55947dd8fba2aba55ec86f1e792ace31c865305323d12557cf3d153321ac7a647dd95321f74554c30f15373d2c4318f4c95331d7c388859d0f351f767808a9915510a562cb8343260a0a543ee87d308ae3d445288f4a878f0e4c1e783c71e9e2a6c79c4aa9885e165c3af8aa715522abc784838311812abe38d80c911912aa65b888d316f12a9e38d82dd22423ce254cc75f0e222a62542c6d915092a960b68f188b2f165c43f875f1175255e2fc895695331e6c0c28796952b21647a74a8d8b3a3c622cbcf51151a02142cb8f410b32122c2a285971e822a347a683691e12122c2cc8a99020e1b7436c889f0fce2a5254cc1791e312a563b2875f0cb205f438d94650859294636e86d914a12a461088f18951b3cf4042835d1e992a2e3718f12951311d479f482b89ae0b0c4158f0a950f061478c4a858bd217e42fd8f45294e3d1a539c38b010928fe02695cc92c705cc78c482b849a0e4c2bf45c78eca1b643af85c6819305240aa8f0b1e32032479e45c78cbe171a104c2091e311e4e3668bc51e8d082636c86df0412074233dc5971e6e0d54799459786ce0d347a644f58e221daa1b5c34720b90d4e1a9836b205e0d5481f436b86d60d5c92c4353a09249841a9929c804f009c1ad8363069247a2013c02720420d1481c402786960d7480940218042009c09d40c994e62a1412683cb0b2e13d433d816d04ee1e4c38d82710e8a19dc391882b064a10bc21686b927a246a451f80c912c613f400f8021071e0a8c41a8b68950b09340b683cb14e64f444634a818e563562539c24d02da165c539827694fb29f435686a9179129f65e186b51dcd268635689a094e709342cb816d005529b601582768ad732cc2b58e711c262e844d08d2294bf0074011813a94a31f8444f4a4bab2e1b4a51fc76b0cee1e5a51ec035052a35cc0454a398d7209da516d2a50afd20ae2848725064b22ac2bf42f790560eac54d938f0649002617b8008945328a49598863256928a642988592561143e113850e84cf1024133487d915e21f24abc03712ad000601b800083b71f7c0ed46eb8ba21baa14cc043053128460188b4e94071cec6e747db887e379a164c7db1b4902363ba808c84bf1ce412f4097812e0b224ffc26919f527d63978bd88f3f22ac3cf400d8fb200322dac7df0b6926b64d68d5a8de3118c378405b895a016a4f8c1671459274e3978bce84fb1f6c13e49ad88fa56ea4cdc2fd1c19264e0248d5681a303449b2497d81a236ca4acc3d1270a1ed454445c38f02170a375c72b0dd50b3645682cc8b6b010c2da491ba0fe573c8b2488d84220c5242ec7731895215e29394608fe3079429694968faf07845d7477186ca0e4404242998fbe304c14c400980d600221efc3df151505360a6952d09cd053601d863f029a03ba0d1c47f0a02068c9bc45bf86ba0d8c7fc456b9ce21ab45d04263825e573a12bd0e31fce43c41b18084826f0abc15687ad00260cfa08dc5410ad6374412b8a472b9e032c09b83c1067e3c7c3da826301c21e0c08d88ba87d31f64543411b8b7e4c8c08d42638a82095c065833f2b9e0f0452387b50f5a206c08dc2630236215c42e91c281471d1c051821884af15ac2a082570ec61d9c112852f067216641f443a187420d741b4902720960edc7f043a1874248e495a83b7214d)) (q (ReplayFast.packedGroup 6 0x5665638a3703a9054629281bb0ac604fe9a58d66824f15dc28740f3819604fa076c0ed02a605647b240ed9f12054483f400d8e4a1834392875f02e205943b2865f02da1c940b8800d1e5618fc796400d82da1c9409386d924d2003478a83691e5900360b6816502e205a42e38055005e051c00680ed120203cc7958f2d1e2208bc42a8f231e5e0dd452340ed801a0f040b6816502e205a42e3802f0db249a40a3938111f23bfc28285c50f561eb40768421270a184a282c6d924d2188428286139e2e184c78a45c78db223fc2e3400d828e05a40b686d924d20034004461380be0b7404493050bd21f2c2e2400d817a3bfc78a8f2d006203bc48388ef0019049e0b681710e4a049c7954415817a0b741a782f6824f1c94306816502e21d943af865b02d2186c0b68799024e3bfc79485f70c7a3b1446b8ee6824f1c94306816502e21d943af865b02d2186c0b6879908463bfc79485f70c7a37c47738787024e1a1420a80071e5918360b2816d1e0d17ee3c2865e887700c421d45b18b6217b671888d31c85177e003900d22e60d3c8a445cb8f025202182c7e5060a206a2d8c8d111ae38ca2cbc8c10f0a04122c8d28320ce0d3c90d4583803216b442744ed913a3df2275cdf70bda1ca43978c5889cb53bc0088c7089af24c43838ba8896b087c376924e8387070c7d544af837606c462144a3802652a223bc1e728fd119621a8e9088bb082c233445b836a3342229c7310d5e2ac21eed02909b509e62ab827927850f1e3a693ee86f315644d0430b8ee61ac2181c1110fa90b8677e82611aa5070e0e192488593359410c42c38cf2179a160c1b1222a13b488042a1959a09c214ec1b11fa10a561c4866901090a0e5c28705191909f61fe941284f3184c4cc420983e2096a0e1c2eb23a505860f8812f04b5032636f88e6816b203c8d040b38ae6535a031c3d52b9d01161bc8084807f0354539403d8a86021201ac80307ba0b5a019c591058100260048f33006a00cc54d8487061500ce0198a9a80031904000403380123ccc01a84871e0200cc79e87650db21d7c3f283c7061202cc7a893a9273a49940088f091e8a19847898f4d0c821b8c6d08e6d05c2118c79c8f3f095e13aa01ac0091e6600d43af84a2806b1b7c36e8767006a00fc28940359e8200cc79e86dd0dbe114c79f80351e86160c272803d008a3c040048f33009e00cc79e86d901663d2c03182ed150a36340708ea8807b1b7c0048f330db254ec7848f410dba1b7c2298f3f006a3d0c2728f13045e116c65440358dba1b7c2298f3f1e8200cc79e80091e6600d424e80b51e120d7c25a8f39007a01240298f011e260b84117845b190a0a8463a403d9e1200cc79e80091e66575405983071e963c040aa8031007900d601a8f09016b0024799804f153602ce18495d080c71b6438c87110c3e18843299268808b0024799875f1326230a01ac03300123ccc06a80351e02012418395d4806b035436e86df08a63cfc7a0803300123ccc0228f39006a0bc4031838d1219018e0198f3d1e820d7c06a8f13045e0e34642403580123ccc1788034808b00c40198f3d02aa3d0406a86dd0dbe114c79f80091e661b64022845d12a63d42022c0331e7a0b840048f330db2018c05980e1008a3d2c3f980331e7a0b8402f8f450bf2022447a8f19273e20aa059cf4b00f2002479987190e224e747a2861f0bf235da031c0091e661b643f28063061229449328f451af62a2c7a84063806600247998045871a3e9201ec0331e7a0b8402f80091e661b64a47895d11f602242f485f912463d12019c0091e660c040048f3300660dfc3b386dd0dbe00f423b8453007f11442568510807b0024799803306fe1d7c25180091e6600cc1bf8f411e7e00d43b385131e9a0e0478487650ebe4e747a286610c82394c01e84e51cb6164c7a1403d8ebe1d949ce86610a3a32b201ac0091e66116c22e8f13153a3d42019c0091e6600cc55493a0806700247998f5100660c04004890d1e6500ce0048f331e260c049c18f4500663d2c3f28e810bbe0a0c78484771e823cfc11782c880673c4c0048f3306024e0c7a286e3006a3c0401987190e3a1c4440485f90c3e00f40fa82190b3a00fc784804f055a3d3422b84771ac63cfa01fc6d91be61d943af80d5007e3b9432d8185086100fe0758cd6807b1c6438880351012187c7808f450bf21d9436c875f007a3c640bc81851e123d1c32d863d1dc900d60048f3300920c0c3af901b006a315424388c2806b002479980490606406c3af837f1185002600482091e25002678c80b51e1600fc0598f4b006a0114186817f0b3a002479c82df0fe6018c14a8949273e0b0c1c9842e801300d40598f4b00122a52022c035042202d4785803f01663d2c2cb828f1e7a0e2c174804502e60a544a4939f01923ce417d8f5281931fcc26b40b581663d2c78c8abd006a0a3c2cb80b501663d2c186859d085e0f3c54a40b582d205841c540b3806a165c1a186d90626172c7a280430fbe03241048f1304f20f1c7a886e3064e11ac14e8951280623ac9d2827d0c7217a405a80b303ea070c072957b1e110f1e2458a50841300d4023820884f3032401a831304f23d1c30b8a91016909e63478597068600d436c85cb1e8a010c3ef8f4108ca0a744a8940301921d943af8279078e3c2432d822f0c7a) (q (ReplayFast.packedGroup 6 0x2a9452e896b0d5a10041bc8e3f1abe000c70d8547153125be2008a8c920f1994200890712d72acc6a84907a3762c145528a5d0cca2a746af89070d5223447528ab1078a1cc470181191dd9241e5528a5d0cca2a7400185471abe100477e8ea303c249bc77b8907078a38042a080e109a236a44b38e790572148408c882306da49221e2c0eb0a4620ec18c83f306de25ac4b7899513a2466c1e249078cca09a45528a5d13be04642c98906953b000c2a38d5f080238fc70d86a91533078442e87331c81277e35486a71dd5199654e90050cca2a644ef8327153a1dfc3328be318d607745528a5d0442357c00191bb0a8e328456b926f2546338a4efca9d0efe19945f18c6b03ba09bcaa882c519ae338c4ef8a99887e33124efccef237632823afc0111779199621f86648d2f156c4d04665953a40145828a9d0efe19943af8c371a623af434b92a3064e3ad44ba91bb1c451d7e3328a9d0efe2a9452e875f17e63144162832706f246ec60e475f8cca2c1454e8697064e2a9452e80e50efe357c00191bb0a8e2c7c95186ad0ebe354c6a18d291a2e0204aa083ff234d1d7e6cf933113422b6471a95411c351a5e3bf82c51a9a3be46af91bb1d3a38ec451943d1635199654e8aa514ba189c3328c371a62077434a88df064e09bc3d18715237652e408f8e228ccb2c145528a5d0cca1d7c5f94665960a2a743bf8aa514ba199419391bb0d2e24c44c2d41720ad1a5e34b89d5130a1d9468b4665960a2a7413787a30e4e1c54aa88665154a29746af80032376112c2a38b1d107e50ec4ec89df1396263c4a38d9f15ba354c4518c8d10162a64459853f0e1d1d7e6af8003237630bc2a3875f18392c7e6a689a11c752c766a18e3503ba49ba58dc0e11b4d2c1610e821f1a612a7621f8a9c95bb34a470d826d1d392a7654a8a9d151b2a3475f4a95952a33a254ecadd153a2a9452e8fb500062acc2a387938d521e4a56ecd5f1dfa3a8c451821f1f6a46ec6a88e3f287a2b7257cc21f2abd2bd654d808495a7044c2e8869d29f1057635985d1192a27644ef8961122e1804437815c95332b4c54c4af184622b96a16815e95bb03846d44ad99dda25d47204ad798d632ec66b8ca10442155c1234ad39c96399c7398e0f03c233ba563c32f2b612af669e8e5f2ade3b7a559c8d11aa5240618c8900955f26549e14aa9843e3702553ca5d150a2a963c2899d11812a764688c5695371e142a088c0878b15541e24a999fb2347a54ac8d119d52a4608f93be951b23447604a8b83ba154ca7e4487862a121c5fc4a8986561e92543c8fd0f492a1646b88d11dbd101620293b694bb2a146a38a5d1da210fc75b82211de6357c74b88a3237638dcab7943d1cda133c6d04a859f6a29747684a81844e15dca5d8169119529764698ef294b714940904a2b843a06c45eb49758d660444ac6936d293d034628180d10ed516d63a2826103ca0862257ca2b0b69116e257845b17c104b6096862d12e922be457865094a31b64a9c9566948b11ac9494a39a02e47b41b19204946f41cc23190549423540445e49758022006c08443a5a4ee0e9484e4669866225d21aac085068f19a45088355068e0d848f44355a3ee0d548ee4a118cd2549c1b3916a86970d2c04246ed9ade1bb450840dd818a0372508cda919fa31fc23d8bfe8eeb1dd454049938e7653fa4b1c783112622fa1b5d1cd239e0d1c8e9435f86be48a41a2923286bf0d641a6922486a73b0466489d318750d2e1a9834b06be0d241b5435f869649d41af903886970d841b1834b206522be01180150211183645790e2856b0e7c914416f8db205ba031d1bb0006357c031860d1e363a0c19c82b50f6a006c16b83a09253007400881d68df7259c1f643a187421bea3b7c1bb0eee1dbca0d4135826a518a43ec74111e9215642a887c921b219438049078d7e50c2482c6a70b56191a34cc00712021a648c24901800e45ca34cc345229116fe74186990b7e45241ad900c8d3344eca948ffe804f009c34c48ff8672573c47cc0cf04a523d63c188919f4a2242477c7830dfd23ae931903b06c64a1a473c34b20e5230e461834906ae4442461cfed06963fda15ac33b06721eb415a4891981e3c0a34cc69911860da444848c3a02a0d44817487d90fa47c2457c7d5069643c2081c023002a040a44ec9fd0f2121f6953835124b521960098a5a808f011c0e747dd81921f7242dc5410109215642a9215068a49f242ac34b220521463f4938a9057012415646a58b561a94812481b86a244423eec1a30ed51f5688390ff06ba43820cfc01d033e53ea3ccc32b0109112e22587a28f27077439a885c8f0f29146e243df9bb60f7c12c466f908619ba3b2c11523551d7e0f0926e8e3b008c52e46ed99fa156c6c446b18b26000a32dc1b312524f8a025c7690ec603f435d81310cb6012c0c441978d562a5c0dd89fd0f4e065a34cc02723ee49841a790488cc3039449c89d1295a415a31fc111022a234c6a7463da8ea215a310c4f7110a075a28cc6210a4a146466446219966147472b4613929634b42a48d348c23163c001422b867a25f419d822b0ed518368dd843f0675171e10e8aa28b8b368c6ce414d86d20532287c817262d14160cd87010a72075a1e0c8af10fa0f042aa855b1a5d0f06ad08d2682d31c6c30840cd819a096a0b2c78324fd) (ReplayFast.packedGroup 6 0x2064055923500321b84049838b01f603d407f94852766126c4cd848908ea303489381291f79126e46494970e2a1c7c0bd861a81271fdc91a884f0f5a206405580930a2e1b8427580850d32009c06a817b02c6126c2a38aa4895308c425481b318752a9606a80850b021ddc2d883ef1722087c25ec8d71d85126e3bb88c90e2a1c8c38f825b0c361d8c10d85a9117608dc43f92bb1269024e2bb82271ea9001600c87f70b0215f4423812f0b064ca43f287e30a6a126c1e98005097a0cb4049848900b200b4a4280770e3e232225ec57d2656037c391906289370bf41f144558fee16043708455246a0c241aa44558fee15f4423812f0b064ca43d787e50fc214d48be845505fa126c1f181d129a6004c1c8833e81a7514406984bc91f345448c182e51f110e2699983d911f1078e32786550ed5007600e81e329f50d561c48354953b009c5394a9990d24a6226bc21d09ad2a36224829489af158c26b8a0a92571edc49549b9909a00644dc4a859b8a0502517c41301091d9e3b38252944f4924431924a93cb1d8c12949df942a5174a0a41f3843a1ddc11a81f3100d141e2838c9493a3151c2c5498587fa2e324bad4750ac5259643185fc92571ef442748df82624d6246cc6c7266920764218fe28d87077410e81b30eee289c11a468b8c4e047ca7c870b29711706a3a8fb885c3047c4f2428381ca2e4204dc09b0cca0a0c2e082e1284a39046a98edf0aa608743a28b9d0efe1a3c55d832713422dd452e8943266e21cc4ed8eed15223be2170c6650506026c2e0868b0f1a0b847d3468b9dbe45f47528551043a1d145948b270f4609ac193840f0d163b042dd8a5b1cf51a2e98f936b134a154428e858a8b83199414180a51dbd0a0e46982828b7715d4465928912c9168e09480768953087c28e82368507026c3328a8d0e8a3e9c130826b1a7a0c9c10e82831c5e12a452e83790d2e3abc4aa8e8e895334f41938e2f02220ffc5ce877f0d8621cc76495311dae050440590a510862b4c21690c31156320c46283c121750a0e69e821d173a1dfc8be8e8f03c20a0c75794bf127e1e9c254898514b912a636188731d92236476b42a18aee168a141c575043a232c41f884d1dae237c0898de914ba250c99b89db192a3b220b4c52701090586150947c8137026c2e085bb02c2026c33281df02d20a0c3458e4107fa153c3378ec1043e14742c589a5134e26a44ea87a7261a20741938a9320ae12a240ec77f26c209943188eed08961e74aa18ef90ba220fc3478db514b91a2e5948b27093a15f42d686011132136a141c1690b76026c0b0877f1aa60874989855126d626941418e4107fa515a141c09b0b7605a46a9821d2626250c4ed81610efe19941418ec12a0e15d4a32827111961c54566868b107e2e747768ef90d8e50ec52e4283843a4c4c9b589a51282263c986855116522c9c3bf851d0506162c73d840f080e21bc4308327010a2b342a195310e87278c94492e88cdf089c3bf857711922a0446587150e3622a443989028c031dfc45d45bb813616ec2e0c8d318ad16ee04d81691d4a16ec4aa8ec08b7716eca358d528b7714742a680b726d626948be8bcd1c8112a652e93371dd9092644c88ba82d3234c04d416181361994052ca8511a63bf204ac1f102c204bc04a85bb26ad026e3328c431dbe25d47478a8d0efe029452e809b150234f410e8169064e09c4254947d1d9105a63bf81df159a3b24405816912822764abb94fd1c5e151c34588cb299a3b5a0b4c73b13964c348288b8502d1026e0528a5d0cca3b7c54689751d1e310c39d8eaf043e092419386ad09523b2404d8d9700fe021c206892b122a2e5a254c80b2a82249c47987a7145e415c82885170e1d09267578a5d0efe3b7c45181df0e762b3476495311016092413286310f46516c84f844b1dae1c4438b85471c5e20fc3c485d112f250ec9998b4313b21dac4c789bd049e12a478683a91e91092676f8d3d297e2af449f89410f4e272c57c9051010a21fc2a189e2814b199476f8a8d0efe25d47478c43266e3b24a98880b014a320c2748249064e550404086b301c610248d342498cca310c39d86c713be274469e8e2f2aee156c4a0881d1396116c82881699926397a052cedf266e3b24405877f1d1e1cec75780a5064e550404086b3124a24ac9b59363297e25bc3008d3d1dae173c35c862d26b61e747ae82490ed502967578e8f16122c1c3639543173a099438a8abd1192231c2bf92890ded026e3a18665064e18e43bf8b09160e1e8c95182711dae026c71783ff0cdd026e831857d0b5a1c8c38f88cb102e05a4124809b26ae02942e0861e952b20fc2254a8d8cca3b7c4688edc92eb199476f8c43150a3b74163917d12aa51ac95285471c5e3abc69e8b05151a0c9c4ba837914b92a366cf893f0f4e077441f877f16122c1c5668ec919de3b5c3608849108a2e743898a9514ba1de457c93ef010a2a3472f4a95a8ce4d6c274810d07e65612546c54326e6278a4efc265276e1c5c9ba468b8aea1b04426868b0e3e233a4e8d4650e2a4cd22dcd5890bba16e46e249758cca310c193873b047a0774138947b1d9225d4040880b0d6638bca50959e84db49c4a5b826c92df1cec04093f0920f18cc41a4665920e19942008a9492d71d1c0549390920f10fc7da8665080246ec4b78907064e)))) (q (q (ReplayFast.packedGroup 6 0x79412e88ff22ca134c2144289800a1ddc46b84bf003215f459688cb25120a242a188bc851337845ed840f010a149c13e8ec3030209fe10f863c84fb14e45434249a82a06ba0f7ce4307ea06ba09ac1351d0e153c71341af89a636b20c0cea70a923b0a0b6cbab0a922ed2049c3fd081e2e52002c18102da30ac0dd8581035e30ec28e821f01260014a358bf703e621fc3bf8161189a1bdc0a88c4e82db06040d78093115600142c0917d02da2fdc3bf844502c23134463877f184230ec10f8a5514b2074462982491b89074608f85d10d3653e20c0c093000a05b40d7877f058e151c0c082bf03a234d20c0c005012645f437085170a3a278c69a887f0302204c1a941af92aa024a0c0cd111516389a0b6d46b0127160426d8093186600142c0816d187606045fb94110efe058462681af0afe3084464945b19de1c541388c530d822e720d7c093186605b461d818117ee00143bf858102c254c498f936b134a14742a4858b14aa2964437840710c230542a187428303024c619816d187615240028777030230843bf81af168e07bc62786ad078a3054104c543118107be3bb8005035e2d1c3bf9337189a07bc629862d0d7221cc27a879d0e2652ba0f7c3fd0a3a210c08a8506835f1dfc132863126c2550c0d787a30f3a314c6268c4f13ae2764393868f0ba2189c2d589a312c217f44318642835f1dfc132863126c2550c2258c53189a533462741818126295452c80050afa1dfc4659289117505b600280f38efe513a04fc69b1521024e00280f3012630443098181057e027a049c0f3000a223c696816d1c3e024c5458517127e4d3c4f1887f13a505b6002888f15d22b9c2dd40f3800a03cc0c0816d0efe06bc74381d1843e04b44cf41af83661cbc0ef8dcf14fe4c3471389a904f9060628b851d1d0e1c3ca2f416d800a15f43bf88c9119622a4423884d003205b45739373117505b6002877f28be04b643f88ba81e700142bb8227121619bc22185ba813f29fc69a40938aa60afa002c0051566024c2a3847b004d024e163800502722acc689802791ae3552002d46b0412160407989550b02136c2bb88cb000a15dc11385810a6a07bc26f8487004e242c37081d1013e024c91a88a91191024e09893f711c21c840c088df074e17ca013c577044e26c2002c00528d625da002c581000a009c6ed82090d42024c0b6827a804f009c0028581025a08242bd81f1061e208c2178109026206bc7d64209897a04e42348ab28273235c75341358a96152470f412d8b0203ce202827b007b05b40694027804e15f4465857d0b02001420d827b079e294a002c03d000a376c1d6400581e600f42c0800504f64ec43f281d1075a22ac2bd81f107be13041c4847506a903ce013803d861200f2055c57d01e6374400c8134807b1604002827b0dc213ac0558ddb0d4200f407984bd0a3a04b48c3917b0b6204e408685cd22a20eac2a1891a8273461c83f827f07621ff48b282d70c9648b48ef412da85e06cca158935261a373c4c240f38afa195c09c872304b100f6104857d0b02001413d80ab0d4200f414485430b02001413d86a10afa00f41448449066a0e4409680f30022165a096c581000a09ec2be812c851316fc042412d8b0204b2104c8cb0157001405581d1108a21342c0827b007a3c6c2a1844883a3160413d840481571fdc2c0800504f602aca70803c81571fdc2c0800504f602ac91a803d86aa1a6401e40ab8b02001413d857d14a500160028823015604c47d6876903a215ec10441d1800a0eb2084c7f7123a4ec2055c0050b0202ac6ed84de8127024c7d940ab8fee00149d887ad109e009e8be83ac800b098c0558131000a1fbc084400584c602ac002813124f62ff40e883550a86021446395310d32009c38f876102f61a12131c8d71659094629b87a4825b266c13f85b0824b42847dd925881570064096825102520494055829f054a098ca42802d0aee089c2408446815704bc00286e105120a9caef87ad0f6a206446388cb01561c5438f824d2852150c1c8816729890a9e2bb88ca851323f41314251825a006418481d1800a1b840e88543119615f40698af307221eb43da833501fe03ec40c88c7290a4ecc05587150e3e186c0bd8dbf04a5074606988cb0afa376c2c0808506723a0c3f7801b05ae0e842d8412d861200640028355025a04bc09488cb0a8e15dc128824f03a20e2c8938489136904b6002835501a604b446585470a86074628b8581010a009c06a84550f4e269c62485b0825b15f41f340058dc200144268131025a0a2400b80290516295455a81d103660ff4552412d8fee00140988109108a213409680d30892150c19d4109854e0a7c1528c1910321afc99e91e30212062a096c3550a8604b222ac777095104b6002813106aa145c422884d0fee115c2c0877728d6021434c802701aa05ec09682d7091211d424582d5291a292437b8dd30ec21d8c43a8b810d0e1f2439087cb04b6222c2d8854714360fbc4978aa51722087c37840d3a976024e2bb872327ed00163fb800505120a2c3e0884f0afa04bc1f1400580321fdc2c08455000a213c91a87ad105e20640558093092611f414f849505e60a9460680d3010a1bdc51985b107de2a940d98ab391ae3162552d07721fe0ea487a449b8aee089c28a40938fee1154002884f0f5a) (ReplayFast.packedGroup 6 0x4ed446b8e7d0a3a087c1318dc320c215e409c812103c24c7c4388861127e25044a18997131e276c9e1931b0eae2284384866b118e213477d4181800a026c14193b511ae39f45958b2f064612f428e821f0f06098c6e187410b0251ac09c8181076a0e9c2d883fd026a162c0d381ab036e26944d38f7d075a262c4ca87a7130621fcae58bdb09424f0c277846f20ae0aec15e88b5116e0c7c77a875d056e1f643e9953125a90eb60f2825d26210c8e002809b0b020c8c1d680271b8625542b0813904c6561c2d883b18aa2087446b83fd14b639f21d6c00501361b642bb82271216370ca5d82a70ac20eae3c18c908647001404d93b505050bfe1fe82fe8507235c14183ab075a31646aa8ec31c860ff405b851d0a9a2512141c3ad07560a0c46b800501362cc45968c591aaa3b0c73e81b1064641842bc8ea68507235c1d683ab000a026c62c8d551d8614742a680b726d626942138543050602121d6c581000a026c4aa835287571604002809b28d6253c26d43a78afa41821a9cff309b50cee210952a866b154409042ff928a51e2170c50d2a9a1442152c5472b8109feacc87248487275449942418b524d0a059c2270ae6242c05941358a92162c09a89a50e9e2aba0f9ce451c120ae46ba41ef8e2a13020dec21d043e34d209fc0e5027d05461b49002827f04fc11841358a3a1702079cae5155102d6113857301bd00160f780b5037a146409a8151043a158c3d389a7000a45f4163809313a1001607980050e8a2e7434780b5037a14640f78151043a158c49b89cf126a2584498936b123e04d44a58bab1d0e135c120937f10fe1c2c75086f706a63a6a0a8c13503de06ec05a81bd0a32001407987450eee2e74a128d3516ce087c7dc840f126227540f992a522fa20fc68d82431a96054417f8d450d7a18fa121c74510e64cdc6a7863f192a35120f9c1bd1a6a087c0f780b50a32184c4ba41ef816a04d45d081bd1cae087c28c80f3000a103ca128d230a9a07bc727917d0606384a0f7c0f3016a06f409a8ba1000a50946918e57043e14643a2931303c21a447388873266e39dc1528e6a837b07cc2928135000a03cc0d7858112aa00ac34781bd043a247c2b18bab12624dac4ea8b751c3e15d4465883f109a305c75041bd81e625543bf81f30a4a06ec09a8005035e1ddc5b382431a9603941188931126e4dac4e7833b037a07ba121c00501e606bc09a8b670efe07cc29281bb0eee320c99b8d0d1a8a038c3958231126a238c09686e883e7001407981af016a348c10e813517421ddc3bf89551c9e4c4c49f87a710ae06f46e44135800a2dec079c8d703e609fc29281bb01e604d43bb8d5517b63b0c48f84b51d4e45f472141f391ae0b82079c8d7026a02d400287771cfa35540dd8525123e08747538563126224d49b588e305c23b0c0f9894d10fe1c1c8be8e4304863bec07986f71de90b8605a8e7d026a355448f89551d4d04d646b946b04fe14940dd80051d4e04d45ed82e11d86060410f840f12e90b865ed858105420a9c086883f05c2390c1fd854f0b1626944d389710f4e0eec118831701c61e9429d8e0485c32f6c25f82e10d463bea09ac27f016a51ac75380051bc2142c72181351d860ed419a43a183ca097412983918ec622ea19ac21f0a4a1faa17fc0e517624c82170c2a105fe043470280e31762099a13fc0b511ae39f205ac005098e02d2079cd670dce03cc77742099192151c17040f38b521d1c05486bf143102d600280b50e8a3e9c5ce826104d61a3c079861304fe08247438d2d1756087c19a8e9b13d2415c7508931126a24dc9b58961139e53f4385835381ca0de470f884d1a4a3a54482872b0b56259219acb9d0d1e21cc19c8ea11a920212104c0b5041209fe3bf9416841302d40028fa704c203cc309877f0eee0cd413f8353263e1a4449f8ebb0f4e2aa410443538efe1ddc69a8d4b043e039482b8937139e082419dc83b257224143138d452546353a13fc339010a09fc10e931f0cc6215a13fc40f04fe34d219cc54328150cd605a80051f4e098407986130efe1d2413587450eee2d9c5da821d263e078449f894112861e9c4cb89db046e0cd46db82098412021219ac78b14822e7434786d504fa4cdc4398bcb17aa1cac2e88cef137a2e5445088c7107e26e4944866b291a1d5ca4540f381e602d2152c72b15a6228436b4251a63e15444a2424987fa102c6b841af84c2503a05ac8d7016a00147538d55263e4dac4d281af1d8614747538d550aa2134ca248dac835f3a9c05a8d55263e4dac4d2894312e625044c7855104a2001429b82a51c8609242c481af0572500425088a10866231c41f83b9062e0cce6df85128493390c1248ea6854b51dc0de425191ae02d41288613010a149c7538d55263e0a269b589a50507101c2c5427d91321bda128c08511ae02d47538d55043a4c7c49f87a729ca3bd429c940a83df376498f8d0c816b235c13e8289000a1ddc5968b311d4e390c2a1854f04a23b0c0f7821f0a3a02d45ed940b05063bd205ac27d165a2cc41288ec30a3a001414481ef0a86390c753877709a602d46d681a713bd09462a1857704a2232419988a926e622f205ac25d09a64f048bd8dad1dde239405a427d851200143bb88d7010a149c2c08ea71c8609f42a783ef1d86087c152863d17b50a96042831904fa)) (q (ReplayFast.packedGroup 6 0x10562328eb088172d540898cce880f192c3b544059fca401c371900e868b18343ea834510350fee6798d3887eb001c86c43ef800a2d8c0728d3887cf001c8d14151a346054489f43bb8e823e94607807087731aec31693d327d90ed60ce86508763001407180eb177101d636c8074870727a476d436f836604fa1a9c67f0e490cd60f8857b115631da0f5c73b075d037e0f5822301bd0a8e1518084865705e40ba821886472b1c5b4431f9156418a165c52d29b10b26551809a857716942d38019162e04c434688c504b10a9636c85e105961c9214bc0eb10760dba01ec03d08090246048818e825f09942be812f21310a0e132840484a30e0c042424993ca508a122c3ef0489090ea3584da83ab0a5ca1d41b792aa136a0d7c89b09b5068612e87f080a3014469540938126236a0a6c0bb0299067e0b8957c83271ddc4fa41818cca3342020c051008103661e7817127a100c601880d882db1accac641698e76186209ac079142d02fe34e8c068167302c466814f1a0901d60639440804f0adc24b8f6c800b234c0028027013501ce3fa8072804f05b4207819302da009ca4c816904c24ed405981bd0a3202fc03a8613264a1a3c3bd873d04920cd46a540bf8dee21fc013873d10e64cdc059819302da52640b48261276a06f428c80bf00ea184c992868f081e162c4d289a713524dac4c5899513aa260c4b0931f135e35140c08d4f1a4611bc25084ef09e604d43a78757034e2e4433584f1082a21642d485fe817f02fc69a4169929e05a20b6c1930166009c992868f293201d40cf826b04c24ed45da816d16ce14640db8ba103c24c7c0498861127e25044a18997131e276c9e1931b0eae228438488c70cd621345ea419f8166009ca4c873d00ea37740d7819f04ca29045da816d17a60e9c28e87790126162c4d387a7142a069ca2281d4833f02cc0cf894f0a31067e4a78027264a1604a4c82710d82064ca08877b02c202cc03a86130d1e090c128877903424c7c37a893f26d6069c0cf89a3134a13c4313858b0b5221ac32141a197ee35140d08d2284a3352c6278ee9145639c2121cc3b1d76395c2468d34835f009c39e8ddd032602cca4c93250b021b1c5208bb504e2253c28e83a7174207540498134832702cc01393250d1e526403a858115d23a1c28e821f0ac209445d5840f04863a6c0729057126224dc9b589152642057c14182611a5a0d4c0d7884d0326231a141cbab15d22b9ca4c877b186609c404083a71d2a387c95181151d41090e03a82511756009c39e80b31d0e087c28e93250d1e52642c0933710e6253c74a8ea1048609843098de51a59090e7278bab15d22b9c6198271010206c41d389c503ee387c3a68925022a090a128c0b300ea3a1c28e802729324c943bd82650d8e2aec309894f1a5a3a6c619848d1c9d07362be85ac835f3a6c69689e91d4105a603a8976816701d401385810166145c29281690b0a073412881471fe60a94a0581af0ad509460598525004e526415d826b1fe62e820e6d4990ef61cf42c0857528ca0b24544832b119653dc452814704e20b844dc81cd09d902ce0138581063e051c05982a5035e051c013858101260c8c1a98251004e4c94347877b0e7a01d468d8d4b050609263bc80e50492162a1a9c0751d36387c696828313410c8e0a3877b0e7a21cc6418141010a06a421680e31fc256ac68d81151a9d0a96a4c877b0e7a09c41528a8081670c7c03a857528ca232c391884d108e00642b09061110a13dc573890b0166103c10d8335150502fe2a880be863f009ca4c807505920aec13581af1756024c0db42bb80ea0aea152c66f05490b26a4c85751196213400c82c904d6290464742c98aea232c4268019108e51949928ff30ac2418427b8a412ada1b1c364924684db04341dd4249934e26ac3d38661284e08c203ad17d000a026c03a80270e7a51ac1368248854b1e8c46c827084db009c46c82c8849309244a783528493253c013807528d61cf41248c211a3638e470982c70ef20a92124c0270efe160412482c906460ff418f8d231ce209b43cb86c11ced0c7e0d8858b134a269c9b587a72a8e352c3bc8955037a08d2164c0270efe1604138879a84931dfc6278bf70f4622ac10e82710f2e0824ab141d5968e06c45d0419f98a606c473b4075804e1cf403a82c9056e5094278877f0f2e21cc326873d0db21dfc4aa88ab15724a943b58801033e06ae2f38101803608b203ac027284a06ac0138581059250949da83530efe0404124873d02ca075427886d90f2e0c7c2e484cd085e4e7403a83b1043a154c18143b199fe2ae443d860529d5040639e84cd289609ac080943286a7255428c41ab8efe2aec5b38a4317a629045ca88ab043a08240d58bd48647151c163431f956e346c55a8e39035627a471e4249899a0922164c0270e7a082c3d141938e3e4c4cadb8ae7175604340898b6903263a820dbcb67036e1e8215ec1e504ba25e416442bb8b020d4a141c54f0aa634b2131c53b010906de5d5855116cd06066a785d11a8904862108084804f0c8c25e821f000a026c14193b504c6370c3a086d90b02235c0c08027024216c41d88ea711562ae495285cf100206ac4278efb105e074408f82091dde53e477a868f0b6d06ae95285611b8a04e644995b282430c8c25e8181004e1534002809b0506) (q (ReplayFast.packedGroup 6 0x3e7c27b4149900643aca8c4041807601040e082ef02920f2440182d300220e920a4c4f70082070401d87fd06090106020852700760bd401d8149079213cc217404180820544431859d23410546020815102fa11920a8c03b02920f2417a842e829313dc020c03b05f22a8201dc041249600ec28e4041807601040a4414d82e655ea020c03b07320534020803b02fe05440bd859f0612123414a83d70969054601d84ec829b00ec1cc817f0612010401d817f052a12343fb88bd09d64c8a020c041007605263b8817f06120e62077c76b0a12033c99940d99daa065c731404180760524020817709d9010601d83990292051c01d804111821e0c3c288bd246e001425e817f05b21fbc6ea93230bd203bc0278067091a13b40b386bf056a00642d8884701b20d0c0a6886b082249d433490b4829b3edc92c92972142017c01b83310ccd03be25e8295091a20c4030887711920f5c20e923506861afc077414991821e1401d817f029255ec06283070529052601d8399007605fc46087850f06041c24688bd0fde375499185e90292013c1bd829f020a227c0608877056a23242d8857d109a09dc36782ce829305fc01d804111821e143c1809b020e0d0c45e923705b20a540628105009a0524367814d091621acabe884d216a0e7c2d8414da3de3edc885805f037606cc51e4149868600ec0bf82d901df125c94e91ef1f6e4a6494b85f70901036645e9373142102ee46395b116d100ee01d8535144d00ee29a803b08ca0614243403b82fe00ec05d8301083e054205dc41f1f1d00ee0cf853502fe119427b803b01b20f6201dc4f7078610b41b9834306ee119416c85b101764b9c82e90b5241e0ff401d8a6f12a24e1c47d81490a9502ee27b83c3085a0dcc1a1837708ca0b6443190b320b6483405d84e7007625449c388fb02923f2c0c1814d01dd060e31c86410306183c96f414981760524a8180ef0bd218e4369414d85b23d64859905b076e05348d0814907664b8c13d82771f964b6c05681e504261b4433c88c50e49067e0bf854f0a6a05fc158819f083e106427284650cfa13da0cfc2b101820e0429a817f05b20e3c907846509ee27c433e819f19124b84368863906860a621c7c17f0a6a0ac443180c1071e0e061c08a9e871f0b641f3920d08ca13dc4f8819f0cfa149496f42b18a6a05fc15890b507d2107c1c743e9a4ea0ea423285b10826230432a8106856305fc180853502fe0b64158886307ce49cc85983e924190ac616c85530fe60c341588fb112423daa2a9c30d1f95153e18081c08a970c347e64535861e05fa293c1792345149631c86d1053317a414c4519971e00145a643e9866225241f444ed892e2a6494e42b5856a16320bfc17f0a320e661cc84ed253912d63b884b502f6489a28cc17f0a32123228ec86b246505fe358817e82a3054404245199baa4ec2283c2af055a1eb468441518b3a0542243d1a110c6468a1e5c45b184d0b3e8cf8869234505fe45e817f154223043b0878508ca0b3c0b883cb085216c41b985068797105c28c42cf885e1b3c42691df03870f2c465417f890e2a8425f81c302fe0b3a28cc48f0ff1121e28c84bf1542121a28cc519097f12fc0028d9911a2366a28ccaa103850e3e1c78084890f121c167451390062fd4169801b12aa4cca283c507144d13de27b92e710a64ba2283ca2110c649d41d490b489ef216443192ea89e7357c5fd44958d6629f2232c46525ca218c971446590d221b4973414da5ce48340a6905a87fb1f343e9920e87cf0f9c97342cfa27e455416f91a085633e847e683511f61076e16882cf0f56004415841c383b6070a1dbd2e9076e42ca1f3d20d06a249ca0edc1db05be0b947d0438f8b3a0f9a0edd20d1f960b7492441c1871e0702020d56b0081010e1eb85ac80830ff494e848d00860102045c919197d010e431929b06121252020c48d07fa4a7414a8771117a010402183d70b3e218c434929b25321fdc9ec932302f613aa021c43f0969010645e848d052a20c41fe91ef0ee24a7425e886310d24a6c94c87f715423754991804108ca0b6403085e90c2e4a5c8508895114a076c7db8043119223dc02e83d7011612d40fa81b689db218c94d43fd873255ac1fe8dd5091a1fdc45e84bd2376213442389b90032160c44a887910d6561c2bc92bd18ba23444698cd289d70c2407087710f061cfca9c80c50b2d12f6143828b05290ff624687f7117a4f64460877f0f0603841fe4341906248d48f1834087fb12f41fe84df99a6135e4688cd4897f320463d88d518fd12f66528c9f11aa328a25ac29510622a32254cd5f09b9125e435887125c912563f293b0873321ac43792e6871b1e7c30342b5856a42741ca9096856b0e6415a424984c20922046cccd1996333c046818086970e341a543a5a03622f21cdc3a507360e6485b449386ba4b9a246c48b253a214c94f448b90d6218497540d981b211943ff94ba86ef0f0c41883772a25121e108827a890318ec14c447d8d6a1aa423e418383061b4a23ec6af178511d65b183ff1a2911a67488e3105723662232c67d29c111567698edd0b563b2a218c343086111263b1857d278d111e2248447193a152464d44499982327c2aa8cb6888f152c2a78cb48493079412444438d4e2f42213c42716fa044408f8bba884f2d8c69d81151a29) (ReplayFast.packedGroup 6 0x50423a8d15084e42944218a0f06fe19c484989d9095e4d32144c9b90646231a12fc00514ee2d8c64184e90812038c80c8d3d035315840d49587085a411a122c0330e8a1df499b942313660be40fe800515762d8c3cb868f0a8614e49da84e91a5e0dcc204877701e6020c2698cf8847f044c10e80e31222099a0fec77d00661d143cb868f10e6508c4d98abb266e234c5aa8c631996333c20580bf196e22ac4aa8ad3036b088466040bf8ba21cdc3c581e111461d54a5240b7a6fe51342af4033817e550c1378033016e2f9c0028c46816f00cc05f954304ca09bc36393250a2e06d405b800501362fc40dfc5c7184d06d601980bf11b21c9c38a87132a86099413786c7264a4cdc29c80b7000a026c5f88c3d186a1b543c5821d119209f40da857f185a52240f094bf114654fc62041b5918e2934527844522fa371460d81d1188102de05f954304de00cc4698be0806702fc46c87272a86099413786c7264a145c019823f016e06d4002877703662bbc6a041b591b21c9c38a954304ca09bc6598cd518de26dc58c8cc9261a320c4d4808512aa519465295a9180502de46c87152a86099413785170a8614e404280b7000a1ddc0d98d41146a281a05bd54304ca09bc66a8cc918de02dc2a68288806702fcaa1826504de1b1c9928517006606d4002809b037e255437b887f17d2267c10f8d2e837f1ddc00286c31a3a349c44381df296906d601980bf11b21c54aa1826f0d8e4c9499b81b50a8a03fc32e85fb12461bdc31787e7113e1edc07f9467118e213c20b8043071506d605f86c7264a00cc46c87150e22550c132826f0efa4cdc6418085037e084c6558c63199606d4443878b03ba07f445194dc837f145c4aa94651192151c27e93ed037e097c4af8cbb19420914671425f994e32641228cae837f556c17c8c5f06e631840df8c68849b1e240fe4033817e236438a87112a86099413786c7264a1df499b85170a8614e40428033000a026c3bb81b3118e23243a4827d0a5e151ca9882bf05f234bc53b821f101608d449a930d1462349c222917d1b8a345469d83190d364a02019c0bf0a72550c13788d90e4e1c5438982650d8e4c9499b88d30426298c6608a6118c6332c36a822103ba231c464827d0a8e367c4a3824d199e04cc9ad8dc5088a00ca126c78b0ba207444df8c9f114645f465b423f813633aa04fc09f296e52f20fbc5790b5907ae2a8858a837f228c3c48c8a82d3077c52b40bf933a02fa0aec70d116502fe3be80bf0d7221cc3ce8a6d0e261c549ad824d119102fe99b80bf000a06fc01582710d1e1e8c38a815d168230f46208bf10ba208748f5415d817e00140df82712932084c99b81b304be02fc00281bf04e2526410987a30e4e4cdc28b945b0896151c41f82bf16c634ec69b808102d205748be8426837f02fc002877d266e06fc6238c3d101651aca9884db000a31045a08a4d0032150c13e84e9039a10240718c1b085a411c08a84e5214906fe05f800500324cdc0df8a3b05ee2f0439c946b174a077c0f58213074e0ecc28c83310aaa10f41d78b9883d70014a358ba51146077c5dd85d10f121ce42b341bf817e001400c81eb16263b6ca3581f704260e9c7198843037d07de002839f1d2506fe00293371d9a174404086b30a2e06fc73181b1138e07dc0718925124e13a44ea87a7190619ac1e38eb2837f06fc3a880050a72150c1cd8eb283d702fc002801928d607ac1d28213047e2c0c74683a72a82228c3378e2d124a0ca475685551316323472e423f8d6600144b789c911e6245caa08adb074e08fc70b43a5800a05a41cf8e8c82d31b5435980050a2e1e242e8896f1382270c0b487a7269e256ca0d821f1c8e14e473f41eba8d602fc0028019266e2bec74481df073e084c1d383b31c523aa42aa832903d639621cfd45f10fe1bda1cdc4e9081203ca0dfc0050a2e150ca2284e9034e038c0fb8a09056102fe99b81bf199e332c5f08b5519aa02fc34e896f01022724479946b206a32da0dfc3a507364cdc1cf802b0d1e09c44698cd919ce31bc040840f152a06fa1cdc3a5073e145c1cd83b311a63324207946b197e0ede0ef85490f750ece29c824287374cdc1cd43a591a62f9a1cfc8d316bd0e6e4698cd884bf2f047668edb04be350205fcccb17c22d5466a8ccf017e318a1ccced51d9a1dd476f438f81ca3aaa1c0c42d1fd103ce07180f286f72bfc0028a6486e734f40028c6a86632eb40028b52860b2d8c0028b4885f334dc0028c6485ef2edc0028b56856308dc1188777056102fe40580be85e7087469742efa0d23f6c0aa92ae85a717f42e88c40859f10ac8cc846b22790ad67c4918305d644ea158cbc701350a7e0ef81b308064f8a14cc6a326fd043e2ba8514810f077c2a484352636128427787050e124d1c04393491b6a043c17b42959146323210bc4890b69084e04d8180840f3dbc7b482df1ecd067e45594f2831b3e847bc845f1f8101ae0358a6683071b7407788c882ff2ac47494043909a0064145804282ef001446988d719d9059e0b388d12b5d059e5df88d317b505460c68d87031501ae0028b0c808301ac10384cb042e49aa01dc03b00820544246839910060bcc42f412597462fec0924151807601042468399052a0bf41e98512824b0e6c092404180820bd401d4041807601041de85130076))))) (q (q (q (ReplayFast.packedGroup 6 0xac04380cd8652026a043c08716f600cc0158005010e033469c86e10a2e2fc43bf85390a860584697808507f60562066c0cd042e05ac21c40cd99ba04bca35828304ca18c4015800500661dfc2a1879d010a1a3c45d887f019a03ac41d87531d523a241e28e28819b001461f8e8b1d9e3b140d988a303be0932043c02b0eee00140198517019a34e453c8a75060a1ab43bf85390a8634bc0428aa9126a24dc4b088e3139e040495c82f90c4e021a085c305000a34e41388bf106de532c17c40cda84a00ac00280330a2e150ca358085076203345a0829f174903362a1808528d614e43bf826f0056001428b80cd0ade4a8c08581d0819b150c042946b0a7209bc01580050066145c066812d03a330b460d8c350d5a0f12096c03300561dfc09681d0819b51ac3bf8777000a418c2be87150e461c6c4658b9d019a1a3c10d94a3126e273c1189399188108c6a518935261a00140d98a311d1a189c118426f805600140198517187e150ca3580851d160ec414f4245843a00144f490571d1a38b49178930816f001405b416d800a35043618c46827f00141c18bc082273ab4a5f8e8c821700141b78ea91d12087c0ef865a820f38ac8be8e8a810f4a8c69d402b8b2a00ac043826f1bf61dfc8dd844b058a22ec5f6884f0f565482043c02b0efe2aec2ca8033010e041c66a8cc109b61dfc5668ccb15762f84a35917d18c6327c0ee8cef199e1b04992813e820f021c01585950a2e041c3bf8abb09b5041e3bf8abb28d645f41638547048a234c5f38cc9194a088417f408780561dfc55d8595036d00ae083885b00562d7c01985950056041c1318517010e042c66a8c6f05323322085c02b19aa145c01985950056041c131808718de332465f840f044215348be83031949021e5af810b19c2335465994250efe33245f386ad081e15242c583b7134a26a466c898b132a275498692a3010e339a085d46b197d00ae083885b06461654089877f0066234c6668cab19821ab4085802b18c60884ab78cb7115645f49528c9f27a2493c088868b1286333c48a92a30cf254c4665880b02da3c3c8448be10f2a2ae2085ccab28d632dca128be103be33045308a630efe464c0c083a7088e327c14a8991021623c45498ccb25461d946674299881e3402089c263020f267417b8b5f0686165401985450efe2a04015868f05ee0a64083838b070225541248ce719aa32fc2a8811287171dfc5408c6e85ef267417b4373863208ea17bc2f70647234c5aa42f78686165401985450efe2a04015868f0532041c07388d318c610241c085750492232c667883f13dd0a660198ce10066165465688d3199a40146af8c67197210fcab78cc284bf3c6c46542498aea17c2122c8d318dd02be44d80ae84631de4075823082d705ac1244231907657820ffc0051cba27a468e41fd800a30f461a883b155207aea61890483a3274c4f5893b0366001428b899f0462087c1d884e90a6e0e3c198411382264dfc48780e72b39056610f815883731b8400281b3079506a62d581598366064c9a581fe827f3334655818118c648645f0410190161cdc07287790b5604fc9b38775120a19140dc81ad0ba617544418881106e37aa05fcd1d20320dca05bca5d1cb6171c69c40af8ac20562019c77d00662aec4d980bf016e00145e080b7000a02fc019874510e626cc76d80af016e001405f877d00661d143cb868f284626cc99b85171d663b346a08113047e027c2748e3322fa3a4ca5f8557127e250c4cb89db12661d5c9e185431cc502be05b8005017e1df401989b315762f0405b8005017e00cc3a2887313663b6c05b8101000a1df401987450f2e1a3c4d98517047e02ba080c0b7000a02fc3be8033284626cc6a040b7817e00cc4d98cd5017e00cc3be8abb16be02fc019874510e6339c05b8101017e145c2078113266e3364664854d013e0a6465289a522fa06a205bc0bf0efa00cc55d8b5f017e00cc3a2887319ce255408080bf0efa00cc3a287970d1e145c05b840f134a06a60f58cbe820302fc019877d284631ba05fc0330e8a21cc00c877d284626cc55d93370a2e07f40028245043a54c412f80bf05ee2eec5cc8a3b10162a8c19385610202151419886f72ade224c5d2828911560742080ca3b0032320cac384e90a320504216842707e6429205fc25f03fa091410e80050efa00cc3a287970d1e21cca1189b315764cdc28b81a90a8a02fc72e8ead2ade2a8c746809b03d222ac8be92a50db24d74400884f003a179c0809352817f4cdc3be8abb13661d1443987970d1e06a4002821d0032044c1918ad3017e22ac4528e4715b639fc551809f0136385c2b082888647044c10e80051d5239645c38aa31d123b240f488ab23d6173c9ae41a9800a0874a988019190613a40718409047e39747638b031546202c0d4809a84bf07f4122821d000a1df401987450f2e1a3c43989b315764cdc28b85430a724ed4274809b0daa1cb412f82f717760cc42e88143174a22ac8be81d183a214620a1c78b03c2228c0a194be84bf4ed404d8777043a001420480e3047e0ac47568ec7126203cc9b58083297e36542668e8c848b07f400280330e8a21cc00c877d0f2e1a3ca1189b315764cdc31c851716c60be453b8d3b0e6e202c2e89531048a347412f85451a5e0d0c37b821f154634f42b088930512) (ReplayFast.packedGroup 6 0x20b2019c10700f600cc29f851711a20334025407b8c72087c019853f0a8613a4015851700f64ed40578aa680f72344019853f0a8613a4015816700f6311a025c04b0a7e02da019c033020f14fc29c82168067087c0198107276a14fc2a184e90a2e026c11886a91b5d041e29f804b016e09f43c285390e92091401993b50c722a9c394821f11a2041c099812d0b5a089474985471c29041e468853f009602dc015827d0f0a14e43a48245043e150c27485b1063215641f981071d2615fc55888c904be1a3c35782250e2a22940fe85b91d99041e29f8445254a20fc6e28a01023e56b205bc8d11a8100ce29f8033046209040ff4033809614fc3b9824504fa07fc05b81330066151c08589310f4e4dac4fe95470f2205b408340b7809614fc085893126d6234405b410b8c72145c0854107aafe1e4408384b0816f044c6a0404b8a7214fc10b821f00964ed429f854309d200ac28b80b7013602be0578166816f012c29f854309d214e4015825d1bc216c405b8900809714fc29c804b042f2344759404b842e14fc2a184e90056012c0b3807b8d6a01ea025c53f048a0904118827d009615f4019424591a22c4a120c7730a7e150c2748af90f4e1aa444e423191a23b52025c53f005616c43b985170c72012c3c889fd0f4e042e4a7810a80971e1429f854309d2012c9cd822591a21a7c76d404ba8d655fc46f862d0e3e1c643b588c9044a092c357804a842f14fc0ffc8d1188d07e63ab881c83271b540d9819313da17bc0fc416d8d3e1aa40b641fd88521bec25f404b84463a2457e8afb03fa3b1446f804b0bc507f635483c483a309a48b281d12b9e3a0c4ff8ee283ef29a40028b1083ab3a440028cbc83a30d0c2df9164837f102404086b301e506e669f800518d905b669c937b1a7505ae42691de82c356244218ed882b31ca4576412f851a0a2c24d8aea8217042c553412d83ee4b0400c4113a41238ca085c21f1ab9041e3988c3c820312249e040bf941a280a05bcf1b11fe1c8c46340af81c61ad4538408791a230ea019c133003216b2015c99d0efe00ac04380050066145c0838745284a2aec5ce868f016e158403a81010216044c09680cd025e54c436695b3112605843a48159043a00140729057126224dc9b58915247a02bcab7946f15d638842a39060815f2b6c05780be82c300cc083802b010e145ca12877f15761d145ce80b7025e1b34a98811300ea098c29d8249076220ec2169049027f21bc835412f8a2e00cc015877f020e2aec09680cd0226021ca128745173a02dc0858101000a4a8c097813f13d205665d2956f066104fe756956f1d1904be3bf92a30032145c015812d020e044c55d821d0ef200cc04394250e8a2e7405b810b0ac21a3c0028263076220eca518937139e19243138bbb1606561c122412d820e1d14015877f1576021c0198517284a2e7405b80750ac200146a08a7707de29ec0968d3b0d7a54c4ad982f91126202c05f412d805600140438107284a145c019877f15761d145ce8fa7016e0fbc18281130ef204b4697821f20ae24dc10589cf048213c2096c087020e5094015800514f61dfc55d830514ee044c3a280330a2e2e7405b80750ac2098c29d95870701044e28b80330056021c08394250efe2aec3a28b9d016e042c08085610d1e0014580837b1daa2ee47458d392ade087475582632b0e0ec42048e2b0222156c955410b8db21d145ce868f0efe2aec00288ab22fa0b1c9528ab90a8e20fc2e7867910021b34213884f0c0a4d4c278821b034e042c3bc823512624dac4ea83111b6a34ea085cbb91a7247ac7674101820e1d14015877f1576021c0198517284a2e7405b80750ac200145628ac11cb62e6407281ff0d7a54c408595b3112602fe8358dc510a641b205bc68f000a026c05f821d019a2a8c05b8abf15862e6482b81ff126a24dc35e896111c6273c0808e58817f00146a083ef017d041e3bf802b010e00cc28b8107159a044c99294990d82099426d8005115625548be82c7254a151c41f812d025e1de409f95c11a5e0be40ea8d3a827f001461a8bf11882306c10f8208825f001461f8ed5132634e2096c0051cb634747058e5d043a0822089c77f159a026c121816d2056136c0dc8955058e151c0898887000a201c5f782f28227001468e82bf184d042e96c8e62820f021c01580050066145c08382712932516c04d8547021605b415f81be820f021c12140af9d12202c7494087805600140198517010e1dfc29c8543010a3b547598107043e2aec5668c47015e3b340d4809a820f150c0428539010e00ac00280330a2e3b545e080cd1d6620ec3568d41043e51ac6eb8e930c4e0f1476d856f1c65033610e80051daa2f0409f80e50d5a415c498893726d6245491e8e3304924b0475994bf1d25021e01580cd0056021c10e80050066145c3bb812d0e8a1dfc29c8543173a2aec042868f07620ac4498893726d624544e7810710762414324862702264a8c5db8ea907e252fcab441139776044c1f8917d1c59041e7558bb9247a52fc083412d8e5a00ac043823d000a00cc28b812d0efe150c0b080852a6204bc075883b0d8630f435385ab1016241497b89cd0d822584169412f800a1b0c61f412d80561ddc043823d000a00cc28b82710efe14e42a1945b28fa02142a383b1057e30fc0fe8b40810f)) (q (ReplayFast.packedGroup 6 0x1d042b087830db2087c0f2877313f627f44ca87a71f7208dc05f80d5074e16c42aa84ef062e02ec6e286d10cbe4b0c31788c504fd02463c68fb501d20064a3580ef0e82158405c81e5000a041c0b3852104ba25e415d852d292e0eb401d81c7041a136401684210252079c04881870ed203fc1be82a516d2231441a40e980324ed40774019803203a47da80050136041c3948bef032e21fc37b823081d31e347da8019017203bc0f28773000a03a43a3946b02ce026c07983ad04ba378409187290b6213642aa9559084208c40838b7f086a56b41128843022a069c10f85172a6621fc45d876304a60434abc89d70f4e260c4cb823908da13bc06a828f04a903a646880e91f6a00145e040e9803251ac7da84e301de07943b9800504ba378476f8e631d9a3a4c71981bb086a04942aa80e91daa1bac6b385ab2b5a27844f38131132a273c12993c30ec6088c3ab9531089a190c1d0886329e24b2a074c55503761e3405c94670dee56b443f8dfd13c226544ea81f9278502e6271807f017200ea00cc8d1003201e60a3800b1f6a03bc3b9878d000a3b7ca058ed502561ca4a68874713fa2814269934f122e12fc550840d01d201e460485a927f25642095c78d02b2566c25889fd269e4fe41cc40199f6a1e34005803b017203bc095878d02ce079412e93c10246072400c94970afa044a095c339001616bc3c6803b1f6a03bc0028bc11dbe3b54766825d0d5216ac54b86a513fa08bc4d184d3120a208c43191b2822702a49e0874703ca09744bc84d3039207142638113025504967da80ef000a1a3cabf95570d5e04c4316868911be2bf457d8713024904ae01693390b4504960f2825d12f220049c982530446359415e865112520b0c0c441238262325a08ac5210075042e0f2810a82272e8c3b3924c8217094c8578622820f23447314033933a00ca080cc250202267401d40ef9f6a03bc12141018a42148c60240ef81de3ed4002946b129e026c0798829001622f2079c8d11d2503be7da800503fd03a63558b9681c727dc09240db87f251b2020c4d5008103361eb80ee817f001456540af828e125204fc3d3071902561e9814881074ed443e407f8016151203ec00b147d018e21f8062803b1b7c00e406b88fe1f7202ec35f06d5012e172843a8067148c01d400b801600ac019853f004f05dc669400b8a7e0014019802b00164ed476e87770a723ac42a184e90a2e012c5df8409155224dc48a89cf004e3b4c35680af2572099c18c86250c4e04342f6816b1db1009e29f8543000a13a4019802b00164ed476e87770a723ac40258bbf155224dc48a802700d607dc28b878500ba17b4ac58ed90d4608fc69f827d0399017600284e9177e017476c86a3022a099a02ec62d0d6e4cf4a5894808097002c013802b0a7e00cc29c80051d62150c27481011a7e012c7698af912624daca5f84c71d21012e019853f005600140058027020234fc0548747276a3b74770872d0eee1b5429c8eb1043e150c2748b0b161e145c362805d0bda04cc76c84c71d2252fc0a1893f0b9e17642eb87a7269e186c11b82350b5203a406d81ad0dca23a4441888100961ea202ec31907e6156402e8a01107e058202ec10d023e4cf476c40278066001429f802b00164ed476e87770a723ac42a184e91d9601f4769805d004d01f60758af9107607aa02ec0330a7e00ac002800b00ba378469f8ee11d964ed476e872d0daa14e475881331db217440a1807c80bb00ac29f8033000a002c7708ecb10164ed476e872d0daa14e4758854309d2145c2f6831907e602bc769878500ba34fc2ac807f1db218b435d84c71d2252fc0a189430b9e25cca488687107e09b203fc11f013d01760f2825d11fe54c48b84027977e1024acd80f30106134c6cc400b819a00ac019853f000a31140058d3f00ba009c03ed17d1d21009e29f8539006600ac0028eb10a8613a428b8557297e0afc49f8edd0f4e009c57c8ed280bb00ac29f800b0066001469f80cd0a723ac42a184e900ba3b4c57c893126d645f4a5f8e9080bb00ac019853f000a31147658739001634fc0ee80cd0a723ac431c878501c62efc0998ed90ba21a6c8be8e910aae52fc4a089cb12c24c344c78ee11016228c8288a030bfa14ac252400b805614fc01980cd0726001462285391d62150c274851708ae08f402e807d1da61de40758af9107624dc48a896d139e002c5df812b252901f601980050a7e00ac0668ee10afa311429c8eb1043e01ac0fb8517004e3b743bb81b3017e3a4426281f1066a025413d83de80bb00cc002853f005603347708c450a723ac410f806b03ee145c765810b1da61e140718bbf02663b643c4831f1d22077c4518107074e3b72005c83b01d61de420486ad2572056c5cb83710c8e189c314805d024601f403f87df00160a6a085c53f0a8600142748539006600ac7588af9126e273c41d80eb188a087c28b81a90d4e3b74323889b0b52122447741078e72256c4988935261a238c0c940e3800a14fc01580331d961ce429c8eb10a8613a428b80e3081202040df959b0eee057c5788edd1226069c44d89610dfe16a43018ee0819b00ac019853f000a17b428b854309d214e4758831907e602bc769878505a902be57c829712da24da03dc7230ff62322019c8d7006614fc26b404b9072210445b862b063a) (q (ReplayFast.packedGroup 6 0x42c404c40699d0a01a469940718e824e744b4923100e101a671286971d7100867bd80211509019623c806500d203846fd84d501ae1324211843f0a82022c7da8087022a34cc7618c390e7656fca7f4087822a2b54074859f03c2151ca7e8941261a0c84043408b9f6a01a407080651bf6035c264843f0116331c65e813119d9022e03480e1153601946fd84d501ae132406c808b2376036c4688ded18de3384ac18ca481b70434ab78be681b310fc095406980d202fe3bf807980562302034c069087e3ed46af91bb0286199403180791b1e362437684d11afa2dfc6d6407980d2050c03186650006151c8dd8d5f12ce11e47da80650a82108c5508079017e316423d8d54817f203405f847b127a346205fcc3107d6307a03cc423087e134408c8079017e045473e40bf86da00ec2908e1107d6393203cce551d0a3b0c06c8a1e80d301942a084231abe46ec4b3806918fe32f465183f9057233b45508ace80d346ec6af896708f201942118a8f0116036c4688ca480cb01e403280bf022201a421f812f09862db46c08fb523762a6c67a8d6b06f23612097c079080212a205fc07900ca02fc03c877f080204440348a9b08f2180422587db129e511ca3e887f1132225433286cd28be1e1a088c07900ca01a421f8c79169601e42008bdd0efe3ed400191bb08f2316c2a38c7328fa08841238c7c817f01e4200849d09b901e621f85410222132406b80790116045456a40798222107c06b80790a8210fc09780bf022a3b0c39d8fb5000604cc69940bf83ea02fc5f5873504e603a42cf81338a8e53fa097c11101ae10fc0978cc719da3ed4098d56f18d904be03c81110266035c21f812b025e23447da91bb153631bc6528ad119c104be5af956f1f6a2d22095c8d11991044603c8069022204ac26181fa825707d4254411180f207d4034849d022213740958003129e15a47da86ec8257253c031411180d2209203cc06900f2133c2688bff11a2300203cc43f00d201e42a0811101ae135409588d1022a30ea095c1151871044603481110256234460084cb1b1504ae5ff84cb1b11044621f806900f204446c88541022a35fa088c54100d210fc088812b11a204546be412b9b1e02fc39986b519ee2ac48dd8d6c82232dbc5bb8b6b017e55bc5b04079904a13545f388d117c901a603481310efe130c26882d9000646ec23c89670c02164ca3e848f2b1d01a609581310a8210fc26184d105b23ed400191bb08f22a844b38593129e01e409788f923062084034880d20fe3554721811117b504ae0988541025504ce39a873b19d904ae26182d9000646ec23c8aa10b26259c095918322a20b7c045913b0572123c65288b12311036616c80d88263000c2c984792376150416c843f09523e9c09881430266018c16c8aa1007614845cf8e7d1c222034aa541438a82045a099c43f08f2000c2c982d9095204c47d391bb1abe3ed416c8967026631b44688c6e826704ac8a8808b05723294ab78c9882633e9c8dd82d91abe259c2a081310266045c031413397663a141fb8e2482632d4c64e83f71969048e15a81231f060bb48a3412f87f210345c9412b87f210345a6412996d22322092c7af08a1048e15a82e905ce3e4a080c69f0d6a2d6a077caab1afe203c73540d990224f12031d1bb11a2000c2a38d5f087e048c06c866500c603bc35a8729152e21744fd81e126d60402031c43f0246199400c806301d1048e21f8078821b23445fb4101a49e387a06cc43f01b103ce4dd93510ee90366332801900f2036407488d101df087400185471abe395c74381bb03c251bc5d7892d0a522bd475d40e991a234d206cc0d900f2357c33287290f1a234403191bb0006151c07481bb0a4200ec5d786110a8207840428bab1c3e0c641f981d081d323443c680331c9e2e847098085156204643578e6a80c723446af80190f1a348c4d781bb0a4246ec01d8d1b0c221504042806306320fcc87f8a1d24ad036603c866503a600646af87290f1a2344074800301b2151ca0894bf10ba24fc35487a7132e342c0198af51ce103a600c8d2317ee2fac69640d98ad2357c3b9878d01b200ec29085231c0e308c042897b15361aa472440d98a8e145c30885410b360afc04281010aca06ec1f990ca80f3134403c800b0cca000c2a388d100321ca43b981bd1a6a30ec0d99547127e24b49a78ebb0dd21e149ff407989a21e340198085098601e40018a9b0a8e1994394801911a20364a08885d0d5211ec62740d99d361e4c61940799536199400c88d117ee34b44c48d4a803300647da8005025e02fc113857700f21b6446594bb0ac216cc1d5407981361ca40748fb50f1a03bc05f850b0542043400287730d6a12c4502891704ce13a44688c8300f20362074c0ef017e3ed43c6850b02cd02fe00c8fb5000a085a05cc1bb0d4902460f2825d08ed00667da8005048a02440a3878d1f6a03a400c946b043e001408380f30a4210d405c823101ca1aac82b8931126e1e9c4c58995122a27f4a6887070e0a1ccc58a83a70b62024c2aa815b09de0ea425540b9800a3ed4074801928d6041c07984350a421dcc37b887f01720adc0d38fb927c224d205cc0910f1a3ed43b980052b3602e418584b10e663b3205cc0051f6a02443c6959b01d251ac27186f72b960064449810701e610d4290814701de) (ReplayFast.packedGroup 6 0x52aa12bc34314a105ae0b5808484ab0d0c415424d868622ba123c3430c1509161a1885084570d0c1154243a8ce0212120c34311e9040e1a18102847f0d0c741405780ae021211cc34304ad08de1a18d60846b0d0c9cb4231868636aa117c34316c9003e1a1800e844b0d0c7d24223868623f2110c34312f9085ea9780848247048c04241ff8686291a0fec343200107ee1a193cc83f30d0c30341f7868611020f9c34326f907c61a1848283db0d0c15541eb86864c2a0f3c37f0109077e1c2808483bb0df404241db865e02120e8c3750109073e1a1851a839b0cb404240f981f202120e4c343055d07161a182ac837f0d0c21441b3868610b20d8c343067d06b61a1833c80ff0d0c03f40f581ea021207dc0fb010903fe07f8084835752ac03e88650f02031a054c747015250ca0bac175040106a624c8890834301949d0899d117903960039148804b117c0728369004904b6418806081ef04b407b4087825a021a048c12d012103c609680f0825304b4094410b825a042a089c12d0225065e0968288817704b405d4193825a0ee20c6c12d059505b609681cc82d704b419d4161825a0e9a0afc12d0b59057609681a082b704b49b94149825a561a0a3c12d2511050e09685c2826f04b44534123825a449a077c12d20c1037609681ec81b704b440a405d825a3712027c12d16d100b6096802c8083135402080db151e134402e80db0f1a010400c804e81b71344020840100ba31fc7da804f80ca021421f91bb1abe013c67e8d8f1ade36241b98dac809f357c02788d11b15013e8dd843f009e33c46b8956f1ad9013e0018547087e013c4688d90809f01940428529086a0c6427789990fda52fc4688cfe80831ac44ce8065009e134416c8041272e02141b2926704d203742cf4041809e134416c826900ca010409b83870a0d0106096804f09a2005c16c8065010a036c06281230152359436f8041028e03bc148814315c2474a0a3c147241a124c94d4147828e0d641b392b0828f487c1b091f4824709a4091414385b203bc294814281b7013c26882d904d20194042853101b621ec4ac818681b70b6405480ef01b6050e16c8af7101e3362027c4d105b20194027835481bb019406e40d980ca03640424055839e074c02a8db8823755fc765869b1db103862e2806516ca0bc40708dab002a004c800800b26fa046c45c88f5045a13d209cd29120aa0d24936404b873a012a082c8c3220d039651c929106b64152058c45f23290206aa490ac8053438487883571fcd00961ae903c803f44141a890ec802f04e400f8245002d007e46b8017802e00144698a6a802f04e43e282870f660a345868ac10056009400b801f028629dc22e802915d6020456d801d113d0206ab78b12805300ac145828d0665005e09c802b15820a1c0148017051a073c413801f04e1009609c8b0d004a04e4586802b15820a2c14680e5010202c42a3850d15d503961358142816304e45608a610a420a2c0148017051a29340e782c1010304e45268ac114c2264c589402594ee007e09c8ac10052005c0a18261039e29840158287002e0a3400f826504c228ec52681b1004a4cdc57d80b1010206347b984591eed00961438017004a0a341bd810501ca3f9c7f784591fe1050ea4c802b050e00a400b828d03ae119c3e287b3113d04e64ce80030b260194042828b050e0d1a071c7ab1239017621f805c809f0ab4027834a80bb04e48dd81331abe09a403280e30db21d0447a805d084a49340328085133a357c0a48fb5194e3264654814314260c640a3414980ca02143c68149006607ca0a4c065010a44dc8a7834d22a901760718741027246ec09984d500ca02144ce88f50db2357c3c6924d00ba07cc019814281c704e48dd81331abe0194042899d00c6329c64c8ca909aa0c6463a814907da038c6598def03b620343a5414980c601940428ca919320c646af86db194e3ed462f855b028e0b445fd88050565051e2c9922a82871b6c64c41398d6201948dd84d50a0e02144ce836500ca10fc74141359cc20014658413396f632c473e88d31cc20194042899d087e00ec2918e54826309dc2ef412f8a8e0b1c1e0412d8f621ee43e387c30f7e018605f8060822b47b48fd846321c503de12e8091049e525a05bc83b016d007636c87411572372c45581e9022a00743d987c52a3e4b142b8857b00520094116816f0f823f5c46340b79da6001466f4079800a336a00ecdcb022a1e0c36c8741157222ac4aa946b118e04bc9a9884500f200740d540799156231c6e581151abe1584096812f108a51ac03c80b702ee334c66a8c63193e333c399869f0eb102de3c188ab118e372c36c8741157204546af89550ac204b409788bb10fe4d4c10d8845105e20fc464854728d601e42e78005099a02dc25f85b101ee234476d869f26d103de0028ee11d623b64406811f01ee288c098951724de1a3c2db8ed282631c1c0ae40f7800a4dac4ea924f24e22efc07b8ed2816f001405b8d3e80f31e0c03c412f8ac204e43e4412b9d660014664411999f2001462d411583d21b643a088ad0e4a2004463411186fa544a086c86110d64bfa074c1351faa1f3c7d140db8a520a4489f40d986ca3a0c1a3400185de4bf497992f9000241a2057cc3927ca34ca04cd0bf25da0e8c956408b815e11f42218bc8810f)))) (q (q (ReplayFast.packedGroup 6 0x5c44b8148833322e459b8491036d011e45c8b370922005c106804703a606640ce88971126071426d8337059a01820e2c19b038e15b428a41b1847e06be27d84ff0a0608aa0bac7091165041616081b081df2e945e08105064e03bc468817481df1e0c09f8b63178255bc5d681e116aa28ec07794fd1282250c4e589db117e158443f8149171e06bc39b8733176e2efc99b92a3264e2ee20d7c13f16c62f045aa878303c20874683880b02ce2edc9519337177649bc5dc40ef947604fc5b185470ab603bc5c74105827e2d8c5e08ba52ade2eb40f08b55043a115c443872d15462b8c28b85290a8e156c4648b8f114a041209fc13f05a62d54a1281c4827f0b4c39e81af15be04fa0d7c1af28d62e920d7c2d303ea12740d78600838b0c9c0b3813f0c0221fc4e989e126d6517c5d2917d12aa51ac5c78bad24122d8a073c3b116aa039c66641b18bca42ba0d1c7611069065627f807e802b089c00580150a2a01fa0c8d1e704e2487a0c1ca371fed055e8f283572039054e27c807e829f053c3098d410aae3a4a0a7c6131d65052e14387e902bd0436514886f021904fe09f8b47029610fc59f91bb16720c647da8b351abe2cf411d8107029e55ac5a2414f82963ed459a8d5f167a10fc59f91bb16720c6411d8b3b129e018c599414b80ca04fe5a08005166504e6458900e825b0acc0834101825a04043518ce4825b04045ae401f803e44ba092c0f1195500560e281c9002a0492082c79905c103c600288d3196502562b8809481db010488d40e1851604b205ec0412621028e4528182811301041d6405f9d9a001466c40098cf600247ad83511e6901260a580491fbe055c83f404982a620f2018c0ed2302421c0a78f90805f335400c8ee0802727cc4ae88fb00be17e44ab8fe901110046070822f06120bc400882310026002c12281fd017a0414018911124720a0401789ad09f64a44953849f032a0be2017c0bd005e25540f64031801609140fe8231002608bc00882f10612038405e810505da0d5c01887e903fa002c1228231002608bc078801105e20c2407088b9017a0414143886301460122082c13f135a04fc27d886b05de21bc083800b2266161c22d82410322136a05ec8b901e208c4009800b03e200bc0d881f30f7a13d4120895280933d5c3b5402f845e0c240058245027e0bb409c802f06ae00c6431925e805f002c112824505da42f42d08285045e0c2417882d904620124017810703fa04149308fbf24724ac40ca80bd0bf2017c3f987d105f223a4018843713e60c6c3d4413f827e0d8c17f413f90d604fa0c8c7152b45038600582450b3622e459b80e0814720cc0f982af0441004600587e9010656540518215045e135418480f1046201240098011001608943f488b901062fb444f87b710ee06440d184bb0ed619fc46341a38bce12ea0c8c61d0c3e17743b586370d8a00ac03f94bb04ed028e11784d5061203c411880490016089412281fd221a537c45c80830ed62fb4051807f0092004c00582250056064468180490056565c0c3850b28ca3e6a0c8c637034606440b385bd0165068e3698677030d03c63b1800b0fd20a1c078826117da068a0f7c2770b89068e4ce807f09fa04a2051d487014503c63b1899d0346002c112822f05e2136c17b80f10e2e07bc4ce82ca85ef2674117830905ed0bfe1a4886f25090be611782d9046201240058225048a0bb47df92a924724ac402f948f0fa217e401842c580560b12113c22700fd0bde01581fd00fe089c162c27505890bbe43792ee825b1fdc09642eda09208bc1848863208d0b9e1838254835306a46d842d59d22006465b42d3977e00645aa42d18cea2d0a167c8bb0dee1e0c12642cb89fa01fa163d18d2282117c86842c5820e04d422d90d721b2219c86542c38d960542160c203041e0f6a15fc04f118d0af626c84db041a0c5202cc05900590a0e1419078853f0a7c8a242bb8afe0f0414c42b984ee0aca08ac11505370a6c884846122250a6e22f8a4485330a6c14c42b58da6022c14a42b3859e1d6c86e42b1826a31ea037c06f0be90abe0279464855b00ac6b442aba3e64a3422f910e853f435422f919085370a6c90b846323fd0a6e235845f25910a6688b90e908c244aa14ac295243a480423190ec852b0a54969845f22610a5e65b84351981052e8c090090296421a14ac46108d64462148c6a71d9501e6354869f00f20a42146c28d1db21a8c5df428d8d6a1a7c5dd428985220a2434a828c85231aa434f8ece851b00ac09a8ed8851300ac09a8ed2850741d422f90808193032478a8f1108be3c82003c599000d05d60158135177d001e128807f000e0ddc06284fb02ea0a0ca6f88ce8507094403f800b036d09fe8ed90df08c6474213ec83b1a7109ce015827484e30d441ab901e826b235c09a4095a72a22ac04a851484df071c0164135800a00ac4698cec820f002c0158107133a04d2083c00b11ae2674083409583d21304266809484db32a40028e5084d73ac40028cc684572e0c11541cf839e56046694269906206b20d5c8eb256e0d5c8264139a4ae04e41ab903c83530d0c0d54175868605d2078c34303510216078808480cb01940424197832e0212100c343040102561a1809484cf0d0c283409f8686027a132c3432a4909861a183ba81070d0c041425f8686) (q (ReplayFast.packedGroup 6 0x202043c99d0329019e4ce80668073267401c8067800a01fa01cc00b0072019c5f680270221019e0338083933a01fa033c4fb00ce1c6c4644067801600e427d899d00222fb408888b90a060314007876b00ce193c11180830016005c4aa815f11921f8438a8723058a086405e8200810713ec4ce850309fe03140058017005609dc13a80fd02e6021c46580952a6207dc18a40678be218da02ac64f05a100e636c899d112e22e40d8800b002e052403f40138016005c09440058dee004c046804511761e0c147802b000a05dc26f4013811a011445d878300ce00e4005822509fe041c0458013038a04e420280ca8027023402280670016022c1738039044a09940f5808303820b6417881ad0726004c437900a80273d8482190470026409a01cc00b011a011427d803903d6020c0d6820b00a900e6005808d008a089414784ff09f6005c083802b013e035437b80b104ce232c4aa88c9044620c40ff8715009e1bf41398277036e143c0dc818b00721a3c05b4005820e145c00280eb14ba11cc76a40b7820e00ac28b81770b6202dc05284df04fa0564239817e81631bdc04f80d50016023402282250a0613fc27d80170056232c4648223029209240ff83c302ee1f94073855d0586025204fc6f7011a019c27f810700160234022808b038a255426c830110de0722046c955011a098c27d800b09b2136c058809f057a07e4465409f89fe13ec4658223013e07b40538314816313ec0f48133016107a627f81b7044607b20dbc4fb0016106c46588c901da09a438f88a9030a18d491a40b18442140c27d800b02de219413488ca811b002c058880909f6002c00b8107005613640db88c90292092445088170dee56cc0bb8199011a3b7c770805f1db63b5405a897e836f098c00584d905fa088428184ff09f6002c083802b119605bc1348865053204540f7839d0b61062638a94ec8193041c00580c8828b163c00584e109b212b425c81e90b1e041c005946b0ae215e4463807f04a2079c00e81b7001b082c106820f10ca24a40c4800d0d0605120dbc1b710d20a520f8cb9b08be43e41758f7483df09fc0f7846b08be49120f7d0fd08c243da0f6c10700560ae20e5cc29297906ee449889700c102ce0c380b3018d06d689b915308c2458a0c1c39520f500de08a803704fe0b8c0da403785360ba416d8036820300ac080405380a62a7201cc0390305037e083802b082902d60dd809a80ab002c015827501be015405a409589c2025426c41c9a07a41342318fec838b414c7fa846320dd070e354829080ab1c5c02a41c1860208da0dcc0a704a900de87c924108c6494a009c037002506de0db81b925ae117c89a41b988d6118488e41b7a44643c423192048107128c0418864836b48848778463240506be66480bf1a1d067636c95948333041c01581310c2a026a0abc1070056145c164813082ab055410f82f282ab06d4631414b805602960528212826323446694125920624ac36c889e81c322e43f0800b002e028c38d932d009d028e463812501c2192c051411d839609ba081c0a72af5040609a8c4481cb1c6c0d740c781ca041a023c0c7008e29ca072c13501dd023666a8181110e0232065cceb000a3b7a058c30f09b1012e0808005051900e605882d906120bc4025803901ca3f74980925525ea032c978404ba26644b48948f8121f617e40aa804a81cb00e423192cd25aa490c9638fc701970e7400940b1a56e4444231929081170c2411a40158b2200541b48156802b40748338351206d00060458015000210c4180807f005604c415080cb0365022e0008431060201fc005802b1172255404581310542089c24d85771502032caeb811d11d9022e03f8955000210c41808107001600ac08181a9280a126c13b800707ea02c4072400180fe041c005802b000200444aa8a9d020606a4a0283451492126c22f827701c9000600080158dee36c2000c07f001600ac54e81ef044a0b9c15082270aee052c0fa940f042a232c46489550dee55f438f80150bb60b64184808b055205dc000802f01ce22c4832414b801600ac13d83dc81970f3c0e1406b80d60b1a060c0cb01822a72078c04f0249011e067935e8013009c0788047145e0c0420d8009077e04ce1e188ca80130704004824704bd011e248804681e312440238491004e03c446086f303fa1e14126877081e312448be84db0416083c3d18293004e069ca05821711821bcc224886517da052c09982a30ee200ec078930282671884092c043118d03c60cc8125026603c472f8e4704da396c6fc8d1c8297124401388c10de62fb4432917d09b6082c1498217041e1e8c106887f034e0d2c1aa804d0fd2052c310803b0b2e231c1f0818f0d1e066409980f11112397a0ccc177033204ac4688eb08333148426f4047a2fa1362013c027000a011c083802b0a2e124400b887f034e46ec8be810f04d63b84748843516fe11c404d898102c2262ca9b81b8821f2344068c019000a3504749814f0fad009e01591bb004e05dc26b40278056009a023c491033a21940cc820b190e011c13181fd01a201f402683b5049a097c282810f04c613ec0db8377119506de0f1818f03fe232a068c8b9166e098c00b895509b209240a494650fc21f9c38d931701a2106c0c38a9d07a20c52068c02b2b2e03442ef419d8922) (ReplayFast.packedGroup 6 0x22e40d282bb012e048a004c00b0002098c452844f11521c7c032825d000a2a740b1817b042a081407f80f5029a03ec06a8017020e00ac45d8009024642c410d87690d0e00540b281bb02ee0a2441a82ab118a26e443580990b61005613180650056001c0bb800f82ae010a004c01b020e00ac28b809700ee0bf49c481770b62524c02d80a52032014a000c005001200041a2899d001e001e083802b010100064ce800b003e22ac26d801b0e3e003c0048005020e00ac28b82f5061a0c3c00a868f271201fc000803d083602942d88177000e016c21980b50eee014c3969534802b00244ce801f11561c8c38a80870016136c00280010656061400a401f801e26740048107005623244638177011a07ec1e681b30b6206fc0a980070116001400f817d094e01140144007861e00140038091094d0116002810708be01141b4835101110246002810710da21a40488190800f00140bc80070465024622f9132811b00ac0bb899d001e00240028107068a022e05a805a81130014083901308be3faa043c00b0036242426d405b8056137a029cd4100723a4c229805e801f1e0c45d899d0012001400580530e2a1c8c455801b09b6003c484805b030a000202dc009133a014c38a8723001622ac26d800f010e001444b8017009e016400d830d061e00ac00a817700b5021e002832b0001020e0c2868080b71a3c0c4811a80b32114483400f933a002c02988ab00361e0c00487150df2225c36c8005002e041c0158a9d068a54e403f800100b2003c12b81490326215428081370ca616c40bb8a490236117c155839723c9016636c800b00fe255427e84db001e2b22029c99d0016005c44b8893118e26e402e88c90f061b64004800500fe255427e84db024a2b24400800f0976177a004c99d0016014c1678053001601fc4aa84db0416001434c802b001216c4005807f0352255426d820b000a006c17a813c80a7002c03f895509b6082c00285de8093041c00588b90f0a0acc38e8532808b441c1a78ff6808700ac28b8ee101a2008a01fc05d103d00e60158ee0806f0014005865100a6075a01ac0650016136c0f2825d12f2006c0908005002e00ac36c95b302ba1d04892852d031a022404880f7020a1da40c3818f037620d407f88c50549008e09a8cd48037002c26c4013800a041c28b84730ede0a3c01f400580720014131804503a201940058059010e006c00981e528d602541ec825907ae0e22009c01b00261eac04187af010e00141318059007201140e88065020e002c011808d10f61364108820d115645f4464864b00b600dc45c80c90199008e00d80130f56020c3d78087000a098c02c83d9007201140ee81d100ca002c01584cd111a0c5422780a1041a029c05681ed018e536c45c8a4b0091006e00987ab000a098c02c83d32666006c0cf82d68027001413180591062010c00993330036008c556808b0069008e01c800500ca098c02c804300f620c40098087008a07440058023012615fc1c48095911a1362049c00504c6016402193330c96033c0b7946b01160232011c09300160014131805900864ccc32580cf02de21940118087008a07440838025006d024e002826300b2010c999804503a2002c45c819d008d02360028065020e145c08c82b1026a08746cd8aa31b2d022e2668038810f01644188039000a098c032808b010e133404680430afe004a043c08b000a021c02c87f701060114131806500161364455917d11924ccc256886503da1fdc1a08822811b1ebc01c800504c601641ec81dd03a2019400584cd0626205c22780b30072001402284cd0116021c37b826300b20f640ee81d100ca041c0158d6904ee0aeca8e81508117001404386f7072200e4022826300b20f6441880650016005c083802b03ca51ac26c83a104b6094c1eb820b2666008c012948d01b60ad2043c05910620014131800b002e22e43f0804f0145020e02c88310016005c033c1bb2b65016601c800504c60194005801700564a9446388cb0e461c7c45080590c9628b40418809133613641898087041605dc01780670331021e002826300ca232c02c8a2d010600e4022800b254a136418988090c96231c452844f11421c540e881070112537c125816f01c204540028065005605dc0cc8092810700140e8810c80b3002c952800504c6231c452844f0e3e1c8c46581d1002e076c1ea804f0106043400281cd007201140ee80650016005c3f087e309b20e4404b8313034a0162041c8cb07aa4a9401c800503ba07440328083041a02ca041c8cb0afa001403282ac80cf1e0c0b791af038e093c0854039800a00e4005946b00ca136a01cc00504c6002c03384a303a61c043c1800504c6002c00b95b30072225c0ed80f080cf019c04184ad09662322041c00500ca002c26d4067800a019400584db000a0194015827504c6011406481d1020e0acc45c8047254a45f499940618d1e1aa434f8ed50b963b6a01cc40726664d12012c00b20be14cc4644005804a00e40308599000901860128061007213ec0994061807222e427d80e5119100e603f8599004b00940338011133a002c00b808309f6255446488cb03f222a4452883100c21f8415e4025933a01fc0338011133a00e40838087004a08e40058017005613ec46488cb115220c40dd808182ee02d426f4025804a))) (q (ReplayFast.packedGroup 6 0x14083800b118e2324a35819f096e12b400a8dbd1ad216c400f84cd003a083c21784bf001a05c401081091256038c44f8023036a0b9416f820707523e72011c0010012003c455895500ca00ac8be800b28d6232425b8015003e0074463819f1b7a1334107842f04a200340108109097e35a45d3402180ca04d402d809b005612fc083851727d2090c35f80291046364c2398f0505ba3cea00fc8c70016074c25186d90f0656cc380876b0dde0d4c40f401580020024007895500ca002ca35813502aa22ac46484ad0a8e231c015917d020e0054270802304ea04841598157112e224c0108013084e0a0a00ac00100ca0024007800b28d604d44aa815511562324256917d04a20014266801d085e00940548015013a015c09694db0cba007a012c05b0136041c015818502ae05140958ee110fe2e2200ac00100ca0024007813500b6007404d8107016a00ac26684bf22fa10bc45588c9095a067c28b8823002a090c01484731b2607c416e8f7e802b0004004800f099a208c032802b097e00740058135033e22ac463917d1256038c08d889f01d21bdc365400f80ca002c015801b09b60484517830d061e16c4131807b001e005413b857f29be232200ac02b02ee016c005801905aa00bc02980df2b661d040b295cb11260864009804b01064b3c43192d080270014005801700b2017415f400f805605dc02d81070a2e069c08781d504d63b8406f855516fe026cad9887f08e226044c3899512725084997400980120004032800b001e136c1058005153a01340d38017020e145c1318015004e02ac45d95b3026a0554021876d0296004c443872d052e54ca00ac00b0012003c0008263143a019426d820d000a2a7402681a7002e00ac28b80150ec61da40cd80c3072200dc9f5802d0e02225c449803500621d7c02e865902ee016c2d8810f02ce1b4416a826b01be4ebc2aa83ff118a4a2a00ac00104c60024032800b001e136c105820f0406001454e807d00560054450802511960c9446e80c100de0af4404803102ee0664017403180ca002c26d820d000a005c01a856101764c0a012c01511520004131800900ca002c0078005153a01f40d38017026a010c01287832b664d4c0dd40259142002400080650016003c26d820f0406001454e807d125217d415e880903310056000826300120194005800f09b6082c0028a9d00fa005c01588c90afe2374060806d023a05dc02d82d500a600ba007c00b000a2a74004807d009a005c455917d254a232425b800f03a653d43c195b311261bbc44b803e801f00040328005153a0024005946b026a00ac6b48955033e4a948be88ab00fa08344ee801d10ca243400a93030a7a003c0f180310a3100560028001153a00244aa801d00ca51ac09a8155009a035407f8135002a25ac00fc1570051005609a8157003d003e03e8005260614f4681842720fe060c83e4009805605dc01e8009000a000454e80650056003c10a827728d60b540178263002a017c3c18074802b002c000800900ca00ac007827704c6001454e946b002a009409f802f05aa00f400b81070f0a03e402d805302c20adc56485b100a2566c1ff82aa802b002c606871d2b961bda007c00104c60004032810700120054077803d0016001454e802b001e079416a802f011e00e438e8025056621fc45c84851592014c6698ccd030203cc665403980560004032802f05aa006c00580170dee03e4ae58c0d0286017a007c00100ca006c0058009000a2a7400b80390dee1e14ae580450e2a2294a6f94e705f602148588769008e49440cb8897001d011e0008065000a011c46283e50649011e002810700d60f8c1e040458016005c46488c70afe003c4258847037500e60648009000a000454e81070e3a009415988b9008e040c11694df0ed616f401c88c6802b00240028001153a22ac8be895528d6232402480c9008e005492880450ebd005601e801d099a067c8be800100ca005201ec00b001200140008a9d00ca005c083802b09b609ec455917d12aa51ac95280c9119204bc0248155095a008c02388bb02ce00f40228283084e212402c81bb02ad011652f8141045a4fb201ed57b0e3a1d7c116813b0ed600e602a803080130004032800b0012136c8be895528d604bc09a81550046055c083802b0016000400280650012136ca3584e104ea22ac46484ad056625540648135002e2a7407d80f501ba067c95280ff112e224c02e8289053e015c36586090629008e09a8107005604ac0118d411dc20a7462340098002001454e80ff01aa00ac0048177007a098c032802b0a2e0114017812b0046350401c8e93037a3c9ca5f404580ca00f400d80a72156002c07688c904c600ac022803505aa017e02d8053820e00ac00c826b16fe3b72022c0a70016231c03280170afe055402d83e1012e004c0b59125013500f6005806528d6007426680a9026a00a402d826300ca04d40aa8013013500a609a8107004600e40658ed50172017a004c001000a2a740328163001245f400e819f099a005200fc517004600e476d80cb1daa1a4c5384015800a00ac2d88007097e0fe4552400984ba0004131800b00ca005c00488c9118e15fc425884700ce003e015817702aa001c00740098002019400d825d000a2a740b1820504c6002c00b81070e3e229422780090ec6) (q (ReplayFast.packedGroup 5 0x6404d946b05aa228c7698779000a21fc00380b50a4205a41358c4528e60a9c06980110a1621b4431957d052644ba00cc003000e253c3c18e61150214841354017885e2b3a00ac01511a205dc004c0050006002200ac001000605dc7708ecb10161cdc76981c31dba1154002887f0eea279c9a79363144a05d42fe4003817e000a000c001022d004e000822880230004093400f80022a82006c0011181000e21f8001000606bc01d88bd00ca14a45c5889b00c6199443f8d5f1f6a46eca05800d00d201045d94003801e06848dd80030002164c06c400f800200ec032851f01ad0036032803300c602ba005c00128150026000887f1dc20024a058899112e3b547318edf0d522f7c66a40098002002408b8ede801300bc6a0800b001e231c0068008801f00046a08cd5043a1ef45898ee1002220fc462805d108e20c4a058dbf0a2201e4007401191563a4c0f0871f1dc2232c2a381d90d1e1aa434f8ed5292256b2005c0011626013c4638ee1001a002476f8963001626e402e87030f1e335471995ad043a4da2006c001047a20fc5898ee100760784749895522fa335409585212816398c76a88950d52017400740099dc21ca4464854710fe00247318ae319a900264648547118e2c4c44a814700ba0022005cb13009e06ec46488c7109621242a380099c665694ad64007800200ea002c8bd00032674000800503be041c005802b0a2e05dc131805b000e1e0cad987e91126004c004812b005e3b840de8edb1a8201843b98dbb188e00740388e93029e011416c8435297e09e40f085eb114224fc4a089430eae22dc4cb898f13b613bc255866d00e619aa004c02b0002001cad987e91126004c43f800502ee016c131828f0016005c0838517001a05b4a358019001216c406f8eb11db2228c2aa884308de26044c5899513aa128425293c309de1c2c3ab83a90ce5003601580072b6621fc002817704c6000414781070a2e003400888d101be3ac469f846f131a54da008c02b11a20752006c007000a00ac0bb805b04c645f400e812f11a2041c0158d3f13260402004c02b02ee51ac16a4007800a00ac0bb805b0136098c003801500b600ac0838517005e3b840de8d410e5240c450587a710fe27f437b8a970d523b52002c009000200ac00886f72b6605dc003805b01360014017801a800b00240008011000a041c28b888720320354006401b805605dc02d8d411daa3b8410e86a901d61ca44fc401580020a3c083851708e5003e0958ee11a823b6c719811f0395003647581ab0692239a004c5990002079c03f895500020c0400d4001800201940158009001e45f44aa88ab04a2) (ReplayFast.packedGroup 3 0xbf001605dc00488d1000600140988007161a00048be800f039e09ac2908e611132051c463804f001a076c0d1400f80062c3400381490aea22640098e610a521e62000c0030262003c69f821d1da62c3400280151c6200445df80171d220784abb855b24de24fc76c934f0d7e0064730941b00023b7200cc89511320174a748633057d005e001821d161a001c4aa88ab254a09ac10485211db23984422884902b5004600183790d2e09ac4aa8e90801f000c586800510fe04c400a946b05aa006404d80111cc222640b68e310036044c0b383ff09a612fc007896708d2005a00dc00328be3112008c0030262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38014 : (runProg 6 (evenMask 217) (s38014,get4 s38014 0) p38014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h92 h118 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2613 113),(R Z6921 u16 16),(R u1 Z3 1)⟩,⟨(R (R Z591 u16 16) u28 28),Z3761,Z7438,(R (R Z591 u16 16) u28 28)⟩,⟨Z1213,(R Z4949 u124 124),Z1213,Z1213⟩,⟨Z1862,Z5494,Z1862,Z1862⟩⟩,⟨⟨Z159,Z2949,(R Z7057 u16 16),Z159⟩,⟨(R u49 (R u1 Z846 1) 49),Z4236,Z7618,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1341,(R (R Z5085 u78 78) u124 124),Z1341,Z1341⟩,⟨Z2038,Z5655,Z2038,Z2038⟩⟩,⟨⟨Z292,Z3375,Z7218,Z292⟩,⟨(R u92 Z1026 92),Z4560,(R Z7844 u118 118),(R u92 Z1026 92)⟩,⟨Z1498,Z5208,Z1498,Z1498⟩,⟨(R u43 Z2211 43),Z5978,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z397,Z3563,(R Z7337 u16 16),Z397⟩,⟨Z1133,Z4802,Z1133,Z1133⟩,⟨Z1625,Z5352,Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R Z6760 u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z2679 u120 120) u124 124),(R Z6942 u118 118),(R u65 Z27 65)⟩,⟨(R u45 Z634 45),Z3854,Z7481,(R u45 Z634 45)⟩,⟨Z1239,(R Z4976 u124 124),Z1239,Z1239⟩,⟨Z1888,Z5532,Z1888,Z1888⟩⟩,⟨⟨Z181,Z2999,Z7109,Z181⟩,⟨Z921,Z4350,Z7660,Z921⟩,⟨(R Z1381 u28 28),(R Z5109 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2058,(R Z5690 u124 124),Z2058,Z2058⟩⟩,⟨⟨Z323,Z3417,Z7260,Z323⟩,⟨Z1063,Z4656,Z1063,Z1063⟩,⟨Z1525,Z5242,Z1525,Z1525⟩,⟨(R u107 Z2239 107),(R Z6250 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z446 65),Z3608,(R Z7365 u16 16),(R u65 Z446 65)⟩,⟨Z1155,(R Z4835 u124 124),Z1155,Z1155⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5391,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),Z6784,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z2790 56),Z6974,(R u1 Z44 1)⟩,⟨(R Z747 u16 16),(R Z4038 u124 124),Z7517,(R Z747 u16 16)⟩,⟨Z1280,Z5014,Z1280,Z1280⟩,⟨Z1962,(R Z5574 u124 124),Z1962,Z1962⟩⟩,⟨⟨(R u65 Z221 65),(R (R u126 (R (R Z3208 u118 118) u125 125) 126) u128 128),Z7160,(R u65 Z221 65)⟩,⟨Z958,Z4430,Z7705,Z958⟩,⟨Z1412,(R Z5138 u78 78),Z1412,Z1412⟩,⟨Z2084,(R Z5740 u124 124),Z2084,Z2084⟩⟩,⟨⟨Z350,Z3463,(R Z7299 u16 16),Z350⟩,⟨Z1094,Z4741,Z1094,Z1094⟩,⟨(R u126 Z1560 126),(R Z5274 u124 124),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u107 Z2272 107),Z6414,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z484,Z3652,(R Z7386 u16 16),Z484⟩,⟨Z1177,(R Z4865 u124 124),Z1177,Z1177⟩,⟨Z1773,(R Z5428 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2517 113),Z6830,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u56 Z2849 56) 64),Z7010,(R u1 Z92 1)⟩,⟨Z810,(R Z4150 u78 78),(R Z7574 u118 118),Z810⟩,⟨Z1316,(R Z5061 u78 78),Z1316,Z1316⟩,⟨(R Z1994 u118 118),Z5612,(R Z1994 u118 118),(R Z1994 u118 118)⟩⟩,⟨⟨Z258,Z3321,Z7189,Z258⟩,⟨Z995,Z4492,(R Z7778 u118 118),Z995⟩,⟨(R (R u92 Z1465 92) u124 124),(R (R Z5169 u78 78) u124 124),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨Z2155,(R Z5780 u124 124),Z2155,Z2155⟩⟩,⟨⟨Z380,Z3519,(R Z7317 u16 16),Z380⟩,⟨Z1110,Z4768,Z1110,Z1110⟩,⟨Z1601,Z5320,Z1601,Z1601⟩,⟨(R u109 Z2315 109),Z6719,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u43 Z531 43),Z3707,Z7414,(R u43 Z531 43)⟩,⟨Z1194,(R Z4911 u78 78),Z1194,Z1194⟩,⟨(R u107 Z1819 107),Z5459,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z6889,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2628,(R Z6926 u16 16),(R u1 Z8 1)⟩,⟨Z602,Z3769,Z7453,Z602⟩,⟨(R u56 Z1217 56),Z4956,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1869,Z5510,Z1869,Z1869⟩⟩,⟨⟨Z164,Z2966,(R Z7063 u16 16),Z164⟩,⟨(R u113 (R u65 Z872 65) 113),Z4266,Z7634,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1345 92),(R Z5091 u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2046 u111 111),Z5663,(R Z2046 u111 111),(R Z2046 u111 111)⟩⟩,⟨⟨(R Z298 u78 78),Z3384,Z7227,(R Z298 u78 78)⟩,⟨(R u92 Z1030 92),Z4568,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1506,Z5216,Z1506,Z1506⟩,⟨(R u43 Z2222 43),Z6050,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z401,Z3570,(R Z7341 u16 16),Z401⟩,⟨(R Z1143 u118 118),(R Z4810 u124 124),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u64 Z1640 64),Z5358,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u49 Z2688 49),Z6950,(R u65 Z31 65)⟩,⟨(R u109 Z663 109),Z3861,Z7492,(R u109 Z663 109)⟩,⟨(R Z1249 u120 120),Z4986,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u45 Z1899 45),Z5542,(R u45 Z1899 45),(R u45 Z1899 45)⟩⟩,⟨⟨Z185,(R u127 (R u107 Z3042 107) 127),Z7119,Z185⟩,⟨Z926,(R Z4360 u124 124),(R Z7669 u118 118),Z926⟩,⟨(R Z1385 u28 28),(R Z5116 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u56 Z2063 56),Z5708,(R u56 Z2063 56),(R u56 Z2063 56)⟩⟩,⟨⟨Z331,Z3434,(R Z7268 u118 118),Z331⟩,⟨Z1068,(R Z4684 u124 124),Z1068,Z1068⟩,⟨Z1536,Z5252,Z1536,Z1536⟩,⟨(R u43 Z2243 43),(R Z6266 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z460,Z3616,(R Z7371 u16 16),Z460⟩,⟨Z1160,Z4843,Z1160,Z1160⟩,⟨Z1731,Z5403,Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6795,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z2830 127),(R Z6978 u118 118),(R u65 Z64 65)⟩,⟨Z752,Z4066,Z7534,Z752⟩,⟨Z1292,Z5023,Z1292,Z1292⟩,⟨Z1967,Z5590,Z1967,Z1967⟩⟩,⟨⟨(R u65 Z231 65),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7175 u16 16),(R u65 Z231 65)⟩,⟨Z968,Z4444,Z7710,Z968⟩,⟨(R u92 Z1444 92),(R (R Z5145 u78 78) u124 124),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2093,Z5755,Z2093,Z2093⟩⟩,⟨⟨Z354,Z3488,(R (R Z7303 u16 16) u118 118),Z354⟩,⟨Z1098,(R Z4751 u78 78),Z1098,Z1098⟩,⟨Z1573,Z5287,Z1573,Z1573⟩,⟨(R u45 Z2297 45),Z6429,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z499,Z3660,(R (R Z7393 u16 16) u118 118),Z499⟩,⟨Z1181,Z4871,Z1181,Z1181⟩,⟨Z1780,(R Z5440 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2521 113),Z6850,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u56 Z2854 56) 64),Z7025,(R u65 Z115 65)⟩,⟨Z820,(R Z4172 u78 78),Z7582,Z820⟩,⟨Z1326,(R Z5066 u78 78),Z1326,Z1326⟩,⟨Z2006,Z5620,Z2006,Z2006⟩⟩,⟨⟨Z264,Z3325,Z7194,Z264⟩,⟨Z1002,(R Z4504 u124 124),Z7788,Z1002⟩,⟨Z1470,(R Z5178 u78 78),Z1470,Z1470⟩,⟨Z2178,(R Z5793 u124 124),Z2178,Z2178⟩⟩,⟨⟨Z385,Z3525,(R Z7323 u16 16),Z385⟩,⟨Z1114,Z4784,Z1114,Z1114⟩,⟨(R u127 Z1607 127),Z5327,(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u109 Z2326 109),Z6734,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u107 Z548 107),Z3713,(R Z7419 u118 118),(R u107 Z548 107)⟩,⟨Z1199,Z4922,Z1199,Z1199⟩,⟨Z1837,Z5466,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6903,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2648,Z6932,(R u65 Z19 65)⟩,⟨(R u92 Z608 92),Z3810,Z7459,(R u92 Z608 92)⟩,⟨Z1222,Z4960,Z1222,Z1222⟩,⟨Z1877,Z5516,Z1877,Z1877⟩⟩,⟨⟨Z172,(R Z2972 u62 62),Z7070,Z172⟩,⟨Z894,Z4296,(R Z7639 u118 118),Z894⟩,⟨(R u92 Z1349 92),(R Z5095 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2050,Z5667,Z2050,Z2050⟩⟩,⟨⟨Z308,Z3393,(R Z7234 u118 118),Z308⟩,⟨Z1034,Z4572,Z1034,Z1034⟩,⟨(R Z1516 u125 125),Z5223,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u107 Z2226 107),(R Z6170 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z405,Z3578,(R Z7347 u16 16),Z405⟩,⟨(R Z1147 u118 118),Z4820,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1654,(R Z5370 u124 124),Z1654,Z1654⟩,⟨(R Z2457 u16 16),(R Z6773 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2720 113),Z6960,(R u1 Z36 1)⟩,⟨(R Z692 u16 16),Z3866,Z7501,(R Z692 u16 16)⟩,⟨(R Z1253 u120 120),Z4997,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z1925 109),Z5546,(R u109 Z1925 109),(R u109 Z1925 109)⟩⟩,⟨⟨Z189,(R u64 Z3063 64),Z7137,Z189⟩,⟨Z932,Z4402,(R Z7678 u118 118),Z932⟩,⟨(R u92 Z1389 92),(R Z5122 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2067,Z5712,Z2067,Z2067⟩⟩,⟨⟨Z335,Z3451,Z7281,Z335⟩,⟨Z1076,(R Z4700 u124 124),Z1076,Z1076⟩,⟨(R Z1545 u62 62),Z5262,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u43 Z2247 43),(R Z6286 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z471,Z3632,(R Z7375 u16 16),Z471⟩,⟨Z1164,Z4853,Z1164,Z1164⟩,⟨Z1754,Z5419,Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u56 Z2841 56),Z6984,(R u65 Z68 65)⟩,⟨Z767,Z4104,(R Z7557 u118 118),Z767⟩,⟨Z1304,Z5036,Z1304,Z1304⟩,⟨Z1976,Z5598,Z1976,Z1976⟩⟩,⟨⟨(R u65 Z239 65),(R u64 (R u56 Z3281 56) 64),(R Z7180 u16 16),(R u65 Z239 65)⟩,⟨Z984,Z4451,(R Z7719 u118 118),Z984⟩,⟨(R u92 Z1451 92),(R Z5151 u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R Z2100 u120 120),Z5762,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z360,Z3495,(R Z7308 u16 16),Z360⟩,⟨Z1102,(R Z4756 u78 78),Z1102,Z1102⟩,⟨Z1578,Z5298,Z1578,Z1578⟩,⟨(R u45 Z2301 45),Z6442,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z507 u78 78),Z3677,Z7400,(R Z507 u78 78)⟩,⟨Z1186,Z4878,Z1186,Z1186⟩,⟨(R u43 Z1789 43),Z5446,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z6863,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 (R u56 Z2860 56) 64),(R Z7031 u118 118),(R u65 Z127 65)⟩,⟨(R Z824 u78 78),Z4204,Z7599,(R Z824 u78 78)⟩,⟨(R Z1330 u28 28),(R Z5073 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2021,(R Z5629 u124 124),Z2021,Z2021⟩⟩,⟨⟨Z272,Z3337,(R Z7198 u118 118),Z272⟩,⟨(R u92 Z1017 92),Z4532,(R Z7813 u118 118),(R u92 Z1017 92)⟩,⟨Z1488,Z5194,Z1488,Z1488⟩,⟨Z2199,Z5823,Z2199,Z2199⟩⟩,⟨⟨Z389,Z3536,(R Z7327 u16 16),Z389⟩,⟨Z1121,Z4789,Z1121,Z1121⟩,⟨(R u127 Z1611 127),(R Z5337 u124 124),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 Z2331 45),(R Z6748 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u107 Z557 107),Z3721,Z7426,(R u107 Z557 107)⟩,⟨Z1204,Z4927,Z1204,Z1204⟩,⟨Z1843,Z5473,Z1843,Z1843⟩,⟨(R u49 Z2578 49),Z6908,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2675 u120 120) u124 124),Z6937,(R u65 Z23 65)⟩,⟨Z613,Z3830,Z7474,Z613⟩,⟨Z1232,Z4968,Z1232,Z1232⟩,⟨Z1884,Z5524,Z1884,Z1884⟩⟩,⟨⟨Z176,(R u126 Z2990 126),Z7087,Z176⟩,⟨Z906,Z4322,Z7654,Z906⟩,⟨Z1353,(R Z5102 u78 78),Z1353,Z1353⟩,⟨Z2054,Z5682,Z2054,Z2054⟩⟩,⟨⟨Z315,Z3401,Z7242,Z315⟩,⟨Z1044,Z4604,Z1044,Z1044⟩,⟨Z1520,Z5230,Z1520,Z1520⟩,⟨(R u107 Z2232 107),(R Z6242 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z434 65),Z3595,(R Z7351 u16 16),(R u65 Z434 65)⟩,⟨Z1151,Z4828,Z1151,Z1151⟩,⟨(R u92 Z1662 92),Z5377,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R Z2483 u111 111),(R Z6777 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u56 Z2738 56),(R Z6967 u118 118),(R u1 Z40 1)⟩,⟨Z696,Z3890,(R Z7508 u118 118),Z696⟩,⟨Z1275,Z5007,Z1275,Z1275⟩,⟨Z1943,(R Z5563 u124 124),Z1943,Z1943⟩⟩,⟨⟨Z194,(R u126 Z3203 126),Z7146,Z194⟩,⟨Z941,Z4424,Z7697,Z941⟩,⟨(R u92 Z1393 92),(R Z5130 u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2077,Z5727,Z2077,Z2077⟩⟩,⟨⟨Z346,Z3456,(R Z7294 u16 16),Z346⟩,⟨Z1089,Z4737,Z1089,Z1089⟩,⟨(R u126 Z1552 126),Z5269,(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u43 Z2251 43),Z6350,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z477,Z3639,(R Z7381 u16 16),Z477⟩,⟨Z1170,Z4860,Z1170,Z1170⟩,⟨Z1769,Z5423,Z1769,Z1769⟩,⟨(R u113 Z2513 113),Z6821,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩⟩,⟨⟨⟨Z87,(R u64 (R u56 Z2845 56) 64),Z7003,Z87⟩,⟨(R Z775 u111 111),(R Z4112 u124 124),Z7569,(R Z775 u111 111)⟩,⟨Z1312,(R Z5048 u124 124),Z1312,Z1312⟩,⟨(R Z1990 u118 118),Z5608,(R Z1990 u118 118),(R Z1990 u118 118)⟩⟩,⟨⟨Z251,(R u64 (R (R Z3287 u62 62) u63 63) 64),(R (R Z7184 u16 16) u118 118),Z251⟩,⟨Z989,Z4472,Z7770,Z989⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R Z5162 u78 78) u124 124),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5769,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z372,Z3501,(R Z7313 u16 16),Z372⟩,⟨Z1106,(R Z4760 u78 78),Z1106,Z1106⟩,⟨Z1586,Z5314,Z1586,Z1586⟩,⟨(R u45 Z2310 45),Z6582,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z511 u78 78),Z3683,(R Z7407 u118 118),(R Z511 u78 78)⟩,⟨Z1190,(R Z4891 u124 124),Z1190,Z1190⟩,⟨(R u43 Z1802 43),(R Z5451 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),Z6871,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨Z141,(R u113 Z2928 113),(R Z7053 u16 16),Z141⟩,⟨Z828,Z4215,Z7603,Z828⟩,⟨(R u92 Z1336 92),(R Z5077 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2028,Z5638,Z2028,Z2028⟩⟩,⟨⟨Z283,Z3353,Z7210,Z283⟩,⟨Z1022,(R Z4544 u124 124),Z7835,Z1022⟩,⟨Z1493,Z5198,Z1493,Z1493⟩,⟨Z2203,(R Z5840 u124 124),Z2203,Z2203⟩⟩,⟨⟨Z393,Z3555,(R Z7332 u16 16),Z393⟩,⟨Z1126,(R Z4796 u124 124),Z1126,Z1126⟩,⟨(R u127 Z1616 127),Z5344,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u45 Z2338 45),Z6755,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z587 u16 16),Z3756,Z7431,(R Z587 u16 16)⟩,⟨(R u56 Z1208 56),Z4937,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1853,Z5483,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z6917 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2614 113),(R Z6923 u16 16),(R u1 Z4 1)⟩,⟨(R u92 Z594 92),Z3763,Z7439,(R u92 Z594 92)⟩,⟨(R u56 Z1214 56),Z4952,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1863,(R Z5496 u124 124),Z1863,Z1863⟩⟩,⟨⟨Z160,Z2960,(R Z7060 u16 16),Z160⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4242 u124 124),(R Z7619 u118 118),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1342,(R Z5088 u78 78),Z1342,Z1342⟩,⟨Z2041,Z5657,Z2041,Z2041⟩⟩,⟨⟨(R Z294 u78 78),Z3376,Z7219,(R Z294 u78 78)⟩,⟨Z1027,Z4562,Z1027,Z1027⟩,⟨Z1500,Z5209,Z1500,Z1500⟩,⟨(R u43 Z2212 43),Z6006,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z398,Z3564,(R Z7338 u16 16),Z398⟩,⟨Z1135,Z4803,Z1135,Z1135⟩,⟨Z1627,Z5354,Z1627,Z1627⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6764 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2680 u120 120) u124 124),Z6943,(R u65 Z28 65)⟩,⟨(R u109 Z657 109),Z3858,(R Z7484 u118 118),(R u109 Z657 109)⟩,⟨Z1241,Z4979,Z1241,Z1241⟩,⟨Z1889,Z5536,Z1889,Z1889⟩⟩,⟨⟨Z182,(R u43 Z3009 43),Z7110,Z182⟩,⟨Z922,Z4351,Z7661,Z922⟩,⟨(R Z1382 u28 28),(R Z5110 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u56 Z2059 56),Z5693,(R u56 Z2059 56),(R u56 Z2059 56)⟩⟩,⟨⟨Z326,Z3418,Z7263,Z326⟩,⟨Z1064,(R Z4664 u124 124),Z1064,Z1064⟩,⟨Z1527,(R Z5244 u124 124),Z1527,Z1527⟩,⟨(R u107 Z2240 107),(R Z6258 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z449 65),Z3613,(R (R Z7366 u16 16) u118 118),(R u65 Z449 65)⟩,⟨Z1156,Z4838,Z1156,Z1156⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5392,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),Z6787,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z2797 56),Z6975,(R u1 Z45 1)⟩,⟨(R Z748 u16 16),(R Z4040 u124 124),(R Z7518 u118 118),(R Z748 u16 16)⟩,⟨Z1281,Z5015,Z1281,Z1281⟩,⟨Z1964,(R Z5578 u124 124),Z1964,Z1964⟩⟩,⟨⟨(R u65 Z225 65),(R u126 (R (R Z3209 u118 118) u125 125) 126),Z7164,(R u65 Z225 65)⟩,⟨Z959,Z4431,Z7706,Z959⟩,⟨(R u92 Z1440 92),(R Z5140 u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2086,(R Z5744 u124 124),Z2086,Z2086⟩⟩,⟨⟨Z351,Z3464,(R Z7300 u16 16),Z351⟩,⟨Z1095,Z4745,Z1095,Z1095⟩,⟨(R u126 Z1563 126),Z5279,(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u107 Z2273 107),Z6418,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z485,Z3653,(R (R Z7388 u16 16) u118 118),Z485⟩,⟨Z1178,Z4868,Z1178,Z1178⟩,⟨Z1775,Z5431,Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z6833,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u56 Z2851 56) 64),(R Z7012 u118 118),(R u1 Z100 1)⟩,⟨Z811,(R Z4152 u78 78),Z7576,Z811⟩,⟨Z1317,(R Z5063 u78 78),Z1317,Z1317⟩,⟨(R Z1995 u118 118),(R Z5614 u124 124),(R Z1995 u118 118),(R Z1995 u118 118)⟩⟩,⟨⟨Z261,Z3322,Z7190,Z261⟩,⟨Z996,Z4494,Z7782,Z996⟩,⟨Z1466,(R Z5172 u78 78),Z1466,Z1466⟩,⟨Z2175,Z5789,Z2175,Z2175⟩⟩,⟨⟨Z381,Z3521,(R Z7318 u16 16),Z381⟩,⟨Z1111,Z4774,Z1111,Z1111⟩,⟨(R u127 Z1602 127),Z5321,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2317 109),Z6725,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u107 Z542 107),Z3708,Z7415,(R u107 Z542 107)⟩,⟨Z1195,(R Z4915 u78 78),Z1195,Z1195⟩,⟨(R u107 Z1828 107),(R Z5461 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6893,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z2645 56),(R Z6927 u16 16),(R u1 Z12 1)⟩,⟨(R u92 Z603 92),Z3773,Z7455,(R u92 Z603 92)⟩,⟨(R u56 Z1219 56),Z4957,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1873,Z5511,Z1873,Z1873⟩⟩,⟨⟨Z165,(R Z2968 u62 62),(R (R Z7064 u16 16) u118 118),Z165⟩,⟨(R u113 (R u65 Z875 65) 113),Z4270,Z7635,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1346 92),(R Z5092 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2047 u111 111),Z5664,(R Z2047 u111 111),(R Z2047 u111 111)⟩⟩,⟨⟨(R Z299 u78 78),Z3385,Z7229,(R Z299 u78 78)⟩,⟨Z1031,Z4569,Z1031,Z1031⟩,⟨Z1509,Z5217,Z1509,Z1509⟩,⟨(R u43 Z2223 43),Z6118,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z402,Z3572,(R Z7344 u16 16),Z402⟩,⟨(R Z1144 u118 118),Z4813,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5360 u124 124),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6768 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u49 Z2694 49),Z6954,(R u65 Z32 65)⟩,⟨(R u109 Z664 109),Z3862,Z7493,(R u109 Z664 109)⟩,⟨(R Z1250 u120 120),(R Z4988 u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u45 Z1904 45),Z5543,(R u45 Z1904 45),(R u45 Z1904 45)⟩⟩,⟨⟨Z186,(R u127 (R u107 Z3044 107) 127),Z7120,Z186⟩,⟨Z929,Z4374,Z7673,Z929⟩,⟨Z1386,(R Z5117 u78 78),Z1386,Z1386⟩,⟨Z2064,Z5709,Z2064,Z2064⟩⟩,⟨⟨Z332,Z3436,Z7270,Z332⟩,⟨Z1070,(R Z4697 u124 124),Z1070,Z1070⟩,⟨Z1540,Z5253,Z1540,Z1540⟩,⟨(R u43 Z2244 43),(R Z6270 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z465,Z3618,(R Z7372 u16 16),Z465⟩,⟨Z1161,(R Z4846 u124 124),Z1161,Z1161⟩,⟨Z1742,(R Z5405 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z2831 127),Z6979,(R u65 Z65 65)⟩,⟨Z753,Z4080,(R Z7535 u118 118),Z753⟩,⟨Z1293,Z5024,Z1293,Z1293⟩,⟨Z1969,Z5592,Z1969,Z1969⟩⟩,⟨⟨(R u65 Z232 65),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7176 u16 16),(R u65 Z232 65)⟩,⟨Z979,Z4448,Z7713,Z979⟩,⟨(R u92 Z1445 92),(R Z5148 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2096 u120 120),Z5756,(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z356,Z3489,(R Z7304 u16 16),Z356⟩,⟨Z1099,(R Z4752 u78 78),Z1099,Z1099⟩,⟨Z1574,(R Z5289 u124 124),Z1574,Z1574⟩,⟨(R u45 Z2298 45),Z6430,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z500,Z3672,(R Z7395 u16 16),Z500⟩,⟨Z1182,(R Z4873 u124 124),Z1182,Z1182⟩,⟨Z1781,Z5443,Z1781,Z1781⟩,⟨Z2522,Z6851,Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 (R u56 Z2855 56) 64),(R Z7027 u118 118),(R u65 Z117 65)⟩,⟨Z821,(R (R Z4178 u78 78) u124 124),Z7583,Z821⟩,⟨Z1327,(R Z5067 u78 78),Z1327,Z1327⟩,⟨Z2017,(R Z5622 u124 124),Z2017,Z2017⟩⟩,⟨⟨Z267,Z3326,Z7195,Z267⟩,⟨Z1005,Z4514,(R Z7791 u118 118),Z1005⟩,⟨Z1471,(R (R Z5180 u78 78) u124 124),Z1471,Z1471⟩,⟨Z2179,Z5802,Z2179,Z2179⟩⟩,⟨⟨Z386,Z3527,(R Z7324 u16 16),Z386⟩,⟨Z1115,Z4786,Z1115,Z1115⟩,⟨(R u127 Z1608 127),Z5328,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6739,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u107 Z551 107),Z3715,Z7421,(R u107 Z551 107)⟩,⟨Z1201,Z4923,Z1201,Z1201⟩,⟨Z1838,Z5467,Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6904,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2652,Z6933,(R u65 Z20 65)⟩,⟨Z609,Z3813,Z7463,Z609⟩,⟨Z1228,Z4961,Z1228,Z1228⟩,⟨Z1879,(R Z5518 u124 124),Z1879,Z1879⟩⟩,⟨⟨Z173,(R u126 Z2978 126),Z7077,Z173⟩,⟨Z897,(R Z4302 u124 124),Z7641,Z897⟩,⟨Z1350,(R Z5096 u78 78),Z1350,Z1350⟩,⟨Z2051,(R Z5669 u124 124),Z2051,Z2051⟩⟩,⟨⟨Z309,Z3394,Z7236,Z309⟩,⟨(R u92 Z1035 92),(R Z4578 u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1517 u125 125),Z5224,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u107 Z2228 107),Z6182,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z406,Z3579,(R Z7348 u16 16),Z406⟩,⟨Z1148,Z4821,Z1148,Z1148⟩,⟨(R u92 Z1656 92),Z5373,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨Z2476,(R Z6774 u16 16),Z2476,Z2476⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2726 113),Z6962,(R u1 Z37 1)⟩,⟨(R Z693 u16 16),Z3868,Z7503,(R Z693 u16 16)⟩,⟨Z1254,(R Z4999 u124 124),Z1254,Z1254⟩,⟨(R u109 Z1930 109),(R Z5548 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩⟩,⟨⟨Z190,(R Z3076 u28 28),Z7140,Z190⟩,⟨Z933,Z4404,Z7679,Z933⟩,⟨(R u92 Z1390 92),(R (R Z5124 u78 78) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u56 Z2068 56),(R Z5714 u124 124),(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨Z336,Z3452,(R Z7283 u118 118),Z336⟩,⟨Z1077,(R Z4733 u78 78),Z1077,Z1077⟩,⟨Z1547,Z5263,Z1547,Z1547⟩,⟨(R u43 Z2248 43),Z6298,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z472,Z3633,(R Z7378 u16 16),Z472⟩,⟨Z1165,Z4854,Z1165,Z1165⟩,⟨Z1755,Z5420,Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6812,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u56 Z2842 56) 64),Z6987,(R u65 Z69 65)⟩,⟨(R Z772 u111 111),(R Z4109 u124 124),Z7559,(R Z772 u111 111)⟩,⟨Z1305,(R Z5039 u124 124),Z1305,Z1305⟩,⟨Z1982,Z5600,Z1982,Z1982⟩⟩,⟨⟨Z244,(R u64 (R u56 Z3282 56) 64),(R Z7181 u16 16),Z244⟩,⟨Z985,Z4452,Z7721,Z985⟩,⟨(R u92 Z1453 92),(R Z5152 u78 78),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R Z2101 u120 120),Z5763,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z363,Z3496,(R Z7309 u16 16),Z363⟩,⟨Z1103,(R Z4757 u78 78),Z1103,Z1103⟩,⟨Z1580,(R Z5300 u124 124),Z1580,Z1580⟩,⟨(R u45 Z2306 45),Z6461,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z508 u78 78),Z3679,Z7402,(R Z508 u78 78)⟩,⟨Z1187,(R Z4880 u124 124),Z1187,Z1187⟩,⟨(R u43 Z1792 43),Z5447,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),Z6864,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2893,(R Z7032 u118 118),(R u65 Z128 65)⟩,⟨(R Z825 u78 78),Z4212,Z7600,(R Z825 u78 78)⟩,⟨(R Z1333 u28 28),(R Z5074 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2022,Z5632,Z2022,Z2022⟩⟩,⟨⟨Z273,Z3339,Z7200,Z273⟩,⟨Z1019,Z4534,Z7821,Z1019⟩,⟨Z1489,Z5195,Z1489,Z1489⟩,⟨Z2200,(R Z5825 u124 124),Z2200,Z2200⟩⟩,⟨⟨Z390,Z3540,(R (R Z7328 u16 16) u118 118),Z390⟩,⟨Z1122,Z4792,Z1122,Z1122⟩,⟨Z1612,Z5340,Z1612,Z1612⟩,⟨(R u45 Z2333 45),Z6749,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u107 Z558 107),Z3722,Z7428,(R u107 Z558 107)⟩,⟨(R u56 Z1205 56),Z4931,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1844,Z5475,Z1844,Z1844⟩,⟨(R u49 Z2579 49),Z6910,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2676 u120 120) u124 124),Z6939,(R u65 Z24 65)⟩,⟨Z618,Z3842,(R Z7475 u118 118),Z618⟩,⟨Z1233,Z4969,Z1233,Z1233⟩,⟨Z1885,Z5526,Z1885,Z1885⟩⟩,⟨⟨Z177,(R u126 Z2991 126),Z7096,Z177⟩,⟨Z907,Z4326,Z7655,Z907⟩,⟨Z1358,(R Z5103 u78 78),Z1358,Z1358⟩,⟨(R u56 Z2055 56),(R Z5684 u124 124),(R u56 Z2055 56),(R u56 Z2055 56)⟩⟩,⟨⟨Z317,Z3403,Z7243,Z317⟩,⟨Z1046,(R Z4612 u124 124),Z1046,Z1046⟩,⟨Z1521,(R Z5232 u124 124),Z1521,Z1521⟩,⟨(R u107 Z2233 107),(R Z6245 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z437 65),Z3598,(R Z7362 u16 16),(R u65 Z437 65)⟩,⟨Z1152,Z4830,Z1152,Z1152⟩,⟨(R u92 Z1663 92),(R Z5379 u124 124),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R (R Z2484 u111 111) u128 128),Z6779,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z2750 56),Z6969,(R u1 Z41 1)⟩,⟨(R Z697 u16 16),Z4010,Z7513,(R Z697 u16 16)⟩,⟨Z1276,(R Z5009 u124 124),Z1276,Z1276⟩,⟨Z1955,Z5566,Z1955,Z1955⟩⟩,⟨⟨(R u1 Z195 1),(R (R u126 (R (R Z3205 u118 118) u125 125) 126) u128 128),Z7147,(R u1 Z195 1)⟩,⟨Z953,Z4426,Z7700,Z953⟩,⟨(R u92 Z1394 92),(R Z5132 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2079,(R Z5729 u124 124),Z2079,Z2079⟩⟩,⟨⟨Z347,Z3458,(R Z7295 u16 16),Z347⟩,⟨Z1090,Z4738,Z1090,Z1090⟩,⟨(R u126 Z1554 126),Z5270,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u43 Z2252 43),Z6382,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z478,Z3641,(R Z7383 u16 16),Z478⟩,⟨Z1172,Z4861,Z1172,Z1172⟩,⟨Z1770,Z5424,Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6823,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z2846 56),Z7004,Z88⟩,⟨(R Z776 u111 111),(R Z4130 u78 78),Z7570,(R Z776 u111 111)⟩,⟨Z1313,(R Z5057 u78 78),Z1313,Z1313⟩,⟨Z1991,Z5609,Z1991,Z1991⟩⟩,⟨⟨Z255,Z3317,(R Z7185 u16 16),Z255⟩,⟨Z990,Z4474,Z7771,Z990⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5165 u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5771 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3503,(R Z7314 u16 16),(R Z377 u16 16)⟩,⟨Z1107,(R Z4761 u78 78),Z1107,Z1107⟩,⟨Z1589,Z5315,Z1589,Z1589⟩,⟨(R u45 Z2311 45),(R Z6586 u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z512,Z3684,Z7409,Z512⟩,⟨Z1191,(R Z4895 u124 124),Z1191,Z1191⟩,⟨Z1807,Z5454,Z1807,Z1807⟩,⟨(R u49 Z2530 49),Z6872,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨Z146,(R u113 Z2934 113),(R Z7054 u16 16),Z146⟩,⟨(R Z829 u78 78),Z4216,Z7607,(R Z829 u78 78)⟩,⟨(R u92 Z1337 92),(R Z5078 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2029,(R Z5640 u124 124),Z2029,Z2029⟩⟩,⟨⟨Z285,Z3357,(R Z7211 u118 118),Z285⟩,⟨(R u92 Z1023 92),Z4554,(R Z7837 u118 118),(R u92 Z1023 92)⟩,⟨Z1494,Z5199,Z1494,Z1494⟩,⟨Z2204,(R Z5844 u124 124),Z2204,Z2204⟩⟩,⟨⟨Z394,Z3557,(R Z7334 u16 16),Z394⟩,⟨Z1127,Z4799,Z1127,Z1127⟩,⟨(R u127 Z1617 127),Z5346,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 Z2356 109),Z6756,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3758,Z7432,(R (R Z588 u16 16) u28 28)⟩,⟨Z1209,Z4943,Z1209,Z1209⟩,⟨Z1856,(R Z5485 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z6918 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2616 113),(R Z6924 u16 16),(R u1 Z5 1)⟩,⟨(R u92 Z597 92),Z3764,(R Z7440 u118 118),(R u92 Z597 92)⟩,⟨Z1215,Z4953,Z1215,Z1215⟩,⟨Z1864,(R Z5500 u124 124),Z1864,Z1864⟩⟩,⟨⟨Z161,Z2961,(R Z7061 u16 16),Z161⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4244 u124 124),(R Z7623 u118 118),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1343,(R Z5089 u78 78),Z1343,Z1343⟩,⟨(R Z2043 u111 111),Z5658,(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩,⟨⟨(R Z295 u78 78),Z3378,Z7221,(R Z295 u78 78)⟩,⟨Z1028,Z4564,Z1028,Z1028⟩,⟨Z1503,Z5210,Z1503,Z1503⟩,⟨(R u43 Z2213 43),Z6010,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z399,Z3566,(R (R Z7339 u16 16) u118 118),Z399⟩,⟨Z1138,Z4807,Z1138,Z1138⟩,⟨(R u64 Z1629 64),Z5355,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6765 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2681,Z6944,(R u65 Z29 65)⟩,⟨(R u109 Z659 109),Z3859,Z7489,(R u109 Z659 109)⟩,⟨Z1244,Z4980,Z1244,Z1244⟩,⟨Z1890,Z5537,Z1890,Z1890⟩⟩,⟨⟨Z183,(R u127 (R u107 Z3037 107) 127),Z7113,Z183⟩,⟨Z923,Z4352,Z7662,Z923⟩,⟨(R Z1383 u28 28),(R (R Z5112 u78 78) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2060,(R Z5695 u124 124),Z2060,Z2060⟩⟩,⟨⟨Z328,Z3432,Z7266,Z328⟩,⟨Z1065,Z4676,Z1065,Z1065⟩,⟨Z1531,Z5247,Z1531,Z1531⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6261 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z455,Z3614,(R Z7368 u16 16),Z455⟩,⟨Z1158,Z4839,Z1158,Z1158⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5394 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),Z6788,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z2827 127),Z6976,(R u65 Z62 65)⟩,⟨(R Z749 u16 16),Z4058,Z7520,(R Z749 u16 16)⟩,⟨Z1284,Z5016,Z1284,Z1284⟩,⟨Z1965,Z5587,Z1965,Z1965⟩⟩,⟨⟨(R u65 Z226 65),(R u127 Z3255 127),(R Z7173 u16 16),(R u65 Z226 65)⟩,⟨Z960,Z4432,Z7707,Z960⟩,⟨(R u92 Z1441 92),(R Z5142 u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2088,Z5753,Z2088,Z2088⟩⟩,⟨⟨Z352,Z3465,(R Z7301 u16 16),Z352⟩,⟨Z1096,Z4746,Z1096,Z1096⟩,⟨(R Z1566 u78 78),(R Z5282 u124 124),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u107 Z2275 107),Z6422,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z488,Z3654,(R Z7389 u16 16),Z488⟩,⟨Z1179,Z4869,Z1179,Z1179⟩,⟨Z1778,Z5433,Z1778,Z1778⟩,⟨(R u113 Z2519 113),Z6834,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u56 Z2852 56),Z7022,(R u1 Z101 1)⟩,⟨Z812,(R Z4158 u78 78),Z7579,Z812⟩,⟨Z1324,(R Z5064 u78 78),Z1324,Z1324⟩,⟨Z1996,Z5617,Z1996,Z1996⟩⟩,⟨⟨Z262,Z3323,Z7191,Z262⟩,⟨Z999,Z4496,(R Z7783 u118 118),Z999⟩,⟨Z1467,(R Z5173 u78 78),Z1467,Z1467⟩,⟨Z2176,Z5790,Z2176,Z2176⟩⟩,⟨⟨Z382,Z3522,(R Z7320 u16 16),Z382⟩,⟨Z1112,Z4778,Z1112,Z1112⟩,⟨(R u127 Z1605 127),Z5322,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2322 109),(R Z6732 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u107 Z545 107),Z3710,Z7417,(R u107 Z545 107)⟩,⟨Z1197,(R Z4916 u78 78),Z1197,Z1197⟩,⟨(R u107 Z1830 107),Z5464,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z6901 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u56 Z2646 56),(R (R Z6928 u16 16) u118 118),(R u1 Z14 1)⟩,⟨(R u92 Z605 92),Z3794,Z7456,(R u92 Z605 92)⟩,⟨(R u56 Z1220 56),Z4958,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1875,Z5513,Z1875,Z1875⟩⟩,⟨⟨Z166,Z2970,(R Z7065 u16 16),Z166⟩,⟨(R u113 (R u65 Z876 65) 113),Z4288,Z7637,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1347 92),(R Z5093 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2048 u111 111),Z5665,(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨Z300,Z3388,Z7230,Z300⟩,⟨(R u92 Z1032 92),Z4570,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1514 u125 125),(R Z5219 u124 124),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u43 Z2224 43),Z6149,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z403,Z3574,(R Z7345 u16 16),Z403⟩,⟨(R Z1145 u118 118),Z4814,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u92 Z1652 92),Z5364,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2435,(R Z6770 u16 16),Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2705,(R Z6955 u118 118),(R u65 Z34 65)⟩,⟨(R Z665 u78 78),Z3863,Z7494,(R Z665 u78 78)⟩,⟨(R Z1251 u120 120),Z4992,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z1918 109),Z5544,(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨Z187,(R u107 Z3045 107),Z7123,Z187⟩,⟨Z930,Z4378,(R Z7674 u118 118),Z930⟩,⟨(R u92 Z1387 92),(R Z5119 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u56 Z2065 56),Z5710,(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨Z333,Z3437,(R Z7274 u118 118),Z333⟩,⟨Z1071,(R Z4698 u124 124),Z1071,Z1071⟩,⟨(R Z1541 u62 62),(R Z5255 u124 124),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u43 Z2245 43),(R (R Z6278 u16 16) u118 118),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z466,Z3619,(R (R Z7373 u16 16) u118 118),Z466⟩,⟨Z1162,Z4849,Z1162,Z1162⟩,⟨Z1749,(R Z5409 u124 124),Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z6800,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z2833 127),Z6980,(R u65 Z66 65)⟩,⟨Z758,Z4082,Z7547,Z758⟩,⟨Z1301,(R Z5026 u124 124),Z1301,Z1301⟩,⟨Z1970,Z5593,Z1970,Z1970⟩⟩,⟨⟨(R u65 Z233 65),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7177 u16 16),(R u65 Z233 65)⟩,⟨Z980,Z4449,(R Z7714 u118 118),Z980⟩,⟨(R u92 Z1447 92),(R Z5149 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R Z2098 u120 120),(R Z5758 u124 124),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z357,Z3491,(R Z7305 u16 16),Z357⟩,⟨Z1100,(R Z4754 u78 78),Z1100,Z1100⟩,⟨Z1575,Z5292,Z1575,Z1575⟩,⟨(R u45 Z2299 45),(R Z6434 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z501,Z3674,Z7398,Z501⟩,⟨Z1183,Z4876,Z1183,Z1183⟩,⟨Z1782,Z5444,Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R Z6852 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 (R u56 Z2857 56) 64),Z7028,(R u65 Z125 65)⟩,⟨Z822,(R (R Z4180 u78 78) u124 124),(R Z7584 u118 118),Z822⟩,⟨(R Z1328 u28 28),(R Z5068 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2018,Z5626,Z2018,Z2018⟩⟩,⟨⟨Z268,Z3327,Z7196,Z268⟩,⟨Z1008,Z4520,(R Z7804 u118 118),Z1008⟩,⟨Z1477,(R (R Z5184 u78 78) u124 124),Z1477,Z1477⟩,⟨Z2196,(R Z5804 u124 124),Z2196,Z2196⟩⟩,⟨⟨Z387,Z3531,(R Z7325 u16 16),Z387⟩,⟨Z1116,Z4787,Z1116,Z1116⟩,⟨Z1609,Z5329,Z1609,Z1609⟩,⟨Z2329,Z6742,Z2329,Z2329⟩⟩,⟨⟨(R u107 Z554 107),Z3716,Z7423,(R u107 Z554 107)⟩,⟨Z1202,Z4925,Z1202,Z1202⟩,⟨Z1840,Z5468,Z1840,Z1840⟩,⟨Z2575,Z6905,Z2575,Z2575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2664,Z6934,(R u65 Z21 65)⟩,⟨(R u92 Z610 92),Z3817,(R Z7464 u118 118),(R u92 Z610 92)⟩,⟨Z1229,(R Z4963 u124 124),Z1229,Z1229⟩,⟨Z1880,Z5521,Z1880,Z1880⟩⟩,⟨⟨Z174,(R u126 Z2979 126),(R Z7078 u118 118),Z174⟩,⟨Z904,(R Z4304 u124 124),Z7652,Z904⟩,⟨Z1351,(R Z5097 u78 78),Z1351,Z1351⟩,⟨(R u56 Z2052 56),(R Z5677 u124 124),(R u56 Z2052 56),(R u56 Z2052 56)⟩⟩,⟨⟨Z310,Z3395,Z7239,Z310⟩,⟨Z1038,(R Z4580 u124 124),Z1038,Z1038⟩,⟨(R Z1518 u125 125),Z5225,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u107 Z2229 107),(R Z6234 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u1 Z414 1),Z3589,(R (R Z7349 u16 16) u118 118),(R u1 Z414 1)⟩,⟨Z1149,(R Z4823 u124 124),Z1149,Z1149⟩,⟨(R u92 Z1657 92),Z5375,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2479,(R (R Z6775 u16 16) u118 118),Z2479,Z2479⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2731 u118 118) u125 125),Z6963,(R u1 Z38 1)⟩,⟨(R Z694 u16 16),Z3875,Z7505,(R Z694 u16 16)⟩,⟨Z1255,Z5002,Z1255,Z1255⟩,⟨(R u109 Z1931 109),Z5553,(R u109 Z1931 109),(R u109 Z1931 109)⟩⟩,⟨⟨Z192,(R u45 Z3124 45),(R Z7141 u118 118),Z192⟩,⟨Z934,(R Z4410 u124 124),(R Z7682 u118 118),Z934⟩,⟨(R u92 Z1391 92),(R Z5127 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u56 Z2069 56),Z5719,(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨Z340,Z3454,(R Z7288 u118 118),Z340⟩,⟨Z1078,Z4734,Z1078,Z1078⟩,⟨(R u126 Z1549 126),(R Z5265 u124 124),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2249 43),Z6314,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z475,Z3635,(R (R Z7379 u16 16) u118 118),Z475⟩,⟨Z1166,(R Z4856 u124 124),Z1166,Z1166⟩,⟨Z1756,Z5421,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6818,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u56 Z2843 56),(R Z6988 u118 118),(R u65 Z70 65)⟩,⟨(R Z773 u111 111),(R Z4110 u124 124),(R Z7562 u118 118),(R Z773 u111 111)⟩,⟨Z1306,Z5042,Z1306,Z1306⟩,⟨Z1984,Z5603,Z1984,Z1984⟩⟩,⟨⟨Z247,(R u64 Z3283 64),(R Z7182 u16 16),Z247⟩,⟨Z986,(R Z4458 u124 124),(R Z7723 u118 118),Z986⟩,⟨(R u92 Z1456 92),(R (R Z5154 u78 78) u124 124),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5765 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z365,Z3498,(R Z7311 u16 16),Z365⟩,⟨Z1104,(R Z4758 u78 78),Z1104,Z1104⟩,⟨Z1583,(R Z5304 u124 124),Z1583,Z1583⟩,⟨(R u45 Z2308 45),Z6463,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z509,Z3680,Z7405,Z509⟩,⟨Z1188,(R Z4886 u124 124),Z1188,Z1188⟩,⟨(R u43 Z1793 43),Z5448,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2527 49),Z6869,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2902 49),(R Z7037 u16 16),(R u65 Z130 65)⟩,⟨(R Z826 u78 78),Z4213,(R Z7601 u118 118),(R Z826 u78 78)⟩,⟨(R u92 Z1334 92),(R Z5075 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2025,Z5633,Z2025,Z2025⟩⟩,⟨⟨Z276,Z3351,Z7203,Z276⟩,⟨(R u92 Z1020 92),Z4536,(R Z7828 u118 118),(R u92 Z1020 92)⟩,⟨Z1490,Z5196,Z1490,Z1490⟩,⟨Z2201,(R Z5829 u124 124),Z2201,Z2201⟩⟩,⟨⟨Z391,Z3545,(R Z7329 u16 16),Z391⟩,⟨Z1123,Z4793,Z1123,Z1123⟩,⟨(R u127 Z1613 127),Z5341,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u45 Z2334 45),Z6750,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z565,Z3724,Z7429,Z565⟩,⟨Z1206,Z4932,Z1206,Z1206⟩,⟨Z1847,(R Z5478 u124 124),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z6912,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2677 u120 120),Z6940,(R u65 Z25 65)⟩,⟨(R u45 Z622 45),Z3847,Z7477,(R u45 Z622 45)⟩,⟨Z1235,Z4973,Z1235,Z1235⟩,⟨Z1886,Z5527,Z1886,Z1886⟩⟩,⟨⟨Z178,Z2992,Z7098,Z178⟩,⟨Z908,Z4338,(R Z7656 u118 118),Z908⟩,⟨Z1360,(R Z5104 u78 78),Z1360,Z1360⟩,⟨Z2056,Z5687,Z2056,Z2056⟩⟩,⟨⟨Z318,Z3410,(R Z7244 u118 118),Z318⟩,⟨Z1051,Z4632,Z1051,Z1051⟩,⟨Z1522,Z5237,Z1522,Z1522⟩,⟨(R u107 Z2234 107),(R Z6246 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z440 65),Z3601,(R Z7363 u16 16),(R u65 Z440 65)⟩,⟨Z1153,Z4832,Z1153,Z1153⟩,⟨(R u92 Z1668 92),Z5384,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R (R Z2485 u111 111) u128 128),Z6780,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2759 u62 62),Z6971,(R u1 Z42 1)⟩,⟨Z724,Z4012,Z7514,Z724⟩,⟨Z1278,Z5012,Z1278,Z1278⟩,⟨Z1956,(R Z5569 u124 124),Z1956,Z1956⟩⟩,⟨⟨(R u1 Z200 1),(R (R u126 (R (R Z3206 u118 118) u125 125) 126) u128 128),Z7149,(R u1 Z200 1)⟩,⟨Z954,Z4428,(R Z7701 u118 118),Z954⟩,⟨(R u92 Z1395 92),(R Z5133 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2080,Z5732,Z2080,Z2080⟩⟩,⟨⟨Z348,Z3460,(R Z7296 u16 16),Z348⟩,⟨Z1091,Z4739,Z1091,Z1091⟩,⟨Z1556,Z5271,Z1556,Z1556⟩,⟨(R u107 Z2269 107),Z6402,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z480,Z3642,(R (R Z7384 u16 16) u118 118),Z480⟩,⟨Z1175,Z4862,Z1175,Z1175⟩,⟨Z1771,Z5425,Z1771,Z1771⟩,⟨(R u113 Z2515 113),Z6824,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u56 Z2847 56),(R Z7005 u118 118),(R u1 Z89 1)⟩,⟨Z808,(R Z4134 u78 78),Z7571,Z808⟩,⟨Z1314,(R Z5059 u78 78),Z1314,Z1314⟩,⟨(R Z1992 u118 118),Z5610,(R Z1992 u118 118),(R Z1992 u118 118)⟩⟩,⟨⟨Z256,Z3318,(R Z7186 u16 16),Z256⟩,⟨Z992,Z4476,(R Z7772 u118 118),Z992⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z5166 u78 78),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5774,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3505,(R Z7315 u16 16),(R Z378 u16 16)⟩,⟨Z1108,(R Z4763 u78 78),Z1108,Z1108⟩,⟨(R Z1594 u63 63),Z5316,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 Z2312 45),Z6654,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u43 Z519 43),Z3686,Z7411,(R u43 Z519 43)⟩,⟨Z1192,(R Z4905 u78 78),Z1192,Z1192⟩,⟨(R u107 Z1815 107),Z5456,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R Z6879 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨Z152,(R Z2942 u125 125),(R Z7055 u16 16),Z152⟩,⟨Z830,Z4228,(R Z7608 u118 118),Z830⟩,⟨Z1338,(R Z5079 u78 78),Z1338,Z1338⟩,⟨Z2032,(R Z5644 u124 124),Z2032,Z2032⟩⟩,⟨⟨Z286,Z3359,Z7213,Z286⟩,⟨(R u92 Z1024 92),Z4556,(R Z7838 u118 118),(R u92 Z1024 92)⟩,⟨Z1495,Z5203,Z1495,Z1495⟩,⟨Z2205,(R Z5854 u124 124),Z2205,Z2205⟩⟩,⟨⟨Z395,Z3559,(R Z7335 u16 16),Z395⟩,⟨Z1129,Z4800,Z1129,Z1129⟩,⟨(R u127 Z1618 127),Z5347,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u109 Z2357 109),Z6758,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z589 u28 28),Z3759,Z7435,(R Z589 u28 28)⟩,⟨(R u56 Z1210 56),Z4946,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1858,Z5488,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z6919 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u113 Z2617 113),(R Z6925 u16 16),(R u1 Z7 1)⟩,⟨(R u92 Z599 92),Z3765,Z7442,(R u92 Z599 92)⟩,⟨(R u56 Z1216 56),Z4954,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1866,Z5509,Z1866,Z1866⟩⟩,⟨⟨Z162,Z2962,(R Z7062 u16 16),Z162⟩,⟨(R u113 (R u65 Z866 65) 113),Z4258,(R Z7628 u118 118),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1344 92),(R Z5090 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2044 u111 111),(R Z5660 u124 124),(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩,⟨⟨(R Z297 u78 78),Z3380,(R Z7223 u118 118),(R Z297 u78 78)⟩,⟨(R u92 Z1029 92),Z4566,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1504,Z5212,Z1504,Z1504⟩,⟨(R u43 Z2214 43),(R Z6038 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z400,Z3569,(R Z7340 u16 16),Z400⟩,⟨Z1142,Z4808,Z1142,Z1142⟩,⟨(R u64 Z1634 64),Z5357,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u49 Z2682 49),Z6947,(R u65 Z30 65)⟩,⟨(R u109 Z660 109),Z3860,Z7490,(R u109 Z660 109)⟩,⟨Z1248,Z4981,Z1248,Z1248⟩,⟨(R u45 Z1892 45),(R Z5539 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩,⟨⟨Z184,(R u107 Z3041 107),(R Z7114 u118 118),Z184⟩,⟨Z924,(R Z4358 u124 124),(R Z7663 u118 118),Z924⟩,⟨(R Z1384 u28 28),(R Z5115 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u56 Z2061 56),(R Z5699 u124 124),(R u56 Z2061 56),(R u56 Z2061 56)⟩⟩,⟨⟨Z330,Z3433,Z7267,Z330⟩,⟨Z1067,(R Z4682 u124 124),Z1067,Z1067⟩,⟨Z1533,Z5248,Z1533,Z1533⟩,⟨Z2242,(R Z6263 u16 16),Z2242,Z2242⟩⟩,⟨⟨Z459,Z3615,(R Z7370 u16 16),Z459⟩,⟨Z1159,Z4841,Z1159,Z1159⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5397,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),Z6794,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z2828 127),Z6977,(R u65 Z63 65)⟩,⟨Z750,Z4062,Z7531,Z750⟩,⟨Z1286,(R Z5018 u124 124),Z1286,Z1286⟩,⟨Z1966,Z5588,Z1966,Z1966⟩⟩,⟨⟨(R u65 Z227 65),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7174 u16 16),(R u65 Z227 65)⟩,⟨Z962,Z4440,(R Z7708 u118 118),Z962⟩,⟨(R u92 Z1442 92),(R Z5143 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2090,Z5754,Z2090,Z2090⟩⟩,⟨⟨Z353,Z3467,(R Z7302 u16 16),Z353⟩,⟨Z1097,(R Z4748 u124 124),Z1097,Z1097⟩,⟨Z1572,Z5286,Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z6426,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z489,Z3656,(R (R Z7392 u16 16) u118 118),Z489⟩,⟨Z1180,Z4870,Z1180,Z1180⟩,⟨Z1779,Z5438,Z1779,Z1779⟩,⟨(R u113 Z2520 113),(R Z6835 u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u56 Z2853 56),(R Z7023 u118 118),(R u1 Z104 1)⟩,⟨Z813,(R Z4170 u78 78),Z7580,Z813⟩,⟨Z1325,(R Z5065 u78 78),Z1325,Z1325⟩,⟨Z2003,Z5619,Z2003,Z2003⟩⟩,⟨⟨Z263,Z3324,Z7193,Z263⟩,⟨Z1001,(R Z4502 u124 124),(R Z7787 u118 118),Z1001⟩,⟨Z1468,(R (R Z5175 u78 78) u124 124),Z1468,Z1468⟩,⟨Z2177,Z5791,Z2177,Z2177⟩⟩,⟨⟨Z383,Z3524,(R Z7321 u16 16),Z383⟩,⟨Z1113,(R Z4781 u124 124),Z1113,Z1113⟩,⟨Z1606,(R Z5324 u124 124),Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z6733,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u107 Z547 107),Z3712,Z7418,(R u107 Z547 107)⟩,⟨Z1198,(R (R Z4918 u78 78) u124 124),Z1198,Z1198⟩,⟨Z1833,Z5465,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6902,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z2647 56),(R Z6930 u16 16),(R u1 Z18 1)⟩,⟨(R u92 Z607 92),Z3803,(R Z7457 u118 118),(R u92 Z607 92)⟩,⟨(R u56 Z1221 56),Z4959,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1876,Z5515,Z1876,Z1876⟩⟩,⟨⟨Z167,(R Z2971 u62 62),(R Z7066 u16 16),Z167⟩,⟨Z883,Z4294,Z7638,Z883⟩,⟨(R u92 Z1348 92),(R Z5094 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2049,Z5666,Z2049,Z2049⟩⟩,⟨⟨Z304,Z3392,Z7232,Z304⟩,⟨(R u92 Z1033 92),Z4571,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1515 u125 125),Z5222,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u43 Z2225 43),Z6150,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z404,Z3575,(R Z7346 u16 16),Z404⟩,⟨(R Z1146 u118 118),Z4816,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1653,Z5368,Z1653,Z1653⟩,⟨(R u64 Z2452 64),(R Z6771 u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2719 113),Z6959,Z35⟩,⟨Z688,Z3864,(R Z7497 u118 118),Z688⟩,⟨(R Z1252 u120 120),Z4996,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 Z1924 109),Z5545,(R u109 Z1924 109),(R u109 Z1924 109)⟩⟩,⟨⟨Z188,(R u64 Z3053 64),(R Z7124 u118 118),Z188⟩,⟨Z931,Z4396,Z7676,Z931⟩,⟨(R u92 Z1388 92),(R Z5120 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u56 Z2066 56),Z5711,(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨Z334,Z3439,(R Z7279 u118 118),Z334⟩,⟨Z1072,(R Z4699 u124 124),Z1072,Z1072⟩,⟨(R Z1544 u62 62),Z5258,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u43 Z2246 43),(R Z6282 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z470,Z3620,(R Z7374 u16 16),Z470⟩,⟨Z1163,Z4851,Z1163,Z1163⟩,⟨Z1753,Z5418,Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z6801,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2836 u120 120),Z6983,(R u65 Z67 65)⟩,⟨Z764,Z4084,Z7552,Z764⟩,⟨Z1302,(R Z5033 u124 124),Z1302,Z1302⟩,⟨Z1973,(R Z5595 u124 124),Z1973,Z1973⟩⟩,⟨⟨(R u65 Z237 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7179 u16 16),(R u65 Z237 65)⟩,⟨Z983,Z4450,Z7718,Z983⟩,⟨(R u92 Z1450 92),(R Z5150 u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R Z2099 u120 120),Z5761,(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z359,Z3493,(R Z7307 u16 16),Z359⟩,⟨Z1101,(R Z4755 u78 78),Z1101,Z1101⟩,⟨Z1577,(R Z5295 u124 124),Z1577,Z1577⟩,⟨(R u45 Z2300 45),Z6438,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z506 u78 78),Z3675,Z7399,(R Z506 u78 78)⟩,⟨Z1184,Z4877,Z1184,Z1184⟩,⟨Z1784,Z5445,Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z6857,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u56 Z2858 56) 64),Z7029,(R u65 Z126 65)⟩,⟨Z823,Z4194,Z7597,Z823⟩,⟨(R Z1329 u28 28),(R (R Z5070 u78 78) u124 124),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2020,Z5627,Z2020,Z2020⟩⟩,⟨⟨Z270,Z3328,Z7197,Z270⟩,⟨Z1016,Z4528,(R Z7808 u118 118),Z1016⟩,⟨Z1487,Z5193,Z1487,Z1487⟩,⟨Z2197,(R Z5808 u124 124),Z2197,Z2197⟩⟩,⟨⟨Z388,Z3533,(R Z7326 u16 16),Z388⟩,⟨Z1119,Z4788,Z1119,Z1119⟩,⟨Z1610,Z5335,Z1610,Z1610⟩,⟨(R u45 Z2330 45),Z6743,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u107 Z556 107),Z3719,Z7425,(R u107 Z556 107)⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨Z1841,(R Z5470 u124 124),Z1841,Z1841⟩,⟨(R u49 Z2576 49),Z6906,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2670,Z6935,(R u65 Z22 65)⟩,⟨(R u92 Z611 92),Z3823,Z7466,(R u92 Z611 92)⟩,⟨Z1230,Z4967,Z1230,Z1230⟩,⟨Z1882,Z5522,Z1882,Z1882⟩⟩,⟨⟨Z175,(R u126 Z2989 126),Z7086,Z175⟩,⟨Z905,Z4314,Z7653,Z905⟩,⟨Z1352,(R (R Z5099 u78 78) u124 124),Z1352,Z1352⟩,⟨Z2053,Z5681,Z2053,Z2053⟩⟩,⟨⟨Z314,Z3399,Z7240,Z314⟩,⟨Z1042,Z4592,Z1042,Z1042⟩,⟨Z1519,Z5229,Z1519,Z1519⟩,⟨(R u107 Z2230 107),(R Z6238 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z429,Z3591,(R Z7350 u16 16),Z429⟩,⟨Z1150,Z4827,Z1150,Z1150⟩,⟨Z1659,Z5376,Z1659,Z1659⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6776 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z2737 56),Z6965,(R u1 Z39 1)⟩,⟨(R Z695 u16 16),Z3881,Z7507,(R Z695 u16 16)⟩,⟨Z1258,Z5006,Z1258,Z1258⟩,⟨Z1939,Z5560,Z1939,Z1939⟩⟩,⟨⟨Z193,(R u45 Z3125 45),Z7142,Z193⟩,⟨Z936,(R Z4412 u124 124),(R Z7683 u118 118),Z936⟩,⟨(R u92 Z1392 92),(R Z5128 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2076,Z5726,Z2076,Z2076⟩⟩,⟨⟨Z343,Z3455,(R Z7293 u16 16),Z343⟩,⟨Z1083,Z4736,Z1083,Z1083⟩,⟨Z1550,Z5268,Z1550,Z1550⟩,⟨(R u43 Z2250 43),(R Z6334 u118 118),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z476,Z3637,(R Z7380 u16 16),Z476⟩,⟨Z1167,Z4859,Z1167,Z1167⟩,⟨Z1768,Z5422,Z1768,Z1768⟩,⟨(R u113 Z2512 113),Z6820,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u56 Z2844 56),Z7001,(R u65 Z71 65)⟩,⟨(R Z774 u111 111),(R Z4111 u124 124),Z7567,(R Z774 u111 111)⟩,⟨Z1307,(R Z5044 u124 124),Z1307,Z1307⟩,⟨Z1987,(R Z5605 u124 124),Z1987,Z1987⟩⟩,⟨⟨Z249,(R u64 (R u56 Z3284 56) 64),(R Z7183 u16 16),Z249⟩,⟨Z988,(R Z4460 u124 124),(R Z7728 u118 118),Z988⟩,⟨(R u92 Z1460 92),(R Z5159 u78 78),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5768,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z369,Z3500,(R Z7312 u16 16),Z369⟩,⟨Z1105,(R Z4759 u78 78),Z1105,Z1105⟩,⟨Z1584,Z5313,Z1584,Z1584⟩,⟨(R u45 Z2309 45),Z6474,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z510 u78 78),Z3682,Z7406,(R Z510 u78 78)⟩,⟨Z1189,Z4889,Z1189,Z1189⟩,⟨(R u43 Z1801 43),Z5449,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),(R Z6870 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨Z139,(R u113 Z2921 113),Z7041,Z139⟩,⟨(R Z827 u78 78),Z4214,Z7602,(R Z827 u78 78)⟩,⟨(R u92 Z1335 92),(R Z5076 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2026,(R Z5635 u124 124),Z2026,Z2026⟩⟩,⟨⟨Z277,Z3352,Z7204,Z277⟩,⟨Z1021,(R Z4542 u124 124),(R Z7833 u118 118),Z1021⟩,⟨Z1491,Z5197,Z1491,Z1491⟩,⟨Z2202,Z5838,Z2202,Z2202⟩⟩,⟨⟨Z392,Z3553,(R Z7330 u16 16),Z392⟩,⟨Z1124,Z4794,Z1124,Z1124⟩,⟨(R u127 Z1614 127),Z5343,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2336 45),Z6753,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3737,(R Z7430 u118 118),(R (R Z586 u16 16) u28 28)⟩,⟨Z1207,(R Z4934 u124 124),Z1207,Z1207⟩,⟨Z1850,Z5482,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z6913 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2678 u124 124),Z6941,(R u65 Z26 65)⟩,⟨(R u45 Z628 45),Z3848,(R Z7479 u118 118),(R u45 Z628 45)⟩,⟨Z1238,Z4974,Z1238,Z1238⟩,⟨Z1887,(R Z5529 u124 124),Z1887,Z1887⟩⟩,⟨⟨Z179,(R Z2996 u124 124),Z7099,Z179⟩,⟨Z920,Z4349,Z7657,Z920⟩,⟨Z1371,(R Z5105 u78 78),Z1371,Z1371⟩,⟨(R u56 Z2057 56),Z5688,(R u56 Z2057 56),(R u56 Z2057 56)⟩⟩,⟨⟨Z320,Z3412,Z7246,Z320⟩,⟨Z1056,(R Z4640 u124 124),Z1056,Z1056⟩,⟨Z1524,Z5241,Z1524,Z1524⟩,⟨(R u107 Z2238 107),(R Z6247 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z443 65),Z3602,(R Z7364 u16 16),(R u65 Z443 65)⟩,⟨Z1154,Z4833,Z1154,Z1154⟩,⟨(R Z1675 u128 128),Z5385,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R (R Z2486 u111 111) u128 128),Z6781,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2787,Z6973,(R u1 Z43 1)⟩,⟨(R Z746 u16 16),Z4032,Z7516,(R Z746 u16 16)⟩,⟨Z1279,Z5013,Z1279,Z1279⟩,⟨Z1959,Z5572,Z1959,Z1959⟩⟩,⟨⟨(R u1 Z206 1),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7159 u118 118),(R u1 Z206 1)⟩,⟨Z957,Z4429,Z7703,Z957⟩,⟨Z1397,(R (R Z5135 u78 78) u124 124),Z1397,Z1397⟩,⟨Z2082,Z5738,Z2082,Z2082⟩⟩,⟨⟨Z349,Z3462,(R Z7298 u16 16),Z349⟩,⟨Z1093,Z4740,Z1093,Z1093⟩,⟨(R u126 Z1558 126),Z5272,(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u107 Z2270 107),Z6406,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z483,Z3651,(R Z7385 u16 16),Z483⟩,⟨Z1176,Z4863,Z1176,Z1176⟩,⟨Z1772,Z5426,Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R Z6825 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u56 Z2848 56) 64),Z7007,(R u1 Z91 1)⟩,⟨Z809,(R Z4148 u78 78),Z7573,Z809⟩,⟨Z1315,(R Z5060 u78 78),Z1315,Z1315⟩,⟨(R Z1993 u118 118),Z5611,(R Z1993 u118 118),(R Z1993 u118 118)⟩⟩,⟨⟨Z257,Z3319,Z7188,Z257⟩,⟨Z993,Z4488,Z7777,Z993⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z5167 u78 78),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5776 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3517,(R (R Z7316 u16 16) u118 118),(R Z379 u16 16)⟩,⟨Z1109,(R (R Z4765 u78 78) u124 124),Z1109,Z1109⟩,⟨Z1600,Z5317,Z1600,Z1600⟩,⟨(R u109 Z2314 109),(R Z6715 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u43 Z522 43),Z3688,Z7412,(R u43 Z522 43)⟩,⟨Z1193,(R Z4906 u78 78),Z1193,Z1193⟩,⟨(R u107 Z1818 107),Z5458,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R Z6885 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨Z158,Z2946,(R Z7056 u16 16),Z158⟩,⟨(R u49 (R u1 Z840 1) 49),Z4232,(R Z7614 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1340,(R Z5083 u78 78),Z1340,Z1340⟩,⟨Z2034,Z5653,Z2034,Z2034⟩⟩,⟨⟨Z289,Z3372,Z7215,Z289⟩,⟨Z1025,Z4558,(R Z7843 u118 118),Z1025⟩,⟨Z1497,(R Z5205 u124 124),Z1497,Z1497⟩,⟨Z2206,(R Z5966 u16 16),Z2206,Z2206⟩⟩,⟨⟨Z396,Z3560,(R Z7336 u16 16),Z396⟩,⟨Z1132,Z4801,Z1132,Z1132⟩,⟨Z1619,(R Z5349 u124 124),Z1619,Z1619⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6759,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3760,Z7436,(R (R Z590 u16 16) u28 28)⟩,⟨(R u56 Z1211 56),Z4947,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1860,(R Z5491 u124 124),Z1860,Z1860⟩,⟨(R u113 Z2612 113),(R Z6920 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38014 ok38014)
