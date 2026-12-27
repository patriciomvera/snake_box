import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s40536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113643749955258445145505848) (lf 134148203708464) (lf 57349)) (node (lf 4228112399) (lf 11275624488) (lf 4228112399) (lf 4228112399)) (node (lf 105015642742935) (lf 9150449844055423057960) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 7674701293364533772296) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 1071964470836232252) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 109960827043856) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356244527) (lf 950352989259120652) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810645) (lf 9445777877827245113356) (lf 1810645) (lf 1810645))) (node (node (lf 81605370723245044590043146) (lf 3178801) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 130303739125925) (lf 7600959361861928157208) (lf 130303739125925) (lf 130303739125925)) (node (lf 1581246) (lf 950363986388828202) (lf 1581246) (lf 1581246)) (node (lf 16577847527) (lf 129752304582676) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 63225878470707) (lf 113262180548666) (lf 63225878470707) (lf 63225878470707)) (node (lf 8560262138234951729288) (lf 129757943062632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944113) (lf 9002947946860493013028) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 1335435) (lf 1007675) (lf 130857722298416) (lf 1335435)) (node (lf 319523) (lf 13422362659) (lf 319523) (lf 319523)) (node (lf 66524279136297) (lf 7084360467899201519662) (lf 66524279136297) (lf 66524279136297)) (node (lf 974871) (lf 6272631652368769122316) (lf 974871) (lf 974871))) (node (node (lf 92919001391241) (lf 3457291) (lf 8560172060188781084734) (lf 92919001391241)) (node (lf 31339370061833) (lf 7084360451406527102992) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216672815) (lf 116008006680590) (lf 69823216672815) (lf 69823216672815)) (node (lf 876647) (lf 7010510423617259749390) (lf 876647) (lf 876647))) (node (node (lf 113811198697607) (lf 3211577) (lf 113811198697607) (lf 113811198697607)) (node (lf 61026184060967) (lf 139648580960286) (lf 61026184060967) (lf 61026184060967)) (node (lf 97926681115941660810297348) (lf 130856044576816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608430249) (lf 9445831925420820168724) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954846693886673028) (lf 3441009) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929061901273685835922) (lf 136353669906516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1695823) (lf 639585917903945736) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 936839987327336486) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 10000343173) (lf 115457138711704186634747998) (lf 104457765879864) (lf 10000343173)) (node (lf 99517145063557) (lf 819750800632234030) (lf 99517145063557) (lf 99517145063557)) (node (lf 94300641436780481642561560) (lf 9371783759039157452854) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120901705) (lf 76969572433932) (lf 8120901705) (lf 8120901705))) (node (node (lf 9597722763) (lf 3424537) (lf 1153051260938616912) (lf 9597722763)) (node (lf 32438747504683) (lf 105563317338136) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200686117023) (lf 129756533260308) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 9002812826777043746830) (lf 1925315) (lf 1925315))) (node (node (lf 3288473615) (lf 3440961) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904783) (lf 105564659515436) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893181639) (lf 15838371896) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 882795691481890852) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3375485) (lf 10671546503) (lf 10671546503)) (node (lf 64325255864357) (lf 7084387480700872769566) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071971074416623758) (lf 747672308692598792) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 136905641205941) (lf 1044928579018031146) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 10134560903) (lf 8658083961) (lf 1098992666072973368) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 954873085252239432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1126004372998078618) (lf 950337595827666952) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 679963) (lf 129751767810060) (lf 679963) (lf 679963))) (node (node (lf 774698310208405636) (lf 3326245) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633913991695816810658) (lf 7822194189957278826520) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9371806279240076607646) (lf 950352991003951142) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16443613413) (lf 1099008060980887566) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724123619464) (lf 3457357) (lf 79724123619464) (lf 79724123619464)) (node (lf 3288719401) (lf 102266661453876) (lf 3288719401) (lf 3288719401)) (node (lf 99135754527527676485861384) (lf 140746078969916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523735119) (lf 1098968476816965668) (lf 8523735119) (lf 8523735119))) (node (node (lf 972861642219094152) (lf 9664225296) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134152566636692) (lf 7600842277067709333544) (lf 134152566636692) (lf 134152566636692)) (node (lf 114912791167120) (lf 7674647250169005228040) (lf 114912791167120) (lf 114912791167120)) (node (lf 16712130743) (lf 129754317865008) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 155659) (lf 141303956283625) (lf 129755123269680) (lf 155659)) (node (lf 104464276209814) (lf 11677319203) (lf 104464276209814) (lf 104464276209814)) (node (lf 1107989974220161174) (lf 9371873823335123632168) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8117540287063797563540) (lf 1062963870396186632) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 84122371432583) (lf 3260675) (lf 1071971067906097212) (lf 84122371432583)) (node (lf 31339370061863) (lf 139647641436176) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356211743) (lf 116007872462860) (lf 35738356211743) (lf 35738356211743)) (node (lf 17248788689) (lf 9003083041655174840332) (lf 17248788689) (lf 17248788689))) (node (node (lf 113809185431691) (lf 3162419) (lf 113809185431691) (lf 113809185431691)) (node (lf 129753983303844) (lf 9372062965723380514840) (lf 129753983303844) (lf 129753983303844)) (node (lf 17181450430) (lf 129756533440554) (lf 17181450430) (lf 17181450430)) (node (lf 15503777959) (lf 9445534687845413175316) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182836929063844724740) (lf 3318163) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 92487031319405306755432466) (lf 109964048269376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 647243) (lf 134156258009204) (lf 647243) (lf 647243)) (node (lf 8657903665) (lf 1099008062457282596) (lf 8657903665) (lf 8657903665)))) (node (node (node (lf 7158066364012550996100) (lf 17114816699) (lf 855781789896474674) (lf 7158066364012550996100)) (node (lf 1368227) (lf 13826023502) (lf 1368227) (lf 1368227)) (node (lf 66524816023605) (lf 7822284274044454305838) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023641) (lf 1062939681408450572) (lf 2023641) (lf 2023641))) (node (node (lf 6198790635083801870468) (lf 3260685) (lf 1071986466437840958) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 7084387473004291375120) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96114251527134608856891438) (lf 1071972719321268238) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 942147) (lf 801718802353356814) (lf 942147) (lf 942147))) (node (node (lf 7600842263877932630150) (lf 3391803) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770743847) (lf 100066832859176) (lf 34637770743847) (lf 34637770743847)) (node (lf 1026937276696404162) (lf 116010422599730) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835670185) (lf 7674593222366639472676) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954862087250813060) (lf 3228021) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638579221) (lf 6715371534432717832222) (lf 31339638579221) (lf 31339638579221)) (node (lf 100948774286038799349235726) (lf 666607515668217864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 1153012772662345766) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074117765) (lf 115457101795695841518534718) (lf 15838183480) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 1116988376039227438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064487979) (lf 9150539923744552026166) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 129751767711756) (lf 14564368585) (lf 14564368585))) (node (node (lf 10403045515) (lf 3440927) (lf 9445831971600308535400) (lf 10403045515)) (node (lf 90068884478223274941366282) (lf 136349643374616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 105015911243935) (lf 950350791846445092) (lf 105015911243935) (lf 105015911243935)) (node (lf 1597603) (lf 1098956382189060110) (lf 1597603) (lf 1597603))) (node (node (lf 26939175837705) (lf 3195205) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 136350985551916) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893165191) (lf 140751649374264) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 1071946878650023972) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (node (lf 64325524299797) (lf 7822284265248361283614) (lf 64325524299797) (lf 64325524299797)) (node (lf 663631) (lf 765686706665242632) (lf 663631) (lf 663631)) (node (lf 1117027414004498612) (lf 936842186350624810) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 11208351879) (lf 70927023808577) (lf 1153049056546455608) (lf 11208351879)) (node (lf 100616656707719) (lf 1144030866671910996) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222026805) (lf 116007603929096) (lf 35738222026805) (lf 35738222026805)) (node (lf 12765696389844098957338) (lf 7674701295563557027852) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 94567463469188) (lf 3260711) (lf 94567463469188) (lf 94567463469188)) (node (lf 1417261) (lf 9371729699350954491928) (lf 1417261) (lf 1417261)) (node (lf 4362592317) (lf 116009617293350) (lf 4362592317) (lf 4362592317)) (node (lf 16443547813) (lf 738671705970737172) (lf 16443547813) (lf 16443547813))) (node (node (lf 114358941237384) (lf 3440975) (lf 114358941237384) (lf 114358941237384)) (node (lf 26941055115281) (lf 116560312827956) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912455614601) (lf 1044951124778221630) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773485263) (lf 1044925280483246116) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3959676955) (lf 878307490117713936) (lf 3959676955) (lf 3959676955)) (node (lf 34638441930791) (lf 7822230227550390878248) (lf 34638441930791) (lf 34638441930791)) (node (lf 679955) (lf 936823494652919816) (lf 679955) (lf 679955)) (node (lf 17114783927) (lf 114354578456624) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1204357) (lf 1153058410315284696) (lf 1071964470836232240) (lf 1204357)) (node (lf 2080579601) (lf 12215148598) (lf 2080579601) (lf 2080579601)) (node (lf 35737953558581) (lf 6863008545114027376684) (lf 35737953558581) (lf 35737953558581)) (node (lf 729171) (lf 1153051256106778632) (lf 729171) (lf 729171))) (node (node (lf 110511187370119) (lf 3350935) (lf 1071984262045827132) (lf 110511187370119)) (node (lf 57728185999399) (lf 6715371526736136437776) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823350956063) (lf 1098994316951322636) (lf 69823350956063) (lf 69823350956063)) (node (lf 17181671640) (lf 666610814203101198) (lf 17181671640) (lf 17181671640))) (node (node (lf 96217938927759) (lf 3309875) (lf 96217938927759) (lf 96217938927759)) (node (lf 129753983254668) (lf 98966650126366) (lf 129753983254668) (lf 129753983254668)) (node (lf 1614019) (lf 116010422517808) (lf 1614019) (lf 1614019)) (node (lf 7047258185) (lf 1153002877057695764) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516071190675) (lf 3260771) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816485367955) (lf 139650862661696) (lf 102816485367955) (lf 102816485367955)) (node (lf 13893197963) (lf 630578718380752904) (lf 13893197963) (lf 13893197963)) (node (lf 1657395038999347248) (lf 91263223595046) (lf 1657395038999347248) (lf 1657395038999347248)))) (node (node (node (lf 4630585349) (lf 8255348797) (lf 855781789896507442) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 16644595832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35737953443865) (lf 7600923348458071916596) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728663) (lf 7010510422517748121612) (lf 1728663) (lf 1728663))) (node (node (lf 7379454317793767399558) (lf 3244303) (lf 1062977068562448452) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 9150539902853831098384) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691405487) (lf 116008409235476) (lf 106115691405487) (lf 106115691405487)) (node (lf 1990885) (lf 882783596853985294) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3244349) (lf 1187857) (lf 1187857)) (node (lf 61026049810447) (lf 113260972589096) (lf 61026049810447) (lf 61026049810447)) (node (lf 1026937276495052932) (lf 129756533506098) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117020816129196200) (lf 765702099828031524) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3691241495) (lf 3408249) (lf 3691241495) (lf 3691241495)) (node (lf 64325524299827) (lf 9371702681051725103134) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858267791) (lf 6272631650169745866760) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305913909) (lf 8560226090190170095654) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13221798021) (lf 141304358887615) (lf 936853181466918968) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 1144021519950659638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911276715) (lf 9150449853951027707962) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040025) (lf 1044912086343680012) (lf 2040025) (lf 2040025))) (node (node (lf 13624500363) (lf 3244321) (lf 13624500363) (lf 13624500363)) (node (lf 96218878664843) (lf 9150296712871999160344) (lf 96218878664843) (lf 96218878664843)) (node (lf 140200551833775) (lf 116009483042852) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047258149) (lf 1071934784022216718) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398541) (lf 3211591) (lf 44533509398541) (lf 44533509398541)) (node (lf 1071961176664260774) (lf 102266258800686) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 57729796874309) (lf 114354779979836) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233580) (lf 8781451909986754379812) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3825410057) (lf 3383707) (lf 3825410057) (lf 3825410057)) (node (lf 134702322573477) (lf 6420241649148895789096) (lf 134702322573477) (lf 134702322573477)) (node (lf 663625) (lf 74770549178376) (lf 663625) (lf 663625)) (node (lf 1117027413064843444) (lf 7674728333653995716650) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 7305658333200028598407) (lf 1056833) (lf 1153055653616320568) (lf 7305658333200028598407)) (node (lf 127005338427527) (lf 86871082516496) (lf 127005338427527) (lf 127005338427527)) (node (lf 4094124077) (lf 950363984107126792) (lf 4094124077) (lf 4094124077)) (node (lf 1810587) (lf 1062957273594757132) (lf 1810587) (lf 1810587))) (node (node (lf 43432789811215) (lf 3162411) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538124898341) (lf 7084369463003828371480) (lf 33538124898341) (lf 33538124898341)) (node (lf 35738222010417) (lf 1044951123167608870) (lf 35738222010417) (lf 35738222010417)) (node (lf 7986864231) (lf 9002749779680795328532) (lf 7986864231) (lf 7986864231))) (node (node (lf 3422740499) (lf 3391829) (lf 3422740499) (lf 3422740499)) (node (lf 3288702993) (lf 105565330604086) (lf 3288702993) (lf 3288702993)) (node (lf 114912455598217) (lf 950373883738456132) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773255855) (lf 1153011673150750756) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671579275) (lf 10200834072) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407855638) (lf 7084369471799921393704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 1098953083654176776) (lf 1728659) (lf 1728659)) (node (lf 70926621122665) (lf 134148203675696) (lf 70926621122665) (lf 70926621122665))))) (node (node (node (node (lf 1204359) (lf 2056315) (lf 1071971067906097200) (lf 1204359)) (node (lf 158333969612816) (lf 12885426211) (lf 158333969612816) (lf 158333969612816)) (node (lf 35737953558569) (lf 9150485875051465343020) (lf 35737953558569) (lf 35737953558569)) (node (lf 680007) (lf 8781289767206029213708) (lf 680007) (lf 680007))) (node (node (lf 110510650499205) (lf 3227913) (lf 134156257230908) (lf 110510650499205)) (node (lf 57727649128485) (lf 6641611572038928285712) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576082975) (lf 950352989393338382) (lf 34638576082975) (lf 34638576082975)) (node (lf 876645) (lf 7674584203072756809742) (lf 876645) (lf 876645))) (node (node (lf 113810124955787) (lf 3424567) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189349391) (lf 109961766567966) (lf 26941189349391) (lf 26941189349391)) (node (lf 5704851525) (lf 116011630624816) (lf 5704851525) (lf 5704851525)) (node (lf 66527500509225) (lf 1098959680723976212) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108257235077) (lf 3342697) (lf 117108257235077) (lf 117108257235077)) (node (lf 6863008549520194945170) (lf 139651399532616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 182524299526212) (lf 9002641686692668473352) (lf 182524299526212) (lf 182524299526212)) (node (lf 1657395038596497456) (lf 129753512542246) (lf 1657395038596497456) (lf 1657395038596497456)))) (node (node (node (lf 2483200005) (lf 208915800211516) (lf 1153019369732145202) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 17047249022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 94298575369917379513745432) (lf 9150512901047276126260) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1108004269683425430) (lf 765688905688498188) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 2885787659) (lf 3195157) (lf 1153051260133310532) (lf 2885787659)) (node (lf 1044928033423917192) (lf 95667712540696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115691372703) (lf 950363984912433172) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990887) (lf 1098956382188994574) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898509) (lf 3211583) (lf 44531361898509) (lf 44531361898509)) (node (lf 91277957943850287122137102) (lf 95669054717996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4899528711) (lf 116011227922488) (lf 4899528711) (lf 4899528711)) (node (lf 16040960235) (lf 1062942981553995812) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3506553) (lf 10268893319) (lf 10268893319)) (node (lf 33538930286629) (lf 6863008537417445982238) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405532684431) (lf 7674584199774221926408) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320661) (lf 9445804913718660546598) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617319431) (lf 1153061709118554302) (lf 936856480001851448) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 900827140743299136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102816351084699) (lf 9372062992111659581512) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711884953) (lf 1152998479011184652) (lf 16711884953) (lf 16711884953))) (node (node (lf 3020038157) (lf 3195173) (lf 3020038157) (lf 3020038157)) (node (lf 102816082649227) (lf 7084306412609045069848) (lf 102816082649227) (lf 102816082649227)) (node (lf 9371810785588751548590) (lf 1044951123033391140) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15906709733) (lf 8781532962685419290638) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724190736521) (lf 3457353) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189365777) (lf 116559910174766) (lf 26941189365777) (lf 26941189365777)) (node (lf 99135754527527676485877828) (lf 15838371900) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 936838887815708708) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 3506559) (lf 119307280490633) (lf 119307280490633)) (node (lf 134152566751396) (lf 9150359772062875484200) (lf 134152566751396) (lf 134152566751396)) (node (lf 14027448521) (lf 129751499276296) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 1153051258388480042) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 40134926016521) (lf 17249067201) (lf 1153025966801928252) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 98965710602256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094074925) (lf 1071972718918615048) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 9002947933666353479692) (lf 2056395) (lf 2056395))) (node (node (lf 43432789794823) (lf 3309867) (lf 43432789794823) (lf 43432789794823)) (node (lf 26941055082509) (lf 9150422813661565763608) (lf 26941055082509) (lf 26941055082509)) (node (lf 4362543153) (lf 116009885630506) (lf 4362543153) (lf 4362543153)) (node (lf 16040927463) (lf 801722100888240148) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (node (lf 4362477585) (lf 136351656640566) (lf 4362477585) (lf 4362477585)) (node (lf 128107668906121) (lf 1044951125986181200) (lf 128107668906121) (lf 128107668906121)) (node (lf 1144045712696787118) (lf 8781532974780047196196) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 837756402512576650) (lf 878301993096364056) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015642841239) (lf 7822257249148155150376) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308436063486623812) (lf 1044909887320457224) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 113643749955258445950943320) (lf 114354578489392) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))))) (node (node (node (node (node (lf 155653) (lf 113643749955257345633878072) (lf 140746078781488) (lf 155653)) (node (lf 86441664369572064459407374) (lf 11544059948) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 135802505322663) (lf 9371810772940340330536) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206549) (lf 8560145008904202862600) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 1098986069003108412) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 113259361976336) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356244511) (lf 116007872364556) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 1071986463082397708) (lf 778319) (lf 778319))) (node (node (lf 81605370723245044590043142) (lf 3211569) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130303739125901) (lf 7822320290746845429784) (lf 130303739125901) (lf 130303739125901)) (node (lf 17181450430) (lf 950367284923760682) (lf 17181450430) (lf 17181450430)) (node (lf 16040911047) (lf 801722101290909716) (lf 16040911047) (lf 16040911047))) (node (node (lf 46730922074131) (lf 3391835) (lf 46730922074131) (lf 46730922074131)) (node (lf 92484965266054652776169490) (lf 116560715481146) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8560262142083443769480) (lf 1071984268823871592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8657952817) (lf 9445669804630327558180) (lf 8657952817) (lf 8657952817)))) (node (node (node (lf 1597579) (lf 8523833403) (lf 134156257230896) (lf 1597579)) (node (lf 352291) (lf 13423108168) (lf 352291) (lf 352291)) (node (lf 66524279136281) (lf 6863008546213539004462) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038938879508502) (lf 738667307924226060) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110511187435657) (lf 3178765) (lf 8560226103384309628990) (lf 110511187435657)) (node (lf 57728186064937) (lf 9150395787665754980368) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216672799) (lf 950363984509779982) (lf 69823216672799) (lf 69823216672799)) (node (lf 942183) (lf 1062940781054312462) (lf 942183) (lf 942183))) (node (node (lf 113811198828687) (lf 3227961) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994319) (lf 94569274638376) (lf 34637904994319) (lf 34637904994319)) (node (lf 125908377215173) (lf 134154579509296) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 747687701318516772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 954862087250813074) (lf 3457393) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (node (lf 61028331806735) (lf 7674485120582419595272) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 1044926379994841126) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074084997) (lf 115457138711704186634616894) (lf 107756703416376) (lf 11074084997)) (node (lf 125906229469349) (lf 837765199141748782) (lf 125906229469349) (lf 125906229469349)) (node (lf 1531963) (lf 9150449851752004452406) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 76969840869388) (lf 5973286937) (lf 5973286937))) (node (node (lf 10403029131) (lf 3490073) (lf 1071986469256413288) (lf 10403029131)) (node (lf 58827831861259) (lf 109961363914776) (lf 58827831861259) (lf 58827831861259)) (node (lf 105015911309487) (lf 1071972719723921428) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925283) (lf 855761998687174670) (lf 1925283) (lf 1925283))) (node (node (lf 5435957263) (lf 3522881) (lf 5435957263) (lf 5435957263)) (node (lf 131404458746027) (lf 109962706092076) (lf 131404458746027) (lf 131404458746027)) (node (lf 15503794375) (lf 15839420472) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 936838887815643172) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282224791) (lf 3391869) (lf 12282224791) (lf 12282224791)) (node (lf 64325255864341) (lf 9371783745845017919518) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071970524325265550) (lf 747672308961034248) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641074869) (lf 129753780977706) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11208302727) (lf 1056895) (lf 1153035862406725688) (lf 11208302727)) (node (lf 100617059377319) (lf 1117002671837872200) (lf 100617059377319) (lf 100617059377319)) (node (lf 1126004372998013082) (lf 950340894362599432) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007691) (lf 1071933684510588940) (lf 1007691) (lf 1007691))) (node (node (lf 79174300680324) (lf 3162407) (lf 79174300680324) (lf 79174300680324)) (node (lf 8633859947400709554314) (lf 6715398552731947221016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1581121) (lf 116009617195046) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 9003083042754686468110) (lf 15906676933) (lf 15906676933))) (node (node (lf 936828446616682632) (lf 3490125) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416622097) (lf 105565196386356) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912455614661) (lf 950367286265937982) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523735087) (lf 1153011673150717988) (lf 8523735087) (lf 8523735087))) (node (node (lf 118757524684936) (lf 13087408144) (lf 118757524684936) (lf 118757524684936)) (node (lf 1499191) (lf 9371729708147047514152) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 74770817679368) (lf 1728595) (lf 1728595)) (node (lf 17114783987) (lf 4026990640) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303956185305) (lf 936856480001851440) (lf 77978150488493595035746308)) (node (lf 104464276209806) (lf 13087653934) (lf 104464276209806) (lf 104464276209806)) (node (lf 1107986125593821334) (lf 9372062974519473537064) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406036) (lf 8781587002582412951560) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 92918464454791) (lf 3285391) (lf 1098992666072973372) (lf 92918464454791)) (node (lf 26940786663433) (lf 6198817656675055681552) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956087) (lf 950367282910494732) (lf 69823350956087) (lf 69823350956087)) (node (lf 17248755921) (lf 9445804899425009385484) (lf 17248755921) (lf 17248755921))) (node (node (lf 87420906365063) (lf 3195187) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 92369580261406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2097345) (lf 1071972721200316458) (lf 2097345) (lf 2097345)) (node (lf 9076870068535266164902) (lf 81367887446036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840614172431630340) (lf 3514795) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816619602099) (lf 113262583201856) (lf 102816619602099) (lf 102816619602099)) (node (lf 876619) (lf 1153055659186454644) (lf 876619) (lf 876619)) (node (lf 7047094321) (lf 9003083054849314373668) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1089541) (lf 16846315707) (lf 129754317914162) (lf 1089541)) (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 31339638497305) (lf 9371900848231422787630) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777815) (lf 8781388846397831544844) (lf 1777815) (lf 1777815))) (node (node (lf 7379382255801213173892) (lf 3293453) (lf 9445831948510564352062) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 7379562399781945344016) (lf 92919941079177) (lf 92919941079177)) (node (lf 96114251527134608856825886) (lf 950349691261059092) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 106994141370981130044981282) (lf 78069084061710) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7600842271574581174410) (lf 3522875) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 25841409253391) (lf 102265856147496) (lf 25841409253391) (lf 25841409253391)) (node (lf 954873085387358340) (lf 950363986925699122) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1117020816129425608) (lf 8560036937906308562980) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 7084306415907579953182) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465358) (lf 7674512142180183867400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679253) (lf 936839987327369254) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13221601413) (lf 141304358985975) (lf 130849266171960) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 1144009973803499566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 34638576115755) (lf 9372062982216054931510) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 1071933684510490636) (lf 16711885013) (lf 16711885013))) (node (node (lf 11476787339) (lf 3473695) (lf 1153052362329292910) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 139648178307096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200551866543) (lf 950352990869733412) (lf 140200551866543) (lf 140200551866543)) (node (lf 8929278100447367282850) (lf 882783596854083598) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361882121) (lf 3227973) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 139649520484396) (lf 131403384938639) (lf 131403384938639)) (node (lf 8486430125394151096454) (lf 104459175182396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 1153011673150652452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677893641) (lf 3506557) (lf 1677893641) (lf 1677893641)) (node (lf 64324987297813) (lf 9371810767442782191646) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 765686707202113544) (lf 5436465225) (lf 5436465225)) (node (lf 1117027414004367540) (lf 1044928579018129450) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 13355835527) (lf 8658083905) (lf 130857722298424) (lf 13355835527)) (node (lf 127005875314855) (lf 83572547584016) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738222026797) (lf 950357387037261832) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810643) (lf 9002866868873060663308) (lf 1810643) (lf 1810643))) (node (node (lf 94567664820356) (lf 3309863) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941055131685) (lf 6715425574329711493144) (lf 26941055131685) (lf 26941055131685)) (node (lf 35738356228145) (lf 950363986120392742) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369543845) (lf 6567779561946705330196) (lf 15369543845) (lf 15369543845))) (node (node (lf 114358941221000) (lf 3457359) (lf 114358941221000) (lf 114358941221000)) (node (lf 3288703017) (lf 136351522422836) (lf 3288703017) (lf 3288703017)) (node (lf 128106595147913) (lf 129756533604414) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485231) (lf 129753378422820) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3959644179) (lf 900827137522073616) (lf 3959644179) (lf 3959644179)) (node (lf 34638307680295) (lf 9150395800859894513704) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 1044909887320424456) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 127550328602672) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1335429) (lf 1121531563521933528) (lf 1153029265336860720) (lf 1335429)) (node (lf 4362330137) (lf 13087719478) (lf 4362330137) (lf 4362330137)) (node (lf 31339772813353) (lf 9371765739143089799212) (lf 31339772813353) (lf 31339772813353)) (node (lf 729159) (lf 639588116121894924) (lf 729159) (lf 729159))) (node (node (lf 110512261111943) (lf 3514795) (lf 1099005860212703292) (lf 110512261111943)) (node (lf 57727112241161) (lf 6862945479326081286160) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576148527) (lf 950340894765252622) (lf 34638576148527) (lf 34638576148527)) (node (lf 17181671632) (lf 7674512145478718750734) (lf 17181671632) (lf 17181671632))) (node (node (lf 113810124972175) (lf 3506485) (lf 113810124972175) (lf 113810124972175)) (node (lf 1433647) (lf 100066161770526) (lf 1433647) (lf 1433647)) (node (lf 1630403) (lf 14160429104) (lf 1630403) (lf 1630403)) (node (lf 8121032777) (lf 882786895388966932) (lf 8121032777) (lf 8121032777))) (node (node (lf 117108257235091) (lf 3309923) (lf 117108257235091) (lf 117108257235091)) (node (lf 133603213615283) (lf 113263120072776) (lf 133603213615283) (lf 133603213615283)) (node (lf 1053955576127045770) (lf 630578718649188360) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657385142991847472) (lf 91263492030502) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 1409392645) (lf 8658001981) (lf 936846584397135922) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 17046683683) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 66524816023593) (lf 7822284277342989189172) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 7231871351402665394188) (lf 2023623) (lf 2023623))) (node (node (lf 7379454317793767399556) (lf 3260687) (lf 9445777908613570691140) (lf 7379454317793767399556)) (node (lf 92919873962120) (lf 86871619387416) (lf 92919873962120) (lf 92919873962120)) (node (lf 106115691405471) (lf 950357387842568212) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876163) (lf 936826793187737614) (lf 1876163) (lf 1876163))) (node (node (lf 9346855575561) (lf 3277117) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 116559507521576) (lf 61026049777679) (lf 61026049777679)) (node (lf 1630279) (lf 1071972721737187378) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 765702100633337892) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3691175943) (lf 3424633) (lf 3691175943) (lf 3691175943)) (node (lf 29140480991253) (lf 6715389548831227346974) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967695) (lf 738665108900970504) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852564565) (lf 1062977066549182502) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7231862348606289805445) (lf 140204310388927) (lf 1044939574134423608) (lf 7231862348606289805445)) (node (lf 1368103) (lf 864793387533336634) (lf 1368103) (lf 1368103)) (node (lf 105015911276699) (lf 9371810782835944980538) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777817) (lf 129751767777292) (lf 1777817) (lf 1777817))) (node (node (lf 7453250302387237781643) (lf 3277089) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204361732267) (lf 6420223625954293252120) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551833759) (lf 116009483075620) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 1098956382189092878) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288473609) (lf 3375433) (lf 3288473609) (lf 3288473609)) (node (lf 1071952929991475342) (lf 105564793733166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535120437257) (lf 116012436029500) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906717868) (lf 9002812838871671652388) (lf 15906717868) (lf 15906717868))) (node (node (lf 5973155865) (lf 3408255) (lf 5973155865) (lf 5973155865)) (node (lf 134702322573461) (lf 6862963506918730334248) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 74770817613832) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 1062963872677888042) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122313) (lf 8658034753) (lf 936853181466918972) (lf 1122313)) (node (lf 127005875298439) (lf 92368640737296) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738221977645) (lf 950373879711924232) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728715) (lf 9002893890470824935436) (lf 1728715) (lf 1728715))) (node (node (lf 43433863553039) (lf 3195179) (lf 43433863553039) (lf 43433863553039)) (node (lf 24741897609229) (lf 9150404799263056248856) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362575929) (lf 129756533407782) (lf 4362575929) (lf 4362575929)) (node (lf 7449927751) (lf 9445471637450629873684) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422773267) (lf 3424597) (lf 3422773267) (lf 3422773267)) (node (lf 35737416572945) (lf 109963377180726) (lf 35737416572945) (lf 35737416572945)) (node (lf 128106595131529) (lf 1044951125180874820) (lf 128106595131529) (lf 128106595131529)) (node (lf 1144045712696983758) (lf 7674701308757696561188) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12550660251) (lf 10939990040) (lf 12550660251) (lf 12550660251)) (node (lf 93696104703966975552176150) (lf 9150404808059149271080) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 1152996279987929096) (lf 1744981) (lf 1744981)) (node (lf 70926621122617) (lf 140746078748720) (lf 70926621122617) (lf 70926621122617))))) (node (node (node (node (lf 1335431) (lf 1040507) (lf 1098992666072973360) (lf 1335431)) (node (lf 1297071879068254224) (lf 12886237248) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 35737953558553) (lf 9150539918246993887276) (lf 35737953558553) (lf 35737953558553)) (node (lf 974931) (lf 9445372553860781031436) (lf 974931) (lf 974931))) (node (node (lf 92919001325701) (lf 3260681) (lf 140753327095868) (lf 92919001325701)) (node (lf 31338833158153) (lf 6715398548333900709904) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216705583) (lf 116008006582286) (lf 69823216705583) (lf 69823216705583)) (node (lf 942181) (lf 8781388847497343172622) (lf 942181) (lf 942181))) (node (node (lf 113811198697611) (lf 3506487) (lf 113811198697611) (lf 113811198697611)) (node (lf 61026184060971) (lf 113260301500446) (lf 61026184060971) (lf 61026184060971)) (node (lf 6778593349) (lf 116012436029488) (lf 6778593349) (lf 6778593349)) (node (lf 108807751456828358694338600) (lf 1153002877057728532) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061901273753084066) (lf 116562057658446) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1495239061718728716) (lf 9445363544462503018504) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1990771) (lf 1153012772662280230) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630683653) (lf 208915397509180) (lf 9002947954557074407474) (lf 4630683653)) (node (lf 99517413531813) (lf 1116999920575774750) (lf 99517413531813) (lf 99517413531813)) (node (lf 94300641436780481776877608) (lf 9371873829932193398836) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 5973385289) (lf 765688906493804556) (lf 5973385289) (lf 5973385289))) (node (node (lf 5033271307) (lf 3227925) (lf 1062977069367754832) (lf 5033271307)) (node (lf 127554691580040) (lf 98966247473176) (lf 127554691580040) (lf 127554691580040)) (node (lf 140200686117047) (lf 950367283447365652) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892547) (lf 801718803024461838) (lf 1892547) (lf 1892547))) (node (node (lf 1140973577) (lf 3350935) (lf 1140973577) (lf 1140973577)) (node (lf 105015105904807) (lf 98967589650476) (lf 105015105904807) (lf 105015105904807)) (node (lf 6912860231) (lf 116011630624824) (lf 6912860231) (lf 6912860231)) (node (lf 16846266603) (lf 8781415881189735350308) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282175639) (lf 3539321) (lf 12282175639) (lf 12282175639)) (node (lf 33538930286613) (lf 7084369466302363254814) (lf 33538930286613) (lf 33538930286613)) (node (lf 1071971074416656582) (lf 8560027915313891016712) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 136905641320629) (lf 93462246850602) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 2617368583) (lf 1153061708850118846) (lf 1153029265336860728) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 954870336271843392) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 138001260109995) (lf 9372062995410194464846) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007711) (lf 855760899175579660) (lf 1007711) (lf 1007711))) (node (node (lf 9887652990688889487364) (lf 3227941) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129205167055019) (lf 7822176175558769311768) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371810785588751548574) (lf 129756533391396) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16443580645) (lf 9002947934765865107470) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059469) (lf 3490121) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288719405) (lf 136351119769646) (lf 3288719405) (lf 3288719405)) (node (lf 99135164195684672269221896) (lf 15839420476) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960527) (lf 1044925280483213348) (lf 7449960527) (lf 7449960527))) (node (node (lf 84122707067016) (lf 3539327) (lf 84122707067016) (lf 84122707067016)) (node (lf 134152566751380) (lf 6715398561528040243240) (lf 134152566751380) (lf 134152566751380)) (node (lf 114912858284177) (lf 1098953083654111240) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712130803) (lf 97860293378096) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 40134926082057) (lf 17249018049) (lf 936856480001851452) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 100065222246416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11658630518499585720364) (lf 1098994316682887176) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1663131) (lf 9445669791436188024844) (lf 1663131) (lf 1663131))) (node (node (lf 43433863667727) (lf 3326251) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538393350157) (lf 7379562404179991855128) (lf 33538393350157) (lf 33538393350157)) (node (lf 70922862534705) (lf 950357389318963242) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577798375) (lf 81367618945044) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (node (lf 91880723694654925561987088) (lf 139650191573046) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8560262142083443769540) (lf 129756533751888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144045712428351662) (lf 8560226089090658467876) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302559) (lf 900827138058944536) (lf 1302559) (lf 1302559)) (node (lf 135802505322675) (lf 9150422822457658785832) (lf 135802505322675) (lf 135802505322675)) (node (lf 12544182333624451366932) (lf 129751499374600) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 113643749955258445950943288) (lf 127550328635440) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))))) (node (node (node (node (node (lf 90119) (lf 141303956300021) (lf 882809985133166640) (lf 90119)) (node (lf 105014032031887) (lf 11543273516) (lf 105014032031887) (lf 105014032031887)) (node (lf 855784546461073558) (lf 7600959370658021179432) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704470204565) (lf 7674728314962298044424) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 79791760605869320014209030) (lf 3227907) (lf 1044949469739221052) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 116557896908816) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956091) (lf 950357387305697292) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 1099008060846669836) (lf 1040479) (lf 1040479))) (node (node (lf 87420906365067) (lf 3244337) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 9371846792941266337816) (lf 130303739076749) (lf 130303739076749)) (node (lf 17181450430) (lf 950373881993625642) (lf 17181450430) (lf 17181450430)) (node (lf 16040911015) (lf 801722101559345172) (lf 16040911015) (lf 16040911015))) (node (node (lf 46730922074117) (lf 3440987) (lf 46730922074117) (lf 46730922074117)) (node (lf 92487031319406406334308386) (lf 136351925076026) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8560262142083443753096) (lf 1099005866588143720) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449747505) (lf 1062977066414964772) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1335443) (lf 17114816755) (lf 140753327095856) (lf 1335443)) (node (lf 417827) (lf 13422362691) (lf 417827) (lf 417827)) (node (lf 35737953542185) (lf 7600878309163263246382) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777875) (lf 738667308729532428) (lf 1777875) (lf 1777875))) (node (node (lf 110512261177481) (lf 3195149) (lf 1062963874020065342) (lf 110512261177481)) (node (lf 57727649128457) (lf 6863008529720864587792) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216607263) (lf 1044951121556996110) (lf 69823216607263) (lf 69823216607263)) (node (lf 843843) (lf 765690005200125966) (lf 843843) (lf 843843))) (node (node (lf 6420178585566483398790) (lf 3277113) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61027123601455) (lf 95668786282536) (lf 61027123601455) (lf 61027123601455)) (node (lf 117111478853765) (lf 140751649374256) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835899561) (lf 747687701855387684) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286643) (lf 139654620758136) (lf 33538930286643) (lf 33538930286643)) (node (lf 61028197556239) (lf 666607514862911496) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846315699) (lf 129753512607782) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221568645) (lf 115457138711704186097745982) (lf 114354578489400) (lf 13221568645)) (node (lf 99517413499013) (lf 878307492130979886) (lf 99517413499013) (lf 99517413499013)) (node (lf 34638710399027) (lf 9371810780636921724982) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901657) (lf 882782497342357516) (lf 8120901657) (lf 8120901657))) (node (node (lf 11476770955) (lf 3359007) (lf 1099008067020685416) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 113259898847256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 105015911309471) (lf 1098994317488193556) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 882783596854050830) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398543) (lf 3547567) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403384971407) (lf 113261241024556) (lf 131403384971407) (lf 131403384971407)) (node (lf 13490512007) (lf 130856044576824) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 1044925280483147812) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 3416479) (lf 12282159239) (lf 12282159239)) (node (lf 33538661720085) (lf 7379562407478526738462) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 1071950177184907306) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13355786375) (lf 8658083905) (lf 129757942186040) (lf 13355786375)) (node (lf 96218610196615) (lf 1144024269602144328) (lf 96218610196615) (lf 96218610196615)) (node (lf 1126002723126591642) (lf 950350789967396872) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 614427) (lf 1152998479011217420) (lf 614427) (lf 614427))) (node (node (lf 774698310208405636) (lf 3211559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633913990596238000266) (lf 7084333434206809341976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 35738356260921) (lf 950357389050527782) (lf 35738356260921) (lf 35738356260921)) (node (lf 15906676901) (lf 9445831922122285285390) (lf 15906676901) (lf 15906676901))) (node (node (lf 936828446616682632) (lf 3359055) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477615) (lf 109963242962996) (lf 4362477615) (lf 4362477615)) (node (lf 110514274869385) (lf 950373883335802942) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 882795691481989156) (lf 7449731119) (lf 7449731119))) (node (node (lf 118757524668552) (lf 878297594512916496) (lf 118757524668552) (lf 118757524668552)) (node (lf 34638441930803) (lf 7379508369780556333096) (lf 34638441930803) (lf 34638441930803)) (node (lf 696403) (lf 855758700152291336) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 104457765847088) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1106053) (lf 9445854497302812360920) (lf 1044942872669356080) (lf 1106053)) (node (lf 104464276177038) (lf 12080930868) (lf 104464276177038) (lf 104464276177038)) (node (lf 1107989974220062870) (lf 6641611587432091074604) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9002984002601856041108) (lf 9002947931467330224136) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 110510650499207) (lf 3293443) (lf 1153035862406725692) (lf 110510650499207)) (node (lf 57727649128487) (lf 9150296708473952649232) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356146207) (lf 1044951121422778380) (lf 35738356146207) (lf 35738356146207)) (node (lf 140752254075088) (lf 9445831921022773657612) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 96216999387271) (lf 3227955) (lf 96216999387271) (lf 96216999387271)) (node (lf 129753983303820) (lf 94568603549726) (lf 129753983303820) (lf 129753983303820)) (node (lf 565315) (lf 1098994318964588586) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 129752304648212) (lf 1908841) (lf 1908841))) (node (node (lf 10182981059645083369476) (lf 3162467) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617462112403) (lf 116561118134336) (lf 100617462112403) (lf 100617462112403)) (node (lf 614411) (lf 5239505895649074839560) (lf 614411) (lf 614411)) (node (lf 8657707057) (lf 9445831934216913190948) (lf 8657707057) (lf 8657707057)))) (node (node (node (lf 872488965) (lf 16846250171) (lf 1098976173398360114) (lf 872488965)) (node (lf 1466531) (lf 14228676692) (lf 1466531) (lf 1466531)) (node (lf 66524279119913) (lf 9372062977818008420398) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728711) (lf 747674507715854348) (lf 1728711) (lf 1728711))) (node (node (lf 7379454313395251101828) (lf 3326221) (lf 8560226106682844512324) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 9150449830861283524624) (lf 128104447402149) (lf 128104447402149)) (node (lf 96114251527134608588390430) (lf 950350790772703252) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1892581) (lf 78069352497166) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581174406) (lf 3178813) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026049810471) (lf 105564391079976) (lf 61026049810471) (lf 61026049810471)) (node (lf 1026930679425286276) (lf 950373882530496562) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117020816129425576) (lf 8781397866791225835556) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2080579607) (lf 3252619) (lf 2080579607) (lf 2080579607)) (node (lf 33538661834789) (lf 7379454321087469649950) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929432590) (lf 1062930885046861832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131093) (lf 1044926379994873894) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 11074183301) (lf 141304358985919) (lf 134148203708472) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 1144021519413788718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 94905178124558541550665754) (lf 7600923351756606799930) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 1098955282677366796) (lf 14564368537) (lf 14564368537))) (node (node (lf 13624270987) (lf 3490079) (lf 1153055660864176244) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 6198817661073102192664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200551866527) (lf 116009482977316) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 936826793187835918) (lf 1876069) (lf 1876069))) (node (node (lf 3288473613) (lf 3260741) (lf 3288473613) (lf 3288473613)) (node (lf 131404458745999) (lf 98967723868206) (lf 131404458745999) (lf 131404458745999)) (node (lf 1646665) (lf 116011227922492) (lf 1646665) (lf 1646665)) (node (lf 15906717924) (lf 801730897383931940) (lf 15906717924) (lf 15906717924))) (node (node (lf 3825410069) (lf 3539325) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 9150485867354883948574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523123217) (lf 765686707470549000) (lf 44535523123217) (lf 44535523123217)) (node (lf 9150688575524852891828) (lf 129753781076010) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 11208417415) (lf 1056889) (lf 134156257230904) (lf 11208417415)) (node (lf 100617059360903) (lf 6198790635077291409424) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575931) (lf 116007603994632) (lf 4362575931) (lf 4362575931)) (node (lf 1810635) (lf 9445588726642895208460) (lf 1810635) (lf 1810635))) (node (node (lf 1171471) (lf 3326247) (lf 1171471) (lf 1171471)) (node (lf 33538393350187) (lf 7084360455804573614104) (lf 33538393350187) (lf 33538393350187)) (node (lf 4362592313) (lf 950367284655325222) (lf 4362592313) (lf 4362592313)) (node (lf 1892455) (lf 738671706507608084) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3490127) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 139650057355316) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311039013061) (lf 1071972722542493758) (lf 119311039013061) (lf 119311039013061)) (node (lf 140203773452495) (lf 1071946878650122276) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3959644171) (lf 1116999919636250640) (lf 3959644171) (lf 3959644171)) (node (lf 93694038668630720082395158) (lf 9371756729744811786280) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 129751499341832) (lf 1728707) (lf 1728707)) (node (lf 9372063017957968363702) (lf 15838150704) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1597573) (lf 1153058410315186392) (lf 1044949469739221040) (lf 1597573)) (node (lf 4362330129) (lf 12483584058) (lf 4362330129) (lf 4362330129)) (node (lf 31339772813337) (lf 7600896322462261133356) (lf 31339772813337) (lf 31339772813337)) (node (lf 974937) (lf 639588116927201292) (lf 974937) (lf 974937))) (node (node (lf 84122371432581) (lf 3178761) (lf 1153049056546455612) (lf 84122371432581)) (node (lf 31339370061861) (lf 7084306408210998558736) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638576148511) (lf 950349690858405902) (lf 34638576148511) (lf 34638576148511)) (node (lf 17181638864) (lf 9002677718788222386190) (lf 17181638864) (lf 17181638864))) (node (node (lf 113811198713999) (lf 3359031) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189349415) (lf 102265185058846) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663171) (lf 5570527280) (lf 1663171) (lf 1663171)) (node (lf 8121032745) (lf 936830091722719252) (lf 8121032745) (lf 8121032745))) (node (node (lf 117110136283283) (lf 3342691) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816619585683) (lf 116561655005256) (lf 102816619585683) (lf 102816619585683)) (node (lf 5033730061) (lf 7674476113383164837896) (lf 5033730061) (lf 5033730061)) (node (lf 1657395038999150640) (lf 936839987327270950) (lf 1657395038999150640) (lf 1657395038999150640)))) (node (node (node (lf 2483134469) (lf 208915800211572) (lf 129754317946930) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 17046986878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 66524816023577) (lf 9150449850652492824628) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 7674593209172499939340) (lf 1630359) (lf 1630359))) (node (node (lf 1138699) (lf 3293455) (lf 1071986466840494148) (lf 1138699)) (node (lf 127554691580068) (lf 92369177608216) (lf 127554691580068) (lf 127554691580068)) (node (lf 140200686117051) (lf 116008409301012) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876131) (lf 129751901929486) (lf 1876131) (lf 1876131))) (node (node (lf 1140973581) (lf 3309885) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 136350717116456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302198343) (lf 1098994319501459506) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 7674611236765148987428) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3449251) (lf 10268893331) (lf 10268893331)) (node (lf 64324987412517) (lf 7084333437505344225310) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 738665109437841416) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852433461) (lf 1071986464827228198) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1105927) (lf 1153061709118619886) (lf 129755123269688) (lf 1105927)) (node (lf 30239724216359) (lf 878307492936286266) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911211163) (lf 7822320312737077985344) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 1071933684510556172) (lf 16711885001) (lf 16711885001))) (node (node (lf 1155085) (lf 3293473) (lf 1155085) (lf 1155085)) (node (lf 102815948431499) (lf 6715371531134182948888) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200551768223) (lf 950363985986175012) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564517) (lf 8781505941087655018510) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398537) (lf 3408201) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176664260750) (lf 109962840309806) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 57729259970569) (lf 127550328823868) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233580) (lf 9445534696641506197540) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84628054252196339615170568) (lf 3441023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702322458773) (lf 7084324435803647606824) (lf 134702322458773) (lf 134702322458773)) (node (lf 663569) (lf 936823494652854280) (lf 663569) (lf 663569)) (node (lf 8523817079) (lf 1071986465095663658) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 22541666230281) (lf 17249067257) (lf 129755123269692) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 94567664025616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362575925) (lf 1044951121154342920) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 9445615748240659480588) (lf 2056403) (lf 2056403))) (node (node (lf 25840603750411) (lf 3244331) (lf 25840603750411) (lf 25840603750411)) (node (lf 33538124898317) (lf 9371765728147973521432) (lf 33538124898317) (lf 33538124898317)) (node (lf 4362575921) (lf 1071972720931880998) (lf 4362575921) (lf 4362575921)) (node (lf 7449927719) (lf 765693303735009300) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (node (lf 4362477609) (lf 113261912113206) (lf 4362477609) (lf 4362477609)) (node (lf 128107668971721) (lf 129756533653572) (lf 128107668971721) (lf 128107668971721)) (node (lf 1144045712696983726) (lf 8781505953182282924068) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12550627475) (lf 10201096216) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407757334) (lf 9371765736944066543656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 882780298319200264) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077753) (lf 104457765879856) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1597575) (lf 1007731) (lf 129757942186032) (lf 1597575)) (node (lf 158333969563664) (lf 12885450816) (lf 158333969563664) (lf 158333969563664)) (node (lf 66524816023607) (lf 6715425586424339398702) (lf 66524816023607) (lf 66524816023607)) (node (lf 974919) (lf 666609714691473420) (lf 974919) (lf 974919))) (node (node (lf 110511187370117) (lf 3293449) (lf 1153055653616320572) (lf 110511187370117)) (node (lf 57728185999397) (lf 6862972500923845558288) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216705567) (lf 950357387439915022) (lf 69823216705567) (lf 69823216705567)) (node (lf 827459) (lf 747675606690611214) (lf 827459) (lf 827459))) (node (node (lf 96217938911367) (lf 3522871) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637904994343) (lf 116558836432926) (lf 34637904994343) (lf 34637904994343)) (node (lf 6778691653) (lf 127557509644336) (lf 6778691653) (lf 6778691653)) (node (lf 136904835915977) (lf 9002947938064399990804) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136283269) (lf 3375473) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 136353267253326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 182524299526156) (lf 639585917098639368) (lf 182524299526156) (lf 182524299526156)) (node (lf 7852679219) (lf 801731996895559718) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630814725) (lf 208915800162364) (lf 9003056040948131495986) (lf 4630814725)) (node (lf 95119098552453) (lf 783718705078321192) (lf 95119098552453) (lf 95119098552453)) (node (lf 94300641436780481776877592) (lf 9372062981116543303732) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 8120901717) (lf 1062942979943383052) (lf 8120901717) (lf 8120901717))) (node (node (lf 2885804043) (lf 3277077) (lf 9445777915210640457808) (lf 2885804043)) (node (lf 127554691563656) (lf 100065759117336) (lf 127554691563656) (lf 127554691563656)) (node (lf 106115691307167) (lf 950373880517230612) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892515) (lf 7010564466812788293646) (lf 1892515) (lf 1892515))) (node (node (lf 26939175854089) (lf 3375425) (lf 26939175854089) (lf 26939175854089)) (node (lf 96218744414351) (lf 100067101294636) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302181895) (lf 116012436029496) (lf 5302181895) (lf 5302181895)) (node (lf 15906726091) (lf 90163711967268) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (node (lf 64325524332597) (lf 9150404802561591132190) (lf 64325524332597) (lf 64325524332597)) (node (lf 936862535504150670) (lf 9445471630853560107016) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 134706483601589) (lf 93462515286058) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4765048839) (lf 1148555360443678910) (lf 129756331376696) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 1116999922857476160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 855786745484361882) (lf 14160748592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 680011) (lf 882782497342455820) (lf 680011) (lf 680011))) (node (node (lf 95117487743115) (lf 3260709) (lf 95117487743115) (lf 95117487743115)) (node (lf 129205167022219) (lf 9150341748868272947224) (lf 129205167022219) (lf 129205167022219)) (node (lf 9371810785588751483038) (lf 1071972720797663268) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638241477) (lf 1062977064938569742) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059465) (lf 3375437) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416622121) (lf 139649654702126) (lf 35737416622121) (lf 35737416622121)) (node (lf 99135754527523827993837576) (lf 130856044576828) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927759) (lf 129753378390052) (lf 7449927759) (lf 7449927759))) (node (node (lf 972861642219094152) (lf 9663963152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1098977826827436180) (lf 6862972514117985091624) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027448465) (lf 1152996279987863560) (lf 14027448465) (lf 14027448465)) (node (lf 17114800375) (lf 97860561813552) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 79790579942186610048679940) (lf 141304291852480) (lf 1044942872669356092) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 102264245534736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 950340894631034892) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1062977064804352012) (lf 2056347) (lf 2056347))) (node (node (lf 81604190059559036492267526) (lf 3359023) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 7600923333064909127704) (lf 33538124849165) (lf 33538124849165)) (node (lf 8657575985) (lf 116009885696042) (lf 8657575985) (lf 8657575985)) (node (lf 15638257863) (lf 81367887380500) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013756563) (lf 3424599) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 7969930299079227113608) (lf 1071972723750453328) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9372022478413690945710) (lf 1062963872275234852) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080595983) (lf 10940039198) (lf 2080595983) (lf 2080595983)) (node (lf 100617327796375) (lf 7379562412976084877352) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308436063486623764) (lf 1071931485487333384) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 113643749955258445950812216) (lf 15838183472) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))))) (node (node (node (node (node (lf 155655) (lf 141303956300009) (lf 936853181466918960) (lf 155655)) (node (lf 87421510402190) (lf 13087637548) (lf 87421510402190) (lf 87421510402190)) (node (lf 1107989974220161190) (lf 9371846801737359360040) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406084) (lf 8560226073697495678984) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 79791760605869320014209028) (lf 3252619) (lf 129756331376700) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 136349106503696) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356211759) (lf 116007872430092) (lf 35738356211759) (lf 35738356211759)) (node (lf 778271) (lf 1153051256375214092) (lf 778271) (lf 778271))) (node (node (lf 96216999387275) (lf 3309873) (lf 96216999387275) (lf 96216999387275)) (node (lf 95119165653132) (lf 9371873814539030609944) (lf 95119165653132) (lf 95119165653132)) (node (lf 17181450430) (lf 1044951123436044330) (lf 17181450430) (lf 17181450430)) (node (lf 16577781927) (lf 9002812830075578630164) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801155093) (lf 3490139) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 139650460008506) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1663051) (lf 130857723125870) (lf 1663051) (lf 1663051)) (node (lf 8657903697) (lf 9445777891021384646692) (lf 8657903697) (lf 8657903697)))) (node (node (node (lf 1597587) (lf 17114816747) (lf 97860561862706) (lf 1597587)) (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 35737953542169) (lf 9371765740242601426990) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777863) (lf 7674584201973245181964) (lf 1777863) (lf 1777863))) (node (node (lf 110512261243017) (lf 3244301) (lf 9002947961154144174142) (lf 110512261243017)) (node (lf 57728185999369) (lf 9150404794865009737744) (lf 57728185999369) (lf 57728185999369)) (node (lf 96111964126363120197550110) (lf 129756533211150) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 942187) (lf 765690006005432334) (lf 942187) (lf 942187))) (node (node (lf 7600770206283894702214) (lf 3359035) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026184060943) (lf 98967321215016) (lf 61026184060943) (lf 61026184060943)) (node (lf 125907571875973) (lf 116010422566962) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474212521) (lf 747687702123823140) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 954862087049461892) (lf 3506545) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638579237) (lf 6420223629252828135454) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465414) (lf 666607515399782408) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056519836713138) (lf 1071947978161717286) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000375941) (lf 115457138711701987074490430) (lf 127550328635448) (lf 10000375941)) (node (lf 125906229502117) (lf 900815593925050414) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638710399019) (lf 7600959378354602573878) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777877) (lf 936825693676109836) (lf 1777877) (lf 1777877))) (node (node (lf 13624254603) (lf 3408159) (lf 1153051262549229672) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 116558433779736) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551866551) (lf 1153037513016737812) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990819) (lf 1044913185855307790) (lf 1990819) (lf 1990819))) (node (node (lf 1140957193) (lf 3178821) (lf 1140957193) (lf 1140957193)) (node (lf 105015105872015) (lf 116559775957036) (lf 105015105872015) (lf 105015105872015)) (node (lf 15503843527) (lf 134154579509304) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 129753378324516) (lf 16846250155) (lf 16846250155))) (node (node (lf 6715326495144419672198) (lf 3441021) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325524299813) (lf 7600923336363444011038) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465225) (lf 8560036922513145774088) (lf 5436465225) (lf 5436465225)) (node (lf 1117027414004498644) (lf 936842186350592042) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 10134610055) (lf 8658083961) (lf 1099005860212703288) (lf 10134610055)) (node (lf 127005338443943) (lf 1117009268907638868) (lf 127005338443943) (lf 127005338443943)) (node (lf 9224227823600260169882) (lf 950352988990685192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 7231979437793722482700) (lf 1007643) (lf 1007643))) (node (node (lf 94567664820362) (lf 3227943) (lf 94567664820362) (lf 94567664820362)) (node (lf 8633913991695749628042) (lf 7600842268271616311320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 35738356260913) (lf 116009617260582) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443547845) (lf 6272631656766815633428) (lf 16443547845) (lf 16443547845))) (node (node (lf 114358941237388) (lf 3408207) (lf 114358941237388) (lf 114358941237388)) (node (lf 3288719377) (lf 113261777895476) (lf 3288719377) (lf 3288719377)) (node (lf 128107132035271) (lf 1044939574134595646) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438094895) (lf 936838887815741476) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269787) (lf 878304191582781456) (lf 1269787) (lf 1269787)) (node (lf 31339772796967) (lf 7600869298665473605672) (lf 31339772796967) (lf 31339772796967)) (node (lf 942163) (lf 882780298319167496) (lf 942163) (lf 942163)) (node (lf 17114783975) (lf 107756703383600) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138821) (lf 1153058410315284712) (lf 129755525972016) (lf 1138821)) (node (lf 855771350710796430) (lf 13087703092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9076653868811560468630) (lf 7084360466799689891884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 9445669789237164769288) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 92919001325703) (lf 3326211) (lf 129757942186044) (lf 92919001325703)) (node (lf 31338833174537) (lf 6420223621556246741008) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956079) (lf 129756533194764) (lf 69823350956079) (lf 69823350956079)) (node (lf 14765719760) (lf 666610813397794830) (lf 14765719760) (lf 14765719760))) (node (node (lf 113809185431687) (lf 3277107) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062944631225090188) (lf 95668115193886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 581699) (lf 1153037514493132842) (lf 581699) (lf 581699)) (node (lf 8121032805) (lf 1098959680723943444) (lf 8121032805) (lf 8121032805))) (node (node (lf 10182981059645284720644) (lf 3228003) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 133602945179827) (lf 136352327729216) (lf 133602945179827) (lf 133602945179827)) (node (lf 15772278987) (lf 630578717843881992) (lf 15772278987) (lf 15772278987)) (node (lf 1657395038999347280) (lf 765703200144965670) (lf 1657395038999347280) (lf 1657395038999347280)))) (node (node (node (lf 2483101701) (lf 1144052310303654074) (lf 1153019369732112434) (lf 2483101701)) (node (lf 1351717) (lf 16644333688) (lf 1351717) (lf 1351717)) (node (lf 66524279119897) (lf 7379562419573154644020) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023635) (lf 747674507984289804) (lf 2023635) (lf 2023635))) (node (node (lf 7379454317793297612932) (lf 3162383) (lf 1062963874422718532) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 7600959357463881646096) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691405495) (lf 950352989795991572) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925349) (lf 855761998687109134) (lf 1925349) (lf 1925349))) (node (node (lf 7600842271574514024582) (lf 3195197) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61027123585067) (lf 109962437656616) (lf 61027123585067) (lf 61027123585067)) (node (lf 8412670170696942895236) (lf 1044951123972915250) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 9445480653445977653284) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3691192343) (lf 3375481) (lf 3691192343) (lf 3691192343)) (node (lf 33538661834773) (lf 9150341752166807830558) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405666967751) (lf 6125057697579801018376) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121131061) (lf 129753512640550) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 13221666949) (lf 141304358953199) (lf 140746078781496) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 900827140072210486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 94905178124558541550600218) (lf 7822284280641524072506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777865) (lf 855760899175546892) (lf 1777865) (lf 1777865))) (node (node (lf 11476885643) (lf 3178785) (lf 9445831974898843418734) (lf 11476885643)) (node (lf 102816082665643) (lf 7084261376612771282968) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015642808479) (lf 950357388916310052) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852597349) (lf 129751902027790) (lf 7852597349) (lf 7852597349))) (node (node (lf 5435957261) (lf 3342661) (lf 5435957261) (lf 5435957261)) (node (lf 855780147877691534) (lf 100067235512366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 57729796874311) (lf 116011630624828) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307833233580) (lf 801730897652367396) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 31337759285257) (lf 3359103) (lf 31337759285257) (lf 31337759285257)) (node (lf 99517816152213) (lf 9372062969021915398174) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465169) (lf 7674611221371986198536) (lf 5436465169) (lf 5436465169)) (node (lf 1103514964915290292) (lf 1071950177185005610) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13356032135) (lf 8658034753) (lf 1153052355081388088) (lf 13356032135)) (node (lf 127005875364007) (lf 7084234350616960499728) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094124085) (lf 116007604027400) (lf 4094124085) (lf 4094124085)) (node (lf 2056413) (lf 7674728317161321299980) (lf 2056413) (lf 2056413))) (node (node (lf 25840603766799) (lf 3457321) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941055131661) (lf 6863008534118911098904) (lf 26941055131661) (lf 26941055131661)) (node (lf 4362592305) (lf 950373881725190182) (lf 4362592305) (lf 4362592305)) (node (lf 7047274535) (lf 738671706776043540) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3375445) (lf 3422724115) (lf 3422724115)) (node (lf 4362477613) (lf 102266795671606) (lf 4362477613) (lf 4362477613)) (node (lf 128107132035269) (lf 1098994320306765886) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 1098968476816998436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671579283) (lf 1144021517400522768) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407855654) (lf 6863008542915004121128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 1071931485487300616) (lf 1990867) (lf 1990867)) (node (lf 2039929) (lf 130849266139184) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1138823) (lf 1153058410180968664) (lf 129756331376688) (lf 1138823)) (node (lf 4362280977) (lf 13087752250) (lf 4362280977) (lf 4362280977)) (node (lf 66524279136309) (lf 9371783753541599313964) (lf 66524279136309) (lf 66524279136309)) (node (lf 729111) (lf 7674485122781442850828) (lf 729111) (lf 729111))) (node (node (lf 92918464454789) (lf 3211529) (lf 130857722298428) (lf 92918464454789)) (node (lf 26940786647049) (lf 9371702673355143708688) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705591) (lf 950350790370050062) (lf 69823216705591) (lf 69823216705591)) (node (lf 843877) (lf 6125057700878335901710) (lf 843877) (lf 843877))) (node (node (lf 96217938911371) (lf 3408183) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994347) (lf 105563719991326) (lf 34637904994347) (lf 34637904994347)) (node (lf 1613893) (lf 14160461872) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 129752304680980) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190661) (lf 3228009) (lf 99516071190661) (lf 99516071190661)) (node (lf 133603213631667) (lf 136352864600136) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436383245) (lf 1062926487000285192) (lf 5436383245) (lf 5436383245)) (node (lf 13577380159482652917808) (lf 1044926379994775590) (lf 13577380159482652917808) (lf 13577380159482652917808)))) (node (node (node (lf 4630618117) (lf 1711438235333197884) (lf 1098976173398392882) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 17046683715) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66524279021593) (lf 9371846808334429126708) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023575) (lf 9445480640251838119948) (lf 2023575) (lf 2023575))) (node (node (lf 1006739467) (lf 3178773) (lf 1099008064604766276) (lf 1006739467)) (node (lf 1044928033423917192) (lf 94568200896536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115691372719) (lf 116008409333780) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925351) (lf 1071934784022118414) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854093) (lf 3162431) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 139649252048936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6912811079) (lf 14160461880) (lf 6912811079) (lf 6912811079)) (node (lf 7449960491) (lf 8560054952304818077732) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671562903) (lf 3473785) (lf 10671562903) (lf 10671562903)) (node (lf 64324987412501) (lf 9150368773764572102686) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532717199) (lf 738665109706276872) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434528969722038816768052) (lf 1153051258120044582) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1006706695) (lf 1153061709118619838) (lf 1098982770468175928) (lf 1006706695)) (node (lf 30239724199943) (lf 1144021520219095098) (lf 30239724199943) (lf 30239724199943)) (node (lf 138001528610987) (lf 9150539929242110165056) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 1098955282677432332) (lf 14564270233) (lf 14564270233))) (node (node (lf 3020005387) (lf 3178789) (lf 3020005387) (lf 3020005387)) (node (lf 129205167038635) (lf 6862945483724127797272) (lf 129205167038635) (lf 129205167038635)) (node (lf 7084410014100092207262) (lf 950373881590972452) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6778560549) (lf 7674728318260832927758) (lf 6778560549) (lf 6778560549))) (node (node (lf 5436219409) (lf 3424585) (lf 5436219409) (lf 5436219409)) (node (lf 1071961176664227982) (lf 113261375242286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 57729796874249) (lf 127557509644348) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906668716) (lf 90163980468260) (lf 15906668716) (lf 15906668716))) (node (node (lf 84122774184073) (lf 3473791) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517749035156) (lf 7822194198753371848744) (lf 99517749035156) (lf 99517749035156)) (node (lf 5436416017) (lf 1044909887320358920) (lf 5436416017) (lf 5436416017)) (node (lf 8121147447) (lf 1099008062859935786) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 40133852274697) (lf 141304358969537) (lf 1098982770468175932) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 95667175669776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362575917) (lf 129756533161992) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 1062963870664622092) (lf 1728667) (lf 1728667))) (node (node (lf 43432789794827) (lf 3260715) (lf 43432789794827) (lf 43432789794827)) (node (lf 33538393350181) (lf 7084387477402337886232) (lf 33538393350181) (lf 33538393350181)) (node (lf 8657575997) (lf 1098994318696153126) (lf 8657575997) (lf 8657575997)) (node (lf 6912794663) (lf 765693304540315668) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 3288670225) (lf 116560447045686) (lf 3288670225) (lf 3288670225)) (node (lf 128107132035209) (lf 1098994320709419076) (lf 128107132035209) (lf 128107132035209)) (node (lf 1076488969238724782) (lf 7674728330355460833316) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12550627467) (lf 13087473688) (lf 12550627467) (lf 12550627467)) (node (lf 105015642841255) (lf 7084387486198430908456) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 936823494652952584) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621024313) (lf 107756703416368) (lf 70926621024313) (lf 70926621024313))))) (node (node (node (node (lf 1204363) (lf 1007723) (lf 1153049056546455600) (lf 1204363)) (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 31339772715033) (lf 6862999539014284247086) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 1062930885315297292) (lf 581655) (lf 581655))) (node (node (lf 110512261111941) (lf 3326217) (lf 7674728344649111994430) (lf 110512261111941)) (node (lf 57727112224777) (lf 7084333429808762830864) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638307647519) (lf 116008006647822) (lf 34638307647519) (lf 34638307647519)) (node (lf 827427) (lf 747675607495917582) (lf 827427) (lf 827427))) (node (node (lf 113810124955783) (lf 3178809) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189316623) (lf 136350046027806) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704818693) (lf 15839420464) (lf 5704818693) (lf 5704818693)) (node (lf 136904835915945) (lf 9003056024455457079316) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 810731505810817156) (lf 3408241) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8929061900174174208146) (lf 139651802185806) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 182524299477004) (lf 639585917635510280) (lf 182524299477004) (lf 182524299477004)) (node (lf 16577896691) (lf 91263492096038) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9463472261) (lf 2089087) (lf 9445831941913494585394) (lf 9463472261)) (node (lf 125905692598437) (lf 878297596123529256) (lf 125905692598437) (lf 125905692598437)) (node (lf 94300641436780481776779288) (lf 7084387493895012302902) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 5973385241) (lf 801717702841729036) (lf 5973385241) (lf 5973385241))) (node (node (lf 80396297311661228071944203) (lf 3375385) (lf 1071986467645800528) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (node (lf 140200686117039) (lf 1044951121959649300) (lf 140200686117039) (lf 140200686117039)) (node (lf 1990891) (lf 7674647253467540111374) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898505) (lf 3408193) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971431) (lf 102266124582956) (lf 131403384971431) (lf 131403384971431)) (node (lf 98531217785703672605851654) (lf 127557509644344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 90163980402724) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 3219847) (lf 12282159251) (lf 12282159251)) (node (lf 31339638464533) (lf 9371765731446508404766) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074416656526) (lf 747672308155727880) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 136905641205973) (lf 936842186350526506) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 9597689991) (lf 2105473) (lf 1071971067906097208) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 1144021520621748288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1126004372998078634) (lf 950336496316022792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007699) (lf 936825693676208140) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743109) (lf 3309861) (lf 95117487743109) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 6420241640352802766872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9371810785588483047582) (lf 1153037514090479652) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241445) (lf 1071986463216615438) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3391821) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189333009) (lf 100067638165556) (lf 26941189333009) (lf 26941189333009)) (node (lf 99135754527527676485877768) (lf 134154579509308) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927727) (lf 1071946878650089508) (lf 7449927727) (lf 7449927727))) (node (node (lf 118757524684948) (lf 10939924496) (lf 118757524684948) (lf 118757524684948)) (node (lf 1098977826827436180) (lf 7084333443002902364200) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027399313) (lf 801715504221143048) (lf 14027399313) (lf 14027399313)) (node (lf 16712130791) (lf 936846584397054000) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 129755525972028) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 105562780467216) (lf 1384489) (lf 1384489)) (node (lf 35738356244535) (lf 950350790235832332) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020867216195738) (lf 9003056020057410568204) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 81605370723237347941498886) (lf 3457327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 95119232770189) (lf 9150449835259330035736) (lf 95119232770189) (lf 95119232770189)) (node (lf 96718788228421268288241712) (lf 116009885728810) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638257831) (lf 936830091722620948) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439284441139) (lf 109963645616186) (lf 32439284441139) (lf 32439284441139)) (node (lf 8560226109437932765320) (lf 1098994321514725456) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944145) (lf 8781587017975575740452) (lf 7449944145) (lf 7449944145))) (node (node (lf 4228112411) (lf 13087522846) (lf 4228112411) (lf 4228112411)) (node (lf 135801968418983) (lf 7822284270745919422504) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771093) (lf 7231979435594699227144) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643491687329514818043960) (lf 130849266171952) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))))))
set_option maxRecDepth 524288 in
private def p40536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23d44408887114624344458dab079e37842248833070a383c1f183e723323712445cd95017237543cdc0332329062e6398dd5087e2f4c7068bd9009a36ac0288e050bee2f5c7038df70a1a00ac00a88331c1e382437284f1044e2fa41448dc523321bfc397872d0a9a1fbc290894b129a062c443888b1bc224c44d583f708f61edc700879b088e1b2c39f8dce97d31d4c1228b2697af013402882a30fea2fa41228bd697d32fa48a08bea97b337dc70486e51baa13c421f822717b2093c1808dcf2232088c8c883cf1bc211248b388f1110224b423d51998dfe09ec396806d00de202c4038638a32345a46ca8e0917b20c046e780b9044644646ea8dab00664644164919791e222044519195829a036a8c9c06b0c71464670486e5231f1cd43a6518d80de18e28c5c7450df20d0c8c4c8510ee9461e37c872ea30b1be43965183933626aa8b4c04922d22f628adc5110a61448609880e297b3089c8ad4bd797ae45045ec418b82de1e741128947129a22044458909117a26ac1c387b70846062a5e9cdf722422f4c8b8c3011c1145be0348278a2bf22948a9c9bf120544d67058da301961dea5eac6ff1c0d2f4e89086e9087e3754113824b049a0f541e8800f005636ac6f48de109e208945ea847b17a624b4189888122be24246e283e722ad2f56113844322a52f4e112816f08f624b44988881110e242445d915703120f9420f8e0117a22f4c2588bd4a2431ba421f8dd5044e373c11191192242092c12683d1009237a46f08df71b2a13c4224914aa24338246e786e9044e37dc8908443089237841e8912d0022093a890c3051b2a37dc88c8dcf044610fc8908dd4a233373c6ea9107063244640348da2a243452c2788de8a233373c6ea82270626441c18d82790e0a382a301c227223111662248df6887f37dc8bf843f02f245ba21fc459087e110c1d1822722e1116e4de88e288b30e8c1138223044a373c6f091831bd2448411f8df707760ef46d58e0d02f244b43d182d505ae114422d84590c0544866f483a3044e44846d5804d04a21ba489a51838446373c1d182271c121b94180824a887f0e8c21f82271c121b94127804d1bee45be8b78daaa303089c02886eb049d239e44388e6a23f089c88f499591f622463558891132910fe21f917f9bc245fc6f448d39336234a8bfc3a51bed16e6289806b0b721c0c2a5443f8746089c8908dab009a447c21f8de8a2e71e243ba88511c1d10fe8908dab0746089c21f90d50f4644d670683bd1bed10fe89a91731b9e08fc8908dab02f2013413f83a31baa0f8c1cb917522ce23c4440891f1bee0ef42788e0d0f921fbc21f81c9033d45f63a6917b8e761cf433f51798a4238128b3d1671ba945de49c84a90f0220fc7048e0b0e721dd28bacdcf22ea375289ad1211b560e8c89a5175a20e0c5c1fb8e00a26b05e41138399009a44d28b9d1211b5605e41d182271bee45cc8b8d12d22e145ce6fb823f08a2116c22c82d505ae45cc3d19170a2e737dc1d1860322e338341de8de88c07089c86a8179009a31cc8b885150cfe180c0d351718d9600a413986cb00521fac0e2840ca2df0eec6f4516d844e1ba43d1825100220e728b3d16722d736548b4c3051c11459e05c82ef0589459639c8e08a2c723948b0c9bf11e5457e006800f04f21adc171515d888e37da8add11d0499456637f872ca2af05bc1c151558e6a1d3c7045153a29a0b928a8d13b1c11243e445890ea29f0b8c8a6c73f1c11452e05c82f508f60b1489f892ca29344fc45151478a220144375852ca28b144402886eb0a5d450e28880510dd614c28a0c64b0c1944fe4de88f0a27b20cc707513b8e7e1d4289cc9bf121544de112800700aa0e1c1f1827aa26b069c0cf81bb0c9a078a899c007070d44c600b82e291572624455512f8d02182a896c7a3073d44ae11380510dd60932894c04901c1449e1f38de8a24b26b446d51238e92034417251219bd20eec6fb511f84a244763728e08931f221c4c786aaa2371d14171511987320e6c00886b104a1445e34086470d1d1d4e3a986af0ead4456111805b06560972462c9d1118904b631188c9136a25f2095c12b002e04b2578c7a307a21f32557c5d10baa17245574ad58866107421a8ad49563108421b8af095472a8c3da8ab0a227174438990baa2230164377825c98332f6438b8c18a21f0aec15986df0e554436068867ea2171e8c36d87c6a213033433f4bcd81961cfc1734bad936626d44a047338e662eb438a8bcc92b326944ac51079b8a375418a8dce975f193c2ef868e8e671c5c3898bae8e631ccc3568730a20b17ac3238638a2070cfc880c7450eed43fe3a382e2a1fb119487dc82d10561b2a87cd0e7041e16160f880288aff1614313857ea1ef144430286e70a611d063a187410cfd43d632b81e0a1e7195c0f150f1938a25c2877c1f101a525b62c885c29127224c4b650ed8bb215042e050eb8a8217642de50e99b7e37441488dd68ef71d1417347798ef61adc3bc445f8cb2078a0f2c8cd131627620edc1e50c56076a22ec45f0cfa1172873c1bd03de083a872c23f0e4e0ad2871c34b04f9438636d872aa1bf07cc10450dd86fe0fc286dc64508461ff286ccdab039a37a2063c0c3018e19fa86bc6c30d5e0134128432f84460cbc22382c6a1ab05e41ce50d3843e08d2868c04701c5) (ReplayFast.packedGroup 6 0x10fc6ea8e0b0e6e1a9454c8881114624041bd81310c06222c60746039c1637545ec91071bd2062c16186a50eae09fc6e78dc509521cdc54c888112020dec09888a3087e1164301888b84820f3c6d580e111152a6611188e311e20974443c0050591180e60684b70962180a352d19b1ba90b0e2548de917b2441c6e28dcf04461d5c0c5827f1baa0b0c70587370d4a097400282c911e2220448084f917b2062c883875704fe37541bd8e09060a05346ca46a597b2373c705873704461d5c472888311e6221a161c18b047612a415d8de917b2441c6e28dcf044609fc21f8dd50df20b0c1f1825b11c623944408883120223cc8b384430d4a368c70483051bee365454c816509e204dc25b8aa08d4b0f8c0c5823b17b2441c21f8dd5044e0d3460e84f91842006425d9171073d0b0e5ec91071b9e088c3529167183e0b0c8bc4c1f844e062c11d8bd9220e373c11186a522ce110c1cc81791b560aec37c8de90eae09fc6ea8e09060a37dc6ca803309e2307c1bd915f01b522964df88a4983f11645ec9107087e37541138131026e307c6d146a583160aec37c823b095237a422c8bd9220e37146e7875704fe10fc6ea822711e223cc44088831202239488a8da31bee13c41bd8131183d12a66f48bd9220e375435084a922f223c444089010d4a466e2788df6a2f32f646e782230eae221e44382c88d4b37a46e286a507d238041f38de107c6062c254823b0dea382c376845917b2441c3ab827f087e3754113837b026226ac60fc34d1842307c00c8125098212cc3ba86bf0735307e8cd83988d4b12a45ec8dcf0d4a221e05c916a8d4b062c254823b047a371437a8e0b0dda1a9435086971bd211645ec91071b9e088c3ab827f087e375411388870592378447888f31102220c480891f128e239412c800100aa016c6d18c1d1c0213ac60f843b087236ac3f781c902f2069488780290be615342889178983b11645ec91070eae062c13f843f1baa0d3460e84f906f6308409884b90249307e0c08bd9220e373c111818b04fe1d5c35082c911e2220448f8de9087e3754275919e8d3f084421c44a983160aec36f8dc50dea382c8938e0888b312a460f800f17b2441c6e28757031609fc6ea8de91bee13c48d088f111022404496837b0262116437a8e0b0d3e368c09b80eb1b29449e39c874e8d3f2f646e78757087e37541a6869f1c01116622c8de1001e089c254818b05761b7c1288bd90eae09fc8d088f11102228c1e78dab224e37146e791151b46030444551a1a24e307c05a8bd9220e37146e782230eae062c13f82c50592457435087371c024454899ce0b069a368a893c4a9016a2f648838dcf04461d5c472888311e60b2439a911d1c11116605a8bd9220e373c1118757224e239444188f308b20b12893c0b5110e2f648839126910f2f648838dc51b9e088c3ab818b04fe10fc35086a3059223cc47a8883110e37a4472890d226512a65ec91071b8a373c111818b04fe10fc2548de1234223cc47a8883110e239448691a50d4637a4899c3e7226609628d2cbd9220e12a46f091a111e6220c47291279b8a373c111818b04fe449c12d51a393a226ba8d0cbd91b9e088c22c9166895312a4704493991ea239c88a44a9895237dc0c5823b047e307c05a801f17b2441c6e28dcf044609fc11383051b2a24e412d83e3073a467635f874c9273062c5ec8dcf04461d5c13f8dd511c623944408883120223cc8b382c9088e1cdc7008e0b069a37a46d184f1223d12a66fb8c1f016a2f648838dc51b9e088c3ab818b04fe375435086ed0dea0b2470588f111e622044418de9120224e4278837b1c120c1439c8d95026e368c08d834d0ee6380441f844707d212a28a8c14d06f5307e6f4818b22a208ec5ec91071b8a373c21f8dd5233a37841f38c1d1bee11242788c1f184212bc22e519d8316454411d823f016a007c5ec91071b8a373c111875704fe089c8d08df723460e641cf83e30d72096c472888311e6467416487371c15468e0c5823b047e02d400f8bd9220e37146e782230eae09fc1138443058a23cc44188e504b644541f18da3073a030435f874d061946860c59151047608fc5ec91071b8a1bb437a8e0b233a37da8cfd0d90871467600f8bd91b9e10fc6ea822709e230848ce8c1f07320e7c22386bf1c0212ec3ba519d8046007c0fb90fb08c612bc8cdc4b5073a45c635f8774a2a32f64883915090ff21fc00551518eae2ce28a7c33d00d20b8c35b827ca23f04dc1bd4bd99c12062c5ec824322e244ea5ecd17117b21b7c8a84bd9a23e062c6ea8e0705760cfc5ec511fa2e2089c8a79171223d46660fa8460a3231be48c4516984420f9c1c24c7386262fa402d8e0118e609728a0c8e3137a24041bd511f801e447a88ec6e50e9d2a666ca843f1baa368c0b28137063e2a6288cc9ad12610fae110831304b609741f5805b1c020d046d14757a23a1d5a639c6f50686382a5f4c31304420fa412d82590dea016c70583451b452f663c08e0a97af012407447578eae38225e9c7470cfd1d5e1748756935705046d1418b9baa089c0c582e9223a09340248d9505de45446e7494b818a03a2367c9bd12111a7e273844708f5062e6f48df717a6383421f822718e645a46ca8e090dca062c34c869b0d3e1b3c3698e071c0a44ac8c083011b9e446405c82c911e2)) (q (ReplayFast.packedGroup 6 0x37a46dc821f1102373c2568e0104c237da256c32f1b8a46bc5ec88d7137a37a40c58db91baa0a544408dcf1532382c1599107147e2f44471822d043e0c2439c84ad04ba1bb437787751c0e214442986d90d961cb439787a30caa2042256c4ad1b4637a40c58db91baa0a5419782b3235e22048838bd117b20c1c0608df7147e23744cd88bd045a015400390d902f2011c0144881895a469c6d144ad865e3714298919b235e2f6446b89bd11c637a40c58db91baa0a54116821f063e45ac02d8dcf04ba220c37a86ef1c02382c70387450ef646440628e0f1b2a13ec8d6432f8a6246bc5ec88d7137a23c4116818b1b72087c1978e0107ee12b460680eb17aa0b9c6d18dcf227a382c3828e0904ee469415e44ad865e38048d78bd911ae26f4478818b1b72087c19d8349068e45cc6e7432f8a6246bc5ec88d9137e240c46b89bd11e237a40c58db91baa0a54116821f09d612b41f1888106f60cbc6ca81371b462f541a5833d1c16373c39b80b905912f5603491a1057a09d2197d1af065e37dc4418dcf1baa14c425683e3110246bc5ec88d7137a23c4116818b1b72087c2238bd5058a0af405e91a11b4546be6ea818b1b7226ae17b8df6865f375429884ad07c622046f484eb031636e414a8bd911ae23644de89bf11e2240c1bd89ab1b9e46bc6d1834b065d46be0a08dd4935714c411691ae895b37a46ea84eb0a6208b425683131356373c19e8da3235a36548d7d14d1c1146b66f4818b1b72375414a91aca29b1cfc062830305c926ae25683131bd23754275818b1b720a541758bd911ae23644de89bf11e2240c1bd832f069626aa197cdd5031636e4175832e895b37540c58db91106373c1758bd911ae26f447884ad065f382c1978df6895b38243828dd51106373c18b8de909d6062c6dc82eb052a14c48cd8bd911b226fc481892106f610e446b89bd126e1ce43ba883f042212b2441cde91baa13ac0c58db9052a220c8d38da3229a03146ca91ad85f204dc5ec913506f54536298822d229a0b9a8d3c531045a469a89ad15311b1220e2988dd5045a0c9419191348a6337a40c58db91baa110c4418e0109d637dc1dc82f70a62236c4d6893108f5469636c874ca3431bfc8d051758dc21d525eccdf70a6337a40c58db91baa0a541dc85309107110c6f4818b1b72375414a821f08a2373c6fb82eb077214c446b89bd11e2220c705831b0e6e0b1a441cde9031636e46ea82951bee0ee46e782eb0a62235c4de821f17b20c4c1a488831b892f666f4818b1b7237dc1dc8dd51b9e0bac14a853111ae26f44788bd91baa062c6dc8dcf05d608b410f82cb058e02f4883917523492a86067867e81d708b455040e781ce003c0755119a232236a8d5c6550c7146a632c81e0a2631c143a2913104f9469e5e68e08a34b1c146d191a180d209f28cfc63703c1466e6f4818b1b720efc1e08dab1c1a45961169164a2f31b9c3e451778e0616f254cc73715312f56116818b1b72087c5ea8277003201a435c87050742368c7058443017a1cdc19882cca2e7382c6d1913d8e6e0cc405e82c897b31cd489e4bd597aa37a40c58db9077214c446b89bd11e208b413c82750e0a0fdc5ec4bd59bd208b40c58db904fe0a745ea8278a27b44f47044531831636e410f8530a2d7016c195821f22d6097434b86a1046645548af516b843e238c47289bd137e235c47982330d32457a298c997046238342988e08a2cf019c31c4933933624ca8b2c17907a644b28afc0bd06560b2254cc32d0dea2a6286cc18b1b7236ac01c8de9077243640c4426187d209828aec6550e52204a8aad13f11ad44f63a686ad0dc21dd470688512279308622d88d6983f05e4023819e84c30ca422382c7058a1a8400282608a4314342fb8520983b087c17580bd058a23d44d688db0471303e30081a6981b08b435b86bf04fa00641d04bd99c163804197c737065d2206116831311022a8600b801f04fa1ae41d04881862608b4550827d003201a41d08da30d7e0c644404aa186261adc38282e71c160c6c6e745318dc2062c6dc802b007a00e47028dab0a2218142984997843e1b541e38232921702dc09b80da910723c447182c7058a1a84002825c91030b9c6e748178c9218e23abcdd5052a37a2352c3a71bd112a6037827a8587013c87b418b844e37540c5827f0eae2f646e7822305860ab46f48e0709521a946fb84f1102e3804223916711e223cc440888312020dec3c08e0b1c121c141828d95026e368c034834b21c60f8c8bb4817895245ac6ea818b058612a41568e0717b2035418687811c161c141a4873922e51a965ec8dcf0d4a3752407c80f0c52205a445c9ad132d1a9618b8e0105862f646e78dd50636382c382831303160ab4703916522e5180e0fb81f5005112a66ea818b05860ab470387811c163824372912688b3088c22384e7229510fe02a802885872f648838dc51b9e088c3ab818b04fe10fc6f484a9058637841f3825b11ca220c479890b1bee11248b486a7058d0b0e2548de917b2441c6e28dcf0446062c13f82c31c020fa412d88e5110623cc22c915d22cd11660c5827f17b2373c1118dc5220e12a46f482c31c020fa412d88e5110623cc15d86df0eae45748aa82c6858738240c582bb0dbe116439c82c30ea1116616184a9031637a422c8bd9220e37146e7875704fe) (q (ReplayFast.packedGroup 6 0x47d631d91f4a51b25dc4e54dcf9b9e257a945c6df0e5d4a260dd81e0821704140858028a50f18d42c15285880e20da941c87d0d214a063fc927f9362270e4e289c3106949f61c583d6a4f726c43fc520f8336483a5d6cbad09fd475e11391d6a4f306040ef5277927a13fa93ac37509fd49ce3208719100149c64da8956939f20044d789d10d0a273c421490d935a2432937c8230d0a125c3ec8842a4db1f8440a526b8be218e2934c169040e022404a81ef0b0946fe2a085db237d499e21092658fae2002931c5190ac1498626984a8a4bf03542ce4fa184aa3e8292ec96512a517ee2f285faa4b721cc38a901ea167146485952598a6a157a92bc79924ab26cc929c9b51341494611383d8a49f1f74408524d8a321562923c3d9248e0f6a446c00b13122232916c4c72459492e36c86caa49317940c085fca48f013412652458cae028c0b58169018203a40258047248715f4920c63503b948fe08a90eaa46720043b09233136d25de4c58976a47b194c348523b80d604a24b2c9d112c948de34287d5246d44ce1159132a473128491252378ec61e5c4239235a2362672919c797134726944d152318c5618dc408522f8e2a2002916c38b153148ae3ee8856a45313344845227836e081c0f181df020a489a874cf97054e43a2913c19123f1489612a83f4a447275c47fc9a511fd48863fe8407880e270a49fce07127d487e23a8fe2a43b47ec3fe521b833a0654014521983e6083a90bc7130abd48562b48638880f27144d84405880a18dc2035213903647fe2f2863d0f5a47fa908c8210f5e454e237883691e723cc8a9837aa41f06ec906c64d03bd482e337867108c148262f287ad0bf914c62638530a40f16cc09552058ce245ca901c4c721ed480605190f2a3ff17f48fec9771316272c41a51fba1e226c28fcc095011200a28fbc7b10ff9245e22689171253271449451f58bca14642fc51f3903638328f8c03f01c924564e889148ed71dac8f651a3a34624528f7d11b135d25e64e889790c4547b63f187e70d95250e4a28942a3d7275c4b5c9a512d547a63d787fca1bb1f5c20b90dca18f1c4c86351e790ae479631b8208a3c7133486f51e18c821c4c40051a78d0a12948d351df87160f6a8eec6ff0e5d476e0638028a3b31f8440851d78dbe092a8eac4b923aa017c10651d5897245fc47181ef0051474e25990dea25f17ac89751d183e2081a8e7c3f1123326d448c48c1936a23028e6c7df0fb61b2a49ec93d139d26a64d689a8a39713048e4c8570cfa08228e3c827104a1b2a8e2c01f01d1470e1988ffea38320a4266885ca37f044c2de51bd8a6618e2445c88b0e35182e2f5860a8c0f17ac30351bb82f20e62059c1c10a8a18e2058c0b1001a02ca8dcc6f9236f1b6439751b58ed61dbc36551b38f761f0436551b1871611728d7c82108da20da8d6c65903bd469e3b18844a33710541f8517f897245ce0e18208a2d719645ea4d9583e20414103491d928a24724b8cd9512e144ce39f82e2a23727444e751078fc2070c87bc38b0811436634287d90916210a706c6850fb2128c4214e058c961a047024e0b8fb2122c51f4e098a82160a703c9c5138525ce4b98837136a271a1e6c37f0799381643d86909bc315846eac9711b9f27144aa4dc58cb22f626dcc9b512e536ae26281c321bd28fe342881b10ca28fc4218da3938636564e289d298e720a43ee8877096a215a5f4c65110ae19bc3484bd9836e077a5eac1bb03bd2f463338836919b262c466493d93a224f254cc1bb0fd2102251fc8651357206c41b4909836e437a478c7c30c962042471c1f1041108d601e823491b7164487548c3818a0cfc88d48878102220e47189bd11291d5e38487070c711b363a287748a6320a4254c7e910ad0fae1148709095105f635f86c302fa0e7a015c2611bc2062c6dc821f1baa0fac01582e905d60be46e78e091b2a1cfc062869f1b5600e41d9816f0a621b3411b88d7137a24241c4879d22ea3832366cdd5031636e40158e0905d6373c174873f0d9a1d3a298cdd5031636e40158e0905d6373c174873f053214c234fc04701d1129e16986ca865f262c461402b91061d5c1f58dd5065e380418982611bc2062c6dc8de907ca0a54275802b11ae23644de89bf126e248434f84a6910709848bf4881818a03823abcdd5065e380427787571bd1214e36c872c8eaf375418982611bc2062c6dc83a7052a0dec89a802a8d4b1b6c39645319c0e12b636c875087d709846f0832f1c0211146fb432f865e062c3ab8db8865f09846f0818b1b72087c1f58dc506760d241a38dd51b9e382c6d182eb227a23d44d688db065d0fae6fb83eb1b9e09846f0818b1b720eb417883eb1b9e062c6dc802b22d6235c6d189bd069a2a6470543eb84c237840c58db90686375470586f507d6238c4de88d7135609846f0818b1b720cbe352802b831636e410f8231046600ac01e80390daa38146d590f71c1909860c58db9043e37a46ea8295235e2f6446b89bd11c60cbc6e28261095a38042988dcf068231cc6d14531895a3804130832f1b8a14c48cd91af17b2235c4de8de9031636e46ea8295153245ac89944ad84c20c4c1978dc5235e2f6446b89bd11e2238c6f4818b1b72375414a821f07d22fa412d82591b9e1a84443426183160cbc6e291af17b2235c4de88f111c6) (ReplayFast.packedGroup 6 0x26e645089b8a70306c48f987d90c4627529bfc6db21c24df635c87c8a6f71b9c294492b925627329bcc875249d4dde3d087c8a6eb06e40565373882e1ff29b8c82910b94dbe3198582a6db01cc0f1536b8a8216ea9b4c1bb03c54d9e6ca89d0a6cb1c542168802a6c7198c2ce5329a65216629b0c34522014d7e05381daa6bb16244bd519f8c52467a9adc04b0a554d6629a92baa593043c014411d822e0474014494580d225122c6c71924cd162e2c6858b25914d5e05081daa6ab1f7442a53538142078a9a8c3970f4d49063139240a69f1f6496d534d8e4a1b2a857c519215d442e1eb910b07c14d2e31b81e2a69306dc0f15347a236259440d8761108218742d653458eb221729a1c06305694d0628b87a90c0d4cfe2698208a67b25ac4eb88469bc314646f085faa67748742fe5339809614b299bd1fd0bf14cd634281af0fb222844ec8840a667169c8f58840a663452c15e532f81820392996c64f0d1d4cae2ce93298cc620d2993c1870f6a17f2992c1c30fd2134c20453238fd2134c42e532190da206c986c7d526194c7e2669318a63b02ac98dc019033d4c664148856a62f27540d78622a62b17cc28c92f721714c4e4b588caa4931ea492453118ec62112987c81b10814c363b08840a617011c0705309899e4b0a983c7e5071e1e9a16cc2d908c544463239110a60b25ac2d5530390361f5442053019c1a47bc86d488f8bca160c2bf85330a2e223c87885f8a5ff010405552fd803e067a97dc6db21c24be635c87c6a5a715846eacdd50bf14a5e0df92d2912718fc2f281ad0d0e1f5c86d89af136225e48788533252e17e23a0c893139516de3a085b70b2549962119264a5ef01142954c1d838a307297ac10911b54bce10586370cfa2172978d1eb0b4d4bbe28c85fb0b324bb64b08974a5d7072c6f652e9922a4372973c5ad23d62112972c5a70f1e4b8e44989a69b9f15646e78598a5c314d490b52df837a00a296ec7d525b7206c42152d9840e07cc26c52d78c46275442452d58e1a204a969c38d02fd4b46373852c8fa347ec2fc47cb8fa21ac43e552cf837a05fa966c70504f94b2e8a383e0a59322344bf52c79046210a130c26103160f62962c6dd0a594b0e131840ca57b4af43fc52c18e26158295fc0510dd6094295ec61d0ab14aee2c485a6a5370f3c156840aa5330e2c202525b92ca169a91cc6070c1606742965237809e14b2909c7630942211a8eac2630809469e3b085a6a2bf1ca42bf51579036469a8a7c7e11025452e02080450c1144de0e2913180ca18e2888c6810d19438e026860c983b06fc0144ab18b9216642d3896512b927463269298938b219c91b49bf838647524dec319183926d611491369367088c8a549ad86ea496a4d2c7d92471266e4339212933308445604459862e11624c9c3c9253508d636b8234932308ac8a7498d8442457a4c5c22b226126262198ab0930f08948ab49858526444212cc22104b1251611490e2870f08941c34385844a0e121c4c22507110e0e112838284bb088412e425b8442096a164c22305910b1611182c48597088c16542c784460b1a166c223059908ce10f82328473087c11c45a98d0616a22fec5e50bf917e62f285f890871a1442142038d0e080a422c68510892106342884090931a1442445ad8d0616b22d3c6830b4d16ae34185aa846f087c11b4231843e08c2495c945125525f64c5897c9143262c450495b9316256a442c9ad110922ee4d688ba913326b444c4923935a248a4a4c9bf129124be4df892e917326fc45c48d9937e236205fc9a5017d25864d2896091df26944774623936a188a4c1c9b5136525464e2895092bf27144af497b93a225ea493c9d1124d23f64e888fc927724ec4cc494f9276253a46ac98911a922d64c488b4913b262444e49259336249245ec99b117926064de898090ff26f443f4937937a24da457c9bd115d1aae4c886aa93032634355497f93261aaa334c9850cd125f64c3866892f726043344951930619a2311c97d0c4522864bf8622911f25ec311453f92a214fa05fc8a1017d002e447800a911322240054885910a002a12fc22104bd4ae60db8208908f1a1442350db8fae436a936c65924d946ee11691baa34308a48d0513d844644f28b7c22922dd230e11588c2979b08ac5e64af18dd22bc2896c22d225945b61e8916ca2071c1488150ff845643fa3bdc22b0ef509461138250849f089c12745298a2214a2297c5110a5d1e9e2f787a682ff17c40bf424b844e092a126c22704990926113824884f708a413d427d845209f216fc22b05bd09e6114827884ef08a413b4275845209d2307c5eb0c1d18262f586088c1b17ac30645938a2a164a295c5110a554ade06190d08a5b1444296454b8a26152a173c22b05cd0b8611582e085cb08ac17242e384560b8a1cfc22d073d0e8611683a0873b08b41ce4399845a0e621cdc22d0735435611690d4a56b06ec22f514d84564532891c22b22454ace3278690a563194434845438a8618e2957c111255b07cc264820aa55747bc3fe52a9807e02a2953c4d324094a9636d87c725471ae439652a1835e0fd294fc63703bd4a762a08638a5370f0c1e58f56a533077c0f1819323f14a5e28b857ca52b15ac31c52938bee348a948c66d0d1d494e05181b721e5255e9298956a51f272c4b1c98b12c5)))) (q (q (ReplayFast.packedGroup 6 0x1cdc9e954df8dde0972a6ec0cb0ef5536e0e68ab4a9b302f4a6bc31927a74f4c1bd54d58e0a45baa69c03504615346034812ea99f1c541b084211fd5533632c881487df0eec1df8f6e87db0fbc31083eca9970a6414f8dd0a993195432c80aea98f075c9fe54c581960cf417153a18e721c142d993a0a98700d486954c18ae2451a9e9d3d3059152fe1a282e2a97b02e418a82c89e0752f478183c51e9952f61d783ad1dd952ee25e8f32a97321ec28554b78ece2112a5ac7d510ce2102a59c7a307391ee635c87b921c152c601f815928dd527639c874ca1df01840eb949c8233046487752dd90c24b722b9c5730dba011429750dd8c764372a57c6d90dc22032a56c177019200a29d9c823276552ae3b091a70fb24cf2a54c64d012a06640ee54a785c20b9c06283108e4b1c9440954a58f3a45a2a51c0450dba15cc29654a18e7e1b94180875097af0bfc5eb549f8e26289aa22c7d5288951fea3f8f5b1e560a3c6dd547fa8fe0a0c14d8dc6a8ff37ac1428fa29f9715343954dbf8e2a2cba5f2c71317c936be6df8299051a0a946d74dbf9f960a7c1438dbe9f9751fc6d94fc18022038a79bcf371f963da41758ffa9e6f3f0417682f71e6d3f067a282f11f814f063a293c098332c8c38a8c18a93b0104057549b803e0e72a4cc3e102f20e82179ce611ed60bcc7e65497a92e0bd417e8f38a92f38f41788e28a92b003c00f81a0a927003400c81a0a9230a1c1468f3ea91f07e433f548d8086522e372824ca9130cfc13b54878dd2092aa42c0490491520e19f94818e8a0b82a3fc2931e4551f600f81a6a8f7011c0d349458e0a2512a3cc6810c8e1a42a3bc6fb0fd951d60278028a58f1f549635473823e04640145471809651be06080e2a8db0314071546b8452089c15b54698e1a50b2a33c04d00a21822a32c6bb0d821ddaa31c6b500261b1c0cf87c90c1551863578776a8bf268c3ca545d8cba169aa2dc6630b4d5166106867b0c6a170aa2bc98323c1515640d86470d021a4442f91170b8a162499089d312be381c2cc934110694e262c487610b3a4e2442054518c8e1a04a2787a321aa5142a29c6e10f91513632386810c0e513430554518f921b9c304544f8c16181c0bc944d809e067aa25c66f0ce2118aa24c2cf0611511e430881b288b1ff48f78840a887003407154418eae09f2a1fc635038216f4a1ec59100514bc625092f0a877011c0258608a5e31d9c29a858925e22122085d425021550e66e481cb1de950de132834e8217042c2c2d425041a082c0e08584a3db47b442d5435820e04340145433812e022c01453eb80924faaa18c0c102511dae42b876b10b150be0f9820aa85b18ac31a8580a857152408785bca8531b448698c2104b9509e0918b9aa84b07bc0de8208a8471f641f8542187620fc2967c1ef259d245e0f4846f1042245aa0fc4b3041550763fe84071079506e0f7867ea83300fc07154178b1216aaa0ac2cf08b942ae43690aaa5bf070496f51a78ba2162429a91a69e670444105491786fe125448b8f32a82717743494b038c7a190458151e590f24792a08c7d70faa2deaa07c4bd022208328f2d1e50d2218a431591ca937326e4400540d86222f34183540b8c9e177c2c151e58ce219bc26091e50982215aa04c5df014a193c2c154078c9e177c34a54058e2630daa01c82110714f0e091820a9e6706c4799538b8b2619fa818c37f092a11bc8185211a786080a86ec51927153cce24a90dc9e6325f44e54e3b8fae4f5a71cc82710b9244e89288a6879b244c1e64e258c561a42711c7af242138867108e251c463ef417e8e389c4b0bac17c82f71c75388e17882f31c8538867108f3f1c460bd47984e219c4a388417d8f32a8030bac17b8fcca7ff0bc47fe4e2585de0bb471253fd82ea071a9fdc04d27f31ba412853f7822a05a296bc53525ad4fd68f7880095a306c40d78ad08aeb15d42b38638a7e71bf437d8638a7df4fbc2de53f18ba237829f7c34d0b7547ee8fd85fca233446411953ed8ec60d9c3ca53eb8dca0c1412853e98a3217ea9f3d28d13554f963d793e390364aac42150ff88c243fc22e53e1801e0b8a41dcdb9138e20ea9efc0bd06320b12899c30322654f7625893db859e118a9ecc91d13b54f5e31e93d58f5a4cea489c97712250f3623783cca44347bc937400b912201740055211a44248428e7c7d9239e27529e9d16112054f4605381bb21e54efe9df857a835312bc1c5920a834706a400881a2a79f1eb43fe53cd8dfe09f29e5c65123b14bbe31d92eea7931d8c42353c786ce1d8c3cb53c5819600a24c8c0cb13214f0e98985ac8d1b19b434653c1818a0b8a9dfc04522b54ef628a867ea7771ba43e353b990361eb498051538f6a454a9dbc6f9238d4ed637c86db0d954ece24d9310a763012412853af84c60ad29d6c7210e4e1b2a9d5c26505654ea637093a78e721b2a927c877249d454e4109152a74b0e2c9d1c82908c14e861a58776a73f10dc38a8802a73b0b6c231539b8dfe003413d5399852e3fca3b6c76d0ed21b2a9cbc1f10232081a9b6c7130c821f5434285890a6a1d842d3896912d64db44eb865f10814e568a581daa727152c31c53918ca6077a9c7c7650f294e364e08834a71717e4976859ea713258c4ec53878bf24e168fd87f8a70720844bd536da4e2188c2af81ab26d9) (q (ReplayFast.packedGroup 6 0x41c478885f720b52efe2418bbeabb3160c2be95d78dba456a8fbc63d23ed575664f8638889b274c494844caba717944a855d1945628b40145233942628440144dbf8e2636fa6eac7610d561e5c309925b13391aae3ea9232810f37542ac4085921e1aaa000c0850002021a3fdc7fb0c2a200aae7c5d10e263782423c761108e57368f59416ab9718f438985190fa31f44401538383d24e0aae4c1bb26a551a631e87ad0bf2200c28b9468a58713443f481bb2585571e1f083d70f460e824b6c11b12d957160dc809103b9570e91a8794ab83121423695b69c4b082c10686711c4956fe3ea8491147d4aae3d6863d0faa1244adb92dd09e64aaaadec7d510461d84999446b88d60dbc27f55b1ab6220f2addc7130ba256e62c4853525c956de3ea87ad147d56d632785d90d1d56ce28c921cab6319042e889c71392260c4d18713100613e43cc55af841a082c31586710d1d56b6242847f16f556ae0e184cf041956a63d68519235e4a342fc55a78ec217243ca55a58bba1a3c313862b0b7a19ec1034bbf88fe12145df55a3821a022c0b054478faa511a9f8c63b27e14d1e4319346a73f19149cf4de18c7637825e0c48b178152f617794bca9970a74a6554a587565292909c7d9242556860de820687df0f0c1f753ff85d64ffa9d2c4c72749455e4319156a4cb1914932453f8a1e14fa4ccc21513315676434959c8c0b1b9c302556590365592acfc6f910a552263829488a98f0184a6341198b2204625ebc0c517ad2c0e3228b02a79721ec9e553798ca24de299fc1c3267d4c9e31f9326846b087c11a498b867e262a8e9c1b723a555a63239568a7f70f549fd559d90461214acc559b83764e42accc7d5108550f62e085bf0a9250f2ac6c9a30f3155ce1c58243048255ca40bc5eb102d48763d6921d0bf116de33f80cd0b6d480e3f492028acb01942b2854a95631624558558587c20f5c3d187c6ab0707cc1034d95836e078c6ca91f8a71317b428986590fba18e285bc46d280542c628885130d761acc32490b09f133f4c80b82ed210d3d767c490b7077a0f1c7ae50b7a09242641e08f6a9f1341b47c483b921313b9635d86b30e592986050872e92e71ed44b985fc949f270c4e949fb8b924e224f5c5110d8a1acca5c8a6113d61f1c3e486470d02563430449eb94c252e436080230d7600740fd89eb024e28c443689fb13c628a40788ee510f2293c51c4a659c0e26aa527c7730ec23b8a4f5d4b914c2293ca5c8a3113f627aa527c5110a261aec359864f0bb215ec2be872d014e56124fdc5112b2e1eb451649eba9721acc35d872b10da1444acb8a612b22433486290b710f21c4caba89eb14ca206c1088181106a27ec9c889c10376446c8f98a4e86af12dc1ab4a61a972564453088792b16431cac155978c8e1a0430355838d761b043b986b30e56560c51c8a290ec2430aac5c5150d82144c35d85dd2b1616f2863c5110a261aec359864f0bbe42c62bd857d014a1cb2530c6c50d761acca3c94070f8e1cac85890c714c2298c3d6886d2199431e28c8a6710da431a858c511217242c43c4900eab2b1464738559390c6432aac8c6c10d661d32ac7c5110d8a1acc32686090c0e066c3e4558d83365612532ca6114ca266c53141d783ae18e2ac5c1150eea16eaac4c7750b85561e3b28761149956164fb821113c5560ea4f8a30ab0350b48795497a8ca4d52179d49705e555fe22a867eaafb529c18455798fd255e2abdc6590bda144c3f09579837618e2abbc23b057955d6532851914d155ce202826904d6180c87d8460aae308ec1ec49578b9649644ab8798aadf04242c885bcaadb52743a6873b10a955ae8fe85fca8ff17543ca4daf9b5e51faab4c6810c11559e13184c308191816302852eaacb219486c534d8e3e4d32ab1c3710f2952fe0658745297d488642f850a9827191491092649767304c5d9849d182144ce062913309624532ab0c00d002e0392aafc04b2abb1b8c8ad555b89ba098c205555998021eb45ff5557839a2ada15cc27d0571555616f82e1001e55323a5c74b0d95554e1098ac2930b08844c255518716137aaa7c0630151522e024948aaa9b1abc126554b818a0b7aaa4c6df2a8f01241265545a2aa534aaa1c6ff04ed55063ce8388aa7f0a6417c8b22aa4700d4a91553d913223d2a9dc6df056254e6021824caa370abca8d553791be227403e55358d6e1d42a7dc213161909c616982d104e253ec13d55338dfe214aa98c34f0e0a1dcaa97cb771706125c5d1552d8066242aa95c577015954a625b8500aa4f07345605525806a02dca91c913047109c635d82710051548637f827aaa3f018c02f8352a9eb53d45e5551d893a30faa8dc6ff2a33018c13d5517a4e24962a8ac70504ed544e4558934aa2301a413a550f808202b2a86c03329f1542e07d8ab8aa13018c13c550780c609d24dec0391379541637f8278aa07015c0404bb18266015c03e4ba997522ec424f8bf4975312942508ba8aa030e3420454ff87ce2ca2a7ec8090f8d2ee6248848b090a2ee2489c91301b553ee00e86caa9f322ac06d427384e6102a601c49d18052f062518497178153de02c94e2a9eb125462954f38e0a09e2a78c44b07ca0e12a77c3e904b553b602f812ea9d71cdc16454e980b60ccca7154e780c600a2a72c1d100f9538e37a825ca9c3) (ReplayFast.packedGroup 6 0x29c87a571788ee20e2b8ad223066d4e1e31e9386ae07239c45352bd86de1e52926c5d12499497e92f83068e1f451cb81852c8c2317e44ba90f112b226c495e45e98e2a1fea2f3c829221a118c07cc7490b2503de2e485890d0e07a441091af20de27044e589c70c22186430d85e70bd22594b65896313061fe42d4875d0eb616642ce870f01ee03e44bf803711195c4e24892dcae230e2cab8570f97861eb427995b0ae1b14d46e7495b8a6a16242e889c1139625944b1895b0b52167492c80ed01aa01cc0b0570b8e264992b84c7d72b655c1e323912eae0b193c2a085d90af95c0e3718308a657257c703932aae0317541b3960eadff145c2cf56fdabb2012c2be56fb84c64a629dfc64728765a129a0c5d90a82193c9df96088ab3260c938880326821562b7cc7e909a22172b7bc7130f315bd628b80450fa21c34b0456f384c60acab78c5890b921e042d356ef8e26572ab76d0612c7e4172b75c61912a14d1633e9344918f254446356e98b1241baa15c5dd28555b9e07690eaadcb145cb71c7a92b2d270e33389c312cd5b862ee9116adbf061c4b956dd90fa51e2629c81b1042314ab6dc7d7083a1ff2b6cc6d90e555b5e2c495d2910f261402c8886adab098caf956d387c21b84ac248378f5a20daad1c62f0815043e0878028aaa31194aa88462a29b043413295a3229a0d4a495c82112555b4644688eaad9f1c4c2e88796ad9b172407d960c821f3074134808b021e152403853138b9203ec10193132c1949563fd92550f1d5b2e2c4896512f6186495d56c98d6a1b1c3e456c782d616cc0b056c580921bda9bec6ad26f95b0e82683c51ec13c0e7818f57204e0ecc78556c18d661b143e456bf8ce6170ab5ed42d03b93b8681181411dc1596e356965aad771aec36287ed2be15ae635986bb0e555ade9f9872aab131aec28986c10a2a5622b5ac5d10a3242b2b59c6b50d7a1cb2b58c6b50d7a08a4113872b05694cee31e933aad5f0304b5456ad83761032b0fc8212c3d5aae19d82b4ad53017c0924a6593a60eec53256a7881a10143f2839ea6cb1cfc17346698c4619a28fdc7b1030e47ec9b256a5809a093ab51c7152c0d5a862bb8730ad3f0d045e6569d84760f82a4cd49907b15a6e0608124ad331abc358882ead2f05e41cf56918ba2581aaccc7d52d225662b4ac6b50d861d42b49d34301260af2b48c71527e959c63899670ad1f451cacb568dab2e5a2e3cf87c90d5a1fb2b44c27504ee01b43ab47b9a58a1ee4acb5687a58a451c9a156858c8e44bc96895689d8f414c1008ec6ad0715c48a5852cad030dc406c8e48acff034417353ab81164eaab3ec22704560c1ab3dc10d04ca0d4a786cdad1e1959e611d8306acef3f8c1d78fdaaceb0af415986ff21c1589e43c9626ace71144184567186ce2712ac6d58d139159be11d8310acdb5994371867f105a1d325f2c71517c94b162b792c4acd705e423056698c7a4822b33c6d92cb6214ab32c6e30e7a1d32b31c6e5049d598639f874cacbf1b6c9be872cacbb1b64395965b8d6e1d323dcc6db0f721f22b2cc6290c561022b2bc54501261602b2ac6af0d7e1f22a29d19d28a5594e3d0882f0d5e4ddab28c05f015158f640d963c895321e425d84a8ac9f0c143a9564d8d5e1afc3e34dad839a07446d6564b839a3c5ab24c2952039591e1fb83a0ac8b101420681bf073d590e136840ca0d73fb4832878120d55906373804b22b558fe8ce80bea71b1fa442d506f90424e0c9c650699fe641bc3c09068ac7b293c96e52eb8f4658728cec6b123393c369758f0c9e233c440e58df2a7071a1c9c1563b8e7e0b82b1cc6e504a149fe93f87fca59304249645637822a059a9f2c2d508c51bde374824e87e71f549f240bf8dc21f1a042c3f107ea0e2437b8084801706c423e820108c2118c1be82bf07e602fc37b800aac6b108c3eb89831232436c1f887a906fa0f6ab19c2cf06a958c608a85beac5f0b3c1a848b98e3214643e8453f824200a202ec5e50bfa17e44bc816f0a3e017437b8189117214fab16c30901c94d0e9a182bcac571f2c787492bac4611c4160892aac472084b115629aaee08ec9a1d3430155589e25a8504925724ac2275625893a4b1ab11c47110714dce3eb9372ac43018c056561f9c0e1eb441a561d8dd21f22b0dc6e11c73527471c874ca21b20a48868462ac33089c1eb5617813e09041595615a2960772ae5c4750f5e57fc620c4070ff52f0e3d695ca95bf0d941b78ade977f12242418c4097732ee45df8bc2ac2711d43d78836ac2313fc49f883cac1f1d94b0692e30f2958363b29416ac1700340078124ac13193c2ec8e08ac0f495c400560586ea0dbc5915603933a267c88d895f26c6210ab00c7eb0a8e4412affc7af10794a662619298abfb191421a8800934f258c4d355bd8b1214d4ade55fb9e8e4ffc7e14c338f5e1eb461955f984c63074168834eabef347cafacd810f02361aaf9c23b056557c628985ed0c7151ae35a86bd0e5651aaaf7c0dd01be00a23e8c63d0fa157b61c895e4abd7189431881dcabd339042cb8fe8abcf3fa475585a31fdd57960da817eabc7189431881dea53f18a494f55e1845a08a420555df9fee40042fb8efcabbb577427984f9200557767f984f5209d576eaed84f309da13e47fa55dbabb63f9427a9040abb713bc2748fe2a0b7))) (q (ReplayFast.packedGroup 6 0x1f5c9eb8b9517065cc48f04bc38ca6177c05195d902d649142a280dd246638ecae8494193e20174946865326ae27d4373920b286e36fc4a0846d17062f0c5bf5437886610745944941ac2213fc9ea87ad12821f5ca2b8b948dcf194c88b86812ad2182c373968303b54a36241848916dd27d632984f909de13d44fa8bd12417177c051924502d6490406f95d897a34f543eb8375165e2ccc32095b293eb194c88b86812ad2182c2ef86e70f524b446df93bf2d0652a43fd8161035626bc4d880ed118a381c5e88202924f18f43d696db0b1b101c8d740f78c82163202ec9f10426184c5658abd0362122420e87d70426085453583a30d0e249c07b89f5158e18f43d68bc324fe5074b6d8ac30cce11dc4d789b1175e2adc462891521e25cd410183f507e2542c02e49f5a22e191c34085c50bbe5d5456185591341249e109821514d627cc4fb84f5124e0dbc1ba8365156e5d0455a8ab909965d0c1678307072257bc0869436924f06c4244841d0fae2afc0f48821216e0d944e089c71572231448a89271306080c1fa844f23c203b412982bf15860d3c1a98851280d27c610a861313e2483c3298bd5030227d45448a85245a1eb4b34928d14f927d632993690376483c90080a113ea2e8c59b87ad08665ca24fac65326d202840dd9201241e1fbc91695cf0e6236fc5c18b3308da10cc82349f1abf2084c10a8613159629ac3f480f70716131c9b8875913e2445c56389f524162eba4fad70f158527c62e285df0bba2b0cadc8ac481ef27d44f88abf090611b485b89cb139227344bb89a3128613fc2198ab52eaa445c563863d0f5a56a407b85f915862b1428b80a52e095d562e285df0f325d4e3898ac2abf3085430984f92bf2483c32997532b925d52ba9d20f2ea65d565448a85245a573aba9c6530376483c900975317461eb4b945753a41e48b4ae79726abf3084c10a8a6b2ea6084c56582130c2627cc4fb87e906ca0dbc55c8ab709a257e2ba9c21306ea2ad2ba8c2cf060d0cc619882ccabdb07d4af6574f8142078c15e82b303724f32ba6c09b2dab065c0ed55f984c65b542068097183a041cafc574b814205a2aa6c049018a0bfcaa682e2ae931eb48d7528da51a46bab9ac4cb2e69556eaad8408ae8f1b4411c572786ea2ccaae7c65326d22f540c087ad2cd236e44e391af00e618f4ae78b7f27a2028c5958a7d0baa5c9aba2c63503c55c9e2199726a4e710cc939574389965052adfc2d508c949f6b8989d51306274c87887d50c7a1eb4b3487fd2b7e5b6c0c0843308ee2af493e9741956e08ec55a573f8dae08e2b9ec4c328295c26b848a84ae7712342448b4eae6f1f5cb6d91e10f5a2e529ead3d516ed5cbe5a38bc316855b96a1d80e28a4b1664b72883480a714948a5943b28ce014a9acc5c726b15cb68da96f8addf098c3f484d1081956e638995b8ac232eb43fd55cb8bbe445a9b1c6530d1d45e6060816aa0af1e5c97185ac8b5f1fa40dd93710b5e18e23dcc7712df1184e30987b920ae085453c8b61222e1a042ee8baf16ce5cbc5b24d678c1245e430547b9a0ae138c3f786870c2608541098abb14f2445c3408baf2dba17742e28b6510522d9c32087130b1214d497287590eca2d3426596f926e22d7c31b87d3083a12240d894a913721ee46b3525b81b24d8cb8b4613a0ae085410984750f5e10a488b85c52e5a5bbc2ef85d914f62a0c3eb84892e56572c2c4941d2c222704309878124b55bbe23a87af08525bbcae587130f022dcc2449610addf17143d784292e56572c38989c1138e2dcc540896513061774b6d96ef0c264aeab96d11708525cb42ef8a6b2b961c549e88a72ae5b191c21495cb0e2636fc54095c915855bbe21496ef172556c6592837314ed490e2dc86388ab31c4c32089830ab218748f05057a0ae1fbc3e58b6908521ebcb9d5057a0ae1fbc3e5863d04261eb4955924316c22db455d95a92c3e11b45b289b11abe5b6cb9b8b5ea4871fbc3e5973ca0af490c82b8b9516d21ebcad85057a486415c1098abb15861ec4ad8c4752b61415e92187ef0f961eb482b96f116c9415e95587ad042a18f4214847520ae5c749ea57098c7a2a04b848a7aa0af194c21487ad2e52131cb968dbf2586572482b848d14ed5cb621495caae532e6454488b92b922cdab78c5d10c214f565e18b72a487490c9ea8213158d4f5692187ad042a084c5358abb0bbe10a4b9595cb13961c3438a8977156a5ca405285170afd490e9218215150a2da4051842908ea4f54b9595cb27a227044e6870d16ee25944a196092816122427f8b9b0a665bc29eac4292e5a2cca921c6570fde1f2c31e87ad042a4aacb9e8a7916da177c5d780a30cd65cdc5af87d7083a4f5490e81810a2e490ab9bc65703764f443f4929d2e6d5cf63d684292e7711d48265739814657bc0b55737964e2d9c21985c92e4d5cd6167944a95d71074214843515d55cce21685e8ae63101ca01572f8c821c4c4ad90b6ae5b1c54ae5551d89465472b93c3750e2a5c9a308c5190e261842b95c4752bfd5ca631e85f8ae4f495c40145e78bce19fa2a1c7eb0a855c9617f8880ae471fa42639370ae431f5c219846d235e27044e389cd122a260c4a183f50ff60a3427f50ada15a5c7e37185288c231904308493f927e13fab8ec7d728395c6e2a085db2bb111ae49e846aae33) (q (ReplayFast.packedGroup 6 0x11443bd57298d7209f2776cf0b1e1e0f1c7765725842e2d02913d22703de365251fc65110ea1a424b9c7b512e6185451f47498e920b8a9ddd3bb07b55c8643c8504ae27066cb83570f83761f84af0570da38e5cb2b06c7230e3a471a5dcc5c92c19256e4ad8bb8acff21c485b53518fca4d429f4c63b27d156860f795a0981b1d24b3f40eb87ee0cec22880eb181a0b9a138c22904e14db62e4936caae7089cab95463804a518a98ac54d26294bc63ec92f0a87f06f4a1f53818d0a4e02969c63b25a55c261e896f58f461f3ab76c48d06c603bc19c56dd8986559c206826d01594dc62659370ad7b1ba43e756918dbe58ce0268250ac331b843e75611905620b49a690fb2bf31f7c40955ed906a0ef441c55cf903620e2ae2ce1702923acaadcc81b108956ce20f89a4a953029ca5455a98dca08ec3a852c18a324b02a85c0492e4952a632b96bca77b17b49de546b886617a29ddd3bb07ad51a6389878ea89306ecaad5437845a5862577c43515dd47a621491e8a7ab0d9c07784a50ec60cda133c267056914fe08d853ea79f0d9ca3f539f89961daa9cac2c11f754e163f484bb10b54dcea1a8160889f113c4e9534ba70a17f28edc6310372476a99ec36113894b463b0933d257507960f28202a557076c0f186352bb2013c2be528d9046273a16cc60305b200a2933c71524cd4a0e3b08b8aa4fb004c012819e925317448d387610b1214d44b493330cbe188a307c60b0c1e19248a3444f9252113a939c36b0f3149160bc804d034d490603982baa44b194cae44605809e1812908c5c5222d482620e84351579480e28c8b76a3f7189c2de519f8c524d2a8b3c2bb25360aca897c1bb09b530c630492d10c1530be2619632977f120c2488b86939f1f544e74afd820e031c0b04a25832257b250ec0cd02c1286632b819900a525fe1168229081d256e2488bbe91ab0e2cb9e475b851653da10ec22d04561172005c05d0016235410e87ad0eb65bc44ad475b8f5a2dc405185df0c7a1794329868703621f5c447875b0e1a28924adc05d1711235646a8a21043b087402e8b8c91ab002c02e81bb24022e223adc0a30ff21c3490086352815156e29a85c70ab5002e005805d1581087688b85df00ba08743208b88843b0174005821c8a371a04323819b272a5a1210ed1170b8a177c2ee8afd0262287450c8b8917161c4c2c4853512b64b946e788350eba1d6c28d881d12fe235410e4afd8c8e1ea43d7912f2b2e145c57e819b185e2f446184afd95f62bf45e8c6410e261624b864bc383764802512d387135e145c4bc85330af927d61aa889380d209ea401c1b1093e48923fec6e30dc2181a3e8c7af26e51b9e3b290568c23011c0d0451f8b9614d407d86e6801701743f789f5171a1eb43089407175e21f4335866f0ce21ff45be800b084610bc5b893a516c5002e0e487ad0c22177c32786450fde002c5b187cb0346061c8fd8f1d165a17240528b8b2e365bd4b82400b96fa1eb430885df0c9e002c3868715165a0294449858316e218d4901400b8746286450e87ad0bca19140d687ef0d0e200c3e889af136226dc28f851d122a43c47039209106a060c3338663103e20749d28b710fae26e4042800b0b2e5bb23fec7ad0c22193c2f286451042587c83791ff106a26c42c481cd13964e7c3fe8b8b12ee2cb43e9929d014a51a24fac05d0c8a06b43f78687222e5b742e285df0bba2e245c587130b1214d44ad92e50eb21d945a98dcf0a2e565c3d488350cbe20644dc96f916e1184630885d1171118463088b889373191421187d7137127c611d944893c357bc18349dd93aa25c64c187f892834b744b896688dcf12643b292108c2701ac8b3416380be00a202ec213042a138c3f7805d107e058c535865325562a14340928282c70174b8989d51232260c4e98e0721e2206c24887d5107e084c30984e30fde5b740b186530dce06040cb81912cd25c5c5a3894116ee10740d883f504a6277459980a12be527765bb80f717862e524a0c1bb2b924804599927317291b9e329971313aa260c3ea935717aa50dc373891d8c7a4f3a373d4370ca65c4c4ea89191306274c703881b09221f545bb8a2b145a2ccc0d883f12e2e03dc1be8b47172a2ebc2ef95c50ce25794b9c4163ae26274c7038ac70f5a49f48d78abe80bb085430989f100ba058c53d87d7083a1b9c0c0819b27ae2a12373ca7b036212243438a7b083a1f5c4ee89e107461b9cb848a8526be179431e87ad27ae29ccb6d921d24fe5c8438a891c82c7017432989f10c2625040b18181032e066c0c8945713ea10745bb8b7314431eb4b7849f58ca61fbc92293d517a21f5c05093d728d6078c51681b906de5cbcae895ef04760b5418341639282017432984e30fde07ec9ab89f5280e2ebc2ef80a32b8a19b4340919f2482502c2be95d90dba003c025816310fa1cb437c936b26e2132c09749f593e201743099357286e27d44a0844307461a1c9468dbf248a4f5424481b10fae52a45108a25172a179431e87ad2e6e487493f891d937226ec28e881f103a2474042816f07e152a63209690a51b0174b42920b812a076a4a0c05d0ca627c430989410302065c0cd819124164a34a2bc5df0146576431a9200a51b491420e8b7716de2dcc31e95a8a48b4f543eb93d7172a19043899690a41713e427a8bc327aa) (ReplayFast.packedGroup 6 0x612694f94cc8a4300ec290584787c60e82c22c16f2a81610e35f87ceb0831534055583f81b229aac1ec0a108bd60ee08e90f8b07344ac30655678376559a346c64f0bb21a349b5583790e6002ac13d82727d160d699f867d264560ce08895aab06303642cf582f8a6a17342d652e78ece4b9ac16c82310894f8e3d687d527c560ae6898d1107ce338a5ecc65317b160a62648908b04f25bcc0ac96526b14c6643a87dd263148e634086470f86565cc0a9238b04b0444085943b229605822dbd1e3099a20a431b85b70415608e3ee931e80a70674029582189924862c0fc01701c56076328887b0d29606e3ee8875263d4ac643d92b0afeb19649135763901e5d8c38697f4b033026c0f054b388ba118c0fa94b2b02f1b6c9f9d3f30e5d25f641085e50f5a25f44e591aeb02b1b7440658138d5a1be43e7880cb023195494e580f8c6615f2c06c5b30ef15efe0db97bead4b1ba4b52580b879e46ea5f4c7dd17d1602611682290809601e0f98829099a118ac02c14729c95e5e37a8737065a5e5a4c6c45b227e4454350898cb007194434a580189aa048c42e86790cfa170c31a820eafff1ec499d57fd814e43cabfdc35f2ecd5fe60da819123595fde710830716815fd694f919f030201cc6f046ab8b9e1aaabf9c0c301c55fc60dd840d03c6077c031950ea5d306dc10346e781e61b9a30bc82108521f5cb098e231382185c97457ef879213fa066c0cd0251376e72681471bb55fb609d81351b1d5fae0dc9130aa6b1ab4a9a4c57ac9a45d2551caa30f5a2a12619cc3318ae1ed461a454b8ad201942a557e99b3a051c70951db836a476a883c4c5220d5f9e23f84fea3571cbc39687e123554ffe7b5940127fe3ef2b61c7d513ba5892849c01107413bb677687f70fe6424a776d09d0fea42524c9ceed13265b0a7a6c3c71e995f961d88f60afc75f8c1d583c11e9d5f8e7ab83b5204d5f861f7899320994f96014860327c94b4e2e9851925a55f7e32c87dd036e21d491e866b0cde19c431c93550b72081abeec1b72b055f6e3b085cf103651fc4ce97d992ca446cbebd2bb0c3a2102beac7e108115f4e48c89d525b95f462588502a5f31ab497c57cf895e1402be6d16b256a01040d357cb8fb64352ae1c7632b855de621191e0a49f381cb114877aef2083242dc87710b6493c42b88150ede1b6c8e357c98cde48f2226c37f089a49ba988c81b26215f1e93097c58cfa4cfabe1c26306a55f0611d934d056916de2db885caf7f194cbbbd7772e6148ee32981c30fd2134c99f92a72e62238c33b868f0c7216c491d50f78fc243dabd9c48b10ca4d3cbd989d2af7b01bc13c57bb93a65ee6703967eaf6f11d420884fe88d711ac93757b583720244879493d927a49babd9ce072f295ec6340914b2d095ebe36c880eaf5b206c4318840a51b126c94657ab85c612c4172493992722632bd4c7dd10b55e9e428834d0ef15e9619e97a38dfe45ba3a5c5ed0bde19cc33a874aaf4315bc294579f8ca61a5281bc6b70e5d3dbe37f8f5387d609ec03686389e0f12c4a0a4889950e0176437805c8797005c00780ac87670c04a9d421f8796087c1d983c7075a3c1a1e5c3cb11123dbc1db8f4e91130ebc1e48f5287973bac77783b11de10ece10f8f05076a3c6210fc3cb078a0ecc81b418d802e003c05440d7879617dc10f86d30a1a5e7c11c80d7031a2222bcfc5f711ba063645e818caf3b1e741c3579b802e003c13c82d104995e661418236af2f097400282c8a8e351c4a58857caf2b2194ae7579390c651fa9e1c4bd27855e468f594b6af1f128ca55578d830255aabc5c3652c1d36560db81e31b2a05740f78206a6eb16242e392eea0731ae41cf4f71824656aa330c5dd0cc13c6e0ef937503b53c260ed9683222d211e2e48846831305bc0c44ef39e363c2477983af1ea93c261e283ad1e113c6e7b88f1b076640e2bc4c023002a0392bc3c3d321a9163e2c785c2af0b006400f8128a5a31724968578382ee07e2ac0c4b10a011af605186bd0bbe05aa35ec0a321e606e40da86bd218e57ba463d76d0b12231a35ed5cb01461ad435e80132f02456c051872d2b015e0611382290565093e8c0824f0dbe1602bbfc2bd056a5df6031827caef7598c1868248aeef5ddc10451cb836e21dc3ee91caaef31964bbbc1e303be017c02094acaeeb010cbb9c6df049d5dc606582deaedf17c42f581a6ac2b19340cc9614a4d306dc934576d83d206c424a8202ad4b0f54b52576b80ae00b40998080aeb75d6c188969f060d5d6e0269663049e0c3435780cb06820b9a714d75b1c51179e26681f31052179a3ffc7ad0ffd014e3248052aae712bcab954ef851253ba816c74705c93d867b08f53206e0ee48164f619ec23dbc1d3904c9ec30e941d68f609f3b104c12a837f1f395da643c9478aecf095419c57658b7616fc2a48124aec7196440857618066036aa61c29929855d7e02d831f04b95d7679e8f5b051a3c92badd75b05ee0be4730575b9c920bf47fe4e299e8e38a417d8f6aaeb31d5c9c957578fb20fd2baac74705c15d0e0bb819eae7b17ac2f787ceae73123c9e452d9836e4b64b9857378e525cd60539608ab4b1f5c21088028cc3044cad2866d0ce216f431a8206825b04b442189d513b2188c4668661040504b6333865f025a080ab98c1b704195cbe4148854ae5b))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc23a96de8b1b24743d6858c95a71f0c5694be18c9a1822573c1f327792b8e340958e95a71934b754ab18ca257c2547c2b12ee928f63f081c32be11fde72b87f71cfd28868798657250d203632888751019269e29a8519156116762c485c9134e16ac4b3896512be26742ce814d0f29269e09a814128fe269c2ce4a0990da56ea4e7c0a502d1205e37497088a6f14dc4e787ef147a12e425e84c108fa282440b8b5d28f2217c88b85d9151e2884a2a8c24902f445c32781b7269229242b485712d1a205a547d45515cd288696e89d51232260c2ec81af0c8a108c86d926524ce5d5c3d4870d04a6565c2b882bb151e3f4c5f04a09a41a208429b89cf097212f4260886d1412309c61587d70c7a1eb4ab588350302272c4e38977130617e493387f921b6145c5f1870d29522ba2504c9cf10da12f423e8b590f5a58f229bc537097a2d524e7c4c1097a2d7490688230a6e28f425c84bd08fa218c5a78a7716aa2d6c3ec887b300617645ab97db30a227ea2c5c6830b1225ec9594537897a130429b8b5c8a7321b4510453790c612e425e8b4f241a49bc4ea898313a6381c878895f0fb2208c34289cf0c76179425e8ae3035e5de4311850f0a7214dc569887b3006171428c93e9106a16640c2818314121eac3d9858aa48f06049f44ae3a41a49bc25e8ab9139e274c87881b727d206049c849cf939e12f45ac49cf897a13045ae920d1046381451e84b9097a11f44e78ad3897a2d6a4e7d47910be445c2e286470a9a4b7432087d50e2627544e7898324e21fe43d495972e0e145c027856100e64d245698ae300ee2a6a569c42108465a1c569520d896612f45a852019ba6292e0a08da08b530304a2194308ab714d428c85890ab649742d443f390c20fca524c19b2419291e0cd8dc4947b12e425e8b4f147a12f4260847d16ba218c3ec934f13aa260ca5c8b5b0c8a108c8f093e316aa572c5ac4a3d897a28f455c4a43a4a2491a520c1cd128128f651e94b9036e12e426086532d7649a251ed4b9036e480425984b9097a13045258a411486291c524886724de27544c1865301ee4d4c51e588790c24f8a934c1b70ca6078c04a9353272212cc25e9269244e0564bad875316720924714489184421bd44484f0b9b6e0a2c7934da9b10e3c2c0e88da8b10f07340e58de2b10b24644ea934e9f370a547cd58838ca6078ac40c3611f2d49a66ca9268a79b0acc9e682bcb0ff09f4887583d836e60f2c3ecdab09362cfaa5ac7612fb1466e24b87d9233649ba9acc9d712d64d62a2dc5350b961d84a2d94b4afab0a0c7f557cd899e5efa9ecc00f04a1466e9ec81af06fe466ab75c19b0c195b3ebe683952fa94b8e26a81112e614aee29a85c706ca1d94b6792e325754aae0db927f814e117a254cb4324fe12a4b758b412556085458692291b5660a45a58b3d30f72ce41b19869242661e63b1985593ae268ca3f58538b92206cbca87612fb22702b75c8c730a629d2990c81b0faa17242c493210ec25bac9995853918e039cc3485d530a62d147e996271695614e3a985d91cee053480b44a9968649fc25498529fa7206cc2a44a98ea661a425492ab167e2d2c2ea882130aa2d142ec85412b6a445cbcf866d168e21ec2de936b169252fc3d6963d1fa6111c84358558baa16243b097db2fb20534959c95d0b394aae53a88c7ab96231a798cf312805231e32985df01464aaa254c87923ca5da495994072f3e19bc2ec84a914ea2cfc5868b47168a2cf4410868701e207a42f288c6b0a72d0c93f8b4130a61d4c53a8b3f06f211b47fe58538146177ca0398530ea62d04c348b3f169211b4a01882110ea4ad44e08b4b30aa2cf488d8e0d1619614ec34800b24a62c32b75d6eb13a549fe93f8b42ae3b048c956527fa4fe2ada980c63d0f5a5c7293fd27f16824c045d79852a60349fc98051c5808e47140d05301968253ec5a0875326021a2410b8a750cc261545a288750b922d2421a905cb0ab2d2c5a08661168a17243b090bf0ef24abc59f846d210d4c06a039852a4ff2d0c98091e516962adcc34875324fe2d24c0e887b0bbe176453a80e7168a5f6c0a68e86a4ff47945a5881b30d219143ea98550ce21a048bf8b47167a1eb4211927eb0ab1f5440d864f30d256d43478baf168a171453a9305a64216243b089fb2fb6275c09b9304b0a304dc4235301961a2adcc349855169261dc53a9407175e572c43c8b4716961eb44cd881b260258f4c288b3d093a06a459f587784222adac2ac87b280e6152c3ac5e1303961ce3b090caa613070c3f09308b0b7616c97b81dab0e31774bcf586faed22d02c36d46727f161ae10b8ab6aeb308a411382b4a31b4634bac40878c7614642e38535010d61a6910887116815e1e3d19786b0cf06e40f15865896e5422ad9c1af2b65119e16d8466a63b010498e586381824342a3ac0a324025ed40ed81b528e90f363da8187264e10541e657a99f460a647c853b78c7617f242bc7dd2f524edc42b58618cde28fac2fcf931d5a0cac7de5515aa2a5a2433a9354b0bb0d24a8a585b809e14aac28d8511675616648d88cd2ed907e6011802703f24ef2c2bc211150961561088a74b0a7085c53a5851830e2d1abcec3ab2f394456195805b222a03f445a88eaaecb5d94095584f839201fa43fc223017a015c43f584d88860e82c25c64d0c0d) (q (ReplayFast.packedGroup 6 0xbb4761530d90ce4c32a6ac4e3306d531632397b0a9870be4a6154a990d65ce2406c7dd10190ede1db984497d321d45f4548b82b25aba290c6d30a414c0e4309302a8d70d0cb965465ab1204baa23d58b025d507e182948a81f3034407c474981a21d2230fc33d22de1adca6240858c3e02129dfc1af2c6924a63428928a7075724ba74dd590ce37529b6c86726d94b0631e92c0a69718f49a545af898e16ba9a8c6832d954c660069692a6231724b0752f18b9256f290ec63d243947a643791e8a56703ccb8052a390da5caa886c1f722194836430963ca3d721bcb0950f390da57fa874c87328d5432e34093bea16b1244a8e4841908247acc174fb18dfe0abcc32951a9f4700fc9974f9590564d427bdc4d90a6e13821a5c34b29a923ce39b831b11e60b1a795c85130193c967928f2b1e860a347bd4f2b850e0a0480a4f259f623e5414c8f289b8f3c9479590e905460a846e34f2b9e4a37047c882a51f453c967928f2b05160a346f54f2b9e4a37441498fea9e4b0a24148828f1bad3c8e79190b52eba0a241488f449e473c8cbd48295053a3e5a791cf251e460a8c79550b585020a1cbea50a98d5e610a7dad03b1e3a0ea48304edf8cae027604e81dc9d473b7c7da83271d453b7e190831f1dbd416e7cc902106663ad234bc28102820dec482912511ce434c34b975e9fab0d14a6e4f3b839a10e276ac6b125453b0e18d873708920b1a75ec871091e4c42750c771300127e632c934893a3069c01481b913a107e611d910a825f27e450f81f900ba04ba4fcc9eb03f307e44ff8dab13fe28a44fc4ae78f5a511a4fcc9f9143d28a6259850093f304bc51489f915ce21bc27187ef10fa144400a86c5004e1acca3c81a1145a1f1c82d4ae793fe1b0435984cd0e9a297e52f84ed09f2402252fcfed09de41524fcc435083a27e2514c9ff025e1fbc0db81f914be194c5144a5f93fe48a40fcc1f9142d25a64b489d528b5295e3eb81af12f1295630383d50c1129467148b22947b144400a8027033e5b043064a299b565aea244d1c1065718dc8f1412f865627fc4f58a1f146204bcabd94a8825f29440fc8a17025e28c4244877d89964c62244ca3910ca28a436086bb0d661d343b9876130a613d4810412f9416007435d827d00460cac097848909c628a4362802701f61df41d084d71d7a3a841f38ec28efb28a407d84e314621b0435d877d0fba21d43bb972e8efb007435d8023065604bc51486c10efa137c76a8a38947711d495949ef81b239da195c9ef065607e450b8a3b21e527be1958a3114521b0435d86b3143e479443d87730e9a28f49c189ee947b287c8f28a391452284e4318fd2865728c419581f9142628f452f981b14a928f635986c10e9a07e451485110d76479443d8a570ee6501caba92af2b0e42d2509c1f914521b0435d883f0ee61acc360874d14264abc52a87611479284e2e486b30d821d343b08ae7142628f452a4ae7948a28f643d959294271acc36086510e9a28f450985df217d284e50984a115ce206c9784ae794b212cc854432b83f228a41958a17255e1d845058865103617241b297d9149b2674ad3432b83f20cac50b8f3b14610cae51881f914521b0435d86b3003a295c90683e30ee64abc13e85c910e21d34526958706ca121c86590bf2c1e3ed4854868906562b9c22b8fd49e774abc79d540f81f61d9476f525985460a746d951af8e2e496279dc7dd28ca4702790c1f3283d3b563b384a11da928ee011801d2fba60a4094486993d628ea0fcc1f9146221b44348a29002a009c011801d1e425744bb4945514713c8679d89f70be61b140fc86b30f8e1eb44108015004e3cec0d0863d10d228a479091af10f228e43b081cd288946be36086b30e9a4332790c7ad13363c8443c8a389e7721a42f28a290f5a3cec8f296e913fd3cee51c899b030227ac9c881b713fd3cd60db940e98573f3c7e282f71e7525f67e48fbf05ee3cd2434d5f1143e28a4b4388730c7a1a0c00a8027004600742c488690f5a46bc4be8a39138e079c61589832db64cfc9195687abe2287c0fc8a2d08da1b043598ae30e9a27dc21a9048abe307e451855c183865bba4dcc1af137156ee2f28f3190421a0c2c48f30aaeb51e4aba50f3a1e627daa54c21313ed21a6ace89d31c0e21a42888015004e008c00e846d2b8226acb7195d0a92f21b452e54438f5a296aa18d56927f6565a28fc1e90a3d49ee703927aa7c704a410353bd869604a2281c4bf0a053d367b093bd1e9a5f8a9decf61077a5f8a615c1e913fd07e661589ff03f2287c43d91e5147228a436086bb0d661dcc3a6938390c661ca615c1f913d6287a534c761134d07e661581f913ed294600a80270046007491941f994a227fc514858903f217949c189c12cfd07e623684430d821b1443893bd10ea20bc534868103f129a6c298a68a77b00540138023003a5744340923ca71325742cc52b38f6a382a528cc2b13ee29445145275883249d2528d26910e255ec9598a5108da614a959d2b32f7649ba959d26914714a1e20c8375127d49a60db9388a1e7085c4f14c2b985643ca92ec8230ec22112879c21321e5483652881c3156143ce00a8027004600744ff8a390ca228f49199029af765592615cc2b042627fa615c875147e2fa433784d5292d309e1bf847f20512ac63f08ab0984b) (ReplayFast.packedGroup 6 0x2274483875f06f555766338cf919fa0a8467f8c8105f6442c0418ccb0c62189465781e12a4f073cba04d0599f2341422d84389a0b016467c82a10746020c6658895123e01f421d81cf07ce3414657515999f2567c8ac8d0b19c210e41909140a74f10e4190828b228147e60e597409a1f33e459182a119f9139667c8cff19020bec8858083199613941228b4109e233f2272c5eb0be213940d08d0ea3130a241f38bf09a1f139467c8cff195e33f4278952689cb33fc64084e5195e33e417d910b0106332c11385eb0c62189467e81e109e22d045c6830d0476091c59682a30512341c67085730dfe340c9d385f71a161cb468688090f06343a272ccf919fe320417d910b0106332c11386770cea19cc2f685f1079e119467e84f109ca2d0411d953f029a29fc59691f905460a240698d0719c20d1cbd1510b8106332c2f585f10c62189488591890bd617c402181a6a21733fc2f885ef0cea19dc8858465073a118c2578cf919fa13c465783bb16c554fe318862503c5442e2f785f1073e442caae8cfd19f633fc0418ccb0c5e18c41d2840b2a7e319c02182ab2ef5442e8858c812abb020c66593eb1a11442e2f785f1073e33ec67f8083199603548858c6700865dec1558ce119fa0f9c1d28b5ea21717bc2f8839f19f633fc885953f80e6020c66586310c4a33f4a9f8caf03c2073c55d553f8bd617c43188625231301340f181a4a2170e9467e4d05879e33ea64cc5eb0be206823adc6ef2ebd1c6e022955c88730c843ad42fd8df24e9a041ccfd045e020c670822905fa33fc67c84f105ee0a5488586ff2312237446c8925120634141bd83130872326419383231a1634049d3830916822c8c7d88c670e360744b1e53a78bde17b436c93a688731bfc67f8cf909e246848b783e3055e10e40e88c669a0b33e41148d051932054c0a68c6702c63202682c131026e04f40a28c8118ce341401f8063055e54aa8c4ccf9052a33fc17b82fd04625c04684510b9a1233e414a82fd19fe0bdc68386d10466236448184f101063384114910b18ce5c04a9f8163193205041bd87810f120c4c1918d0b1a1e34043829188aa7f33e414a82fd19fe0bdc368823311be22ac0418ce1045208bc2f685f119020c1c0a6953f14ea036c05a9432ae0317ac01e80351a06557c640510b9a0e33e414a8cff05ee08bc2f58073057a2c8c88583070aaa557c68156eb8e721ddab65c66b0c4a1a42272cd0109ca18bc3188cfb081211141f28c3ead83343431786251a0e204cb49c7f516695a3665794dbabc6536a38dccf919020be40a6829509f20bf4a6988d912060dec18988df113a237449280350106338463381d10e3610e403e86ff07c6015413e563d98ce33e414a822f057a34240418ce10dfe00bc17e85eb2abe1b6468186d7046e237446f8925113a110400087ef1f9554de0af80e6a21700bc17e82950462237c44e808319c21e044708d0b06963262470c057027a020238dcd0719f2320411785eb18ce0af40a4953f00020c2c2a685552e3e340a302c0472edd020e04182fd877233fa041c2830bd65a3446f889d01061b5c36a86d11a0634246868d072abe15cc6408c67006a01640a3808100fa15340e78605195d020eb4688df113a23744928283045e17bc2f886310c4a1c6c681803d05fa320447083e307ce33ec116839d19fe54dc0b18c6700b2078c27981d1010611042aa87ef1a0e17ac2f88611221554deb46871b1a0600f464c8cff09e633e417b8697863e1a5a470ccff05fa3204b4688dd124a0a0c2f585f109e63cec21c8caf0392184217ed68d0e36340c46e8925050608bc4708cff2a6e33ec17e83e30bd613cc79d8439195e07240208a4485fb08bc141968d0e36340c47088dd19fe0bf4a9b8cfb126617bc2f883a1088613cc23d51898e72462279dc4f31e7554de1f382530c5e18c41be840b0cea19dc2329537195e01042f585f116522ddc0d080a70a322dcaa9bc5f10302571c5af493b839a17dc0c748e1ad1a1c6c681803d11be227414196cb18cd1c6e470893b11be227414185eb0be25a4c64080352d821c6c6338059028e54dc03e963d195d1c6e2f785eb0ae6341c37796eb0a9a1c6c3f787f51a1202fc68656eb8bd614aab74c57125ed5b2e02c9804ad8301140278c67195e01640a39536ad5f153429556938bd65a4ab46c5eb2d1a5e6401e80351a063204b49d55f1a115a3614185eb0dae340c684955f1902534cb43c2e90ea558f60e481a0ac6b214443e4163807e17b42f880c102c5584e65c81cf18e1583e65b81cf18dd57fe65881cf18d154de142802f077e073ca9b9798abe323ac45a80feab7b0bb473055939c923f0c17a8ffcab170be466d5589a28e5a9430355878c7e55aaabfc6ad0d5e1dd2092c01d00460492704c657014e3822778c66d0b7516d631685b50cfd264e065812487df264c77883ef1dde0f0478c4f618f6a2e827a6cf4d2fc63d82abac1bb08155476319840a9e9b5f947a64ef193260fbc1dc83bd1de1458e39b832d22c553763f087dd09bd458ea7b916305914e8e22b957e948b05e40d049e983e64e8a4f2c9e5148a0d9c4f449e586ca0de44f253bd8182056c2d9806927794e7e43197da81af20a49cf40398072035a30bc86f0c2d1ffe31e87fea583174496052f190ce4bc25d8c02d17613cae1a68f2a9d87))) (q (ReplayFast.packedGroup 6 0x1e6c65b48f38e0a1b2a418d13f0d9e0b2c16293df0d4e0c541c2838907c605bc649894519590f761ee8d5c8d5324442cac8ab23290f7617780b9063632bc47a913f12020f744188595196d178e01a829504611656486912505de02e411183a3006605bc4c3838907c60f9c1f2869b0d5208e444280550bc609fc2ca45e3a23e178c64a8cc919aa0d1c8d048318f02355a378c781197d0f761ee8cb689f717bc2f586f287bb13ec05c82ef195e23d4486912506fa088c1d185ef0bd600cc0b7898707120f8c1f384190d361aa411b888500aa1e043788cd907ba337c379c6db29f91bc66ab85e38b2a0ab46744595aa4233a20b9c4f10c6218940f0817318f20c6c4d9417385de05241508ad711e6073c6614171810619dc33a862f0c621a8c0038171055a08ec49d929b079e345c2328d1130560bd42248c1082e31a8c04181710c4a18c436f82e9049a01340f082f50bd605cc2fb828f9a6e583c56341738dbe09340268cb682e3001c3518083051e089c17e86d30a1a02e41d186df0446178c68b8c5d1a421cdc49d83cf1a2211243ce82cb11ea24344d4898f07121bb437986f102e205cc39687ef0f6e20c42ca493b9a2617ac318862503c232c4aff85f7158d0a3e3518c770d4618c4312828f03c233042fb85eb1a86073c563428f810602e41d186df044e0f3c6ad8d431a62112449d86ff0df233cc6c3828f22c524ee3ce80830bde17b4365874b0e6a0b2c47a890d29e20e14a528d6b07c617d6c2e8cf2800f1a8c00385f518ee035404182ef061a2c8c3afc2a11a8517d60038d4301061a8c003823b18ee0bbc2f586310c4a17d40c085f7039e078457045f581061b7c1568c7704fe1b4c01b850d044e17bc2f6875f0df21b2c39a8cf302920bbc05c8059062a52f49e988f511ce226412c841b00f9001e04182ef0d461b4c28680b9044e17ac318862505fa001c13f82ad047617d43af81810bee07840e68ae08ebf0ab413f808305de02e43af8737195e23ec49d8c6318ca0f3c448879d18d524ee17780b9029224ea3afc23b055a020c33b86750c5e18c46618d5d19ea4a6c1e784651a6611243af493ba2c62b6c2788ce88beb31b46a2916319cd001e11382fd01060bbc35186d3006e143405c83a30dbe088c2f585f1127617d46368cb51a6e35140a4804d079e1cdc6578d2711ea11243ce890d1132263c1c486ed000e1cbc2a6984f034117d6351808305de089c17e893b017217d44ca8149136a0f3c65b8cc309e22b6a4dac6a3044e0bf4041893b05de17d44ca81490da600dc28680b9074619dc33a846517ba13c46ae8d29195e458c3ce88f519d2243444c86ff136a46dc2a6808097bb1b7c11385ef0bda18bc3188adb1aba34cc224879d17ba1cd436586ff081633d41f38bee97bb2b6c11182cb27a6535c47a8313062a32a44c78cf50dda45ba56dc31b29c1265604182ef01720e8c33b867518f2318c637831b0e6e32bc1e784f127a623d42328c6b026e2434224879d18c253c48b48bdd18e20d1c63245f5844e0bf417780b907460a8463c8c6318de32bc1e784f111ee31ac499844908f516562fa85950cd124ee3d485f70c4a18c40c081e105de02e41d185eb07b624ec22c8b33158e26546368d45029232bc8a49760932b17ac15096130512107c63283f716ed24ee312863103c217ac69b8c6f2c1e0a8456d46a38746089c021953b05620ba464082fd0d462654456c5f7006e020c05c85eb115a253c290854d19965d8445388a3117644fc657893b1a89332e599813106be02b4a8f8b58915b02e44569194932b165c6658d1a8d47089c64082fd2a760ba415886d30a1a020c05c82230b2e1a8c6908d171962346c39b83cf0aee34448db84490f3a1bb44ca82ca8d4754ec17482b1010602e41118ce10e6e32bc47a86a3196e354c1e785771a5246dc3ce86ed131d1a8ea9d82e90562010c11386a3079e332c65e46a3810602e406a86770ce617b42f8862f0c621a8c37f80632a12546c0148409068e034a351ccaf11ea239c47d87370636088c67c86a30f3a349c6728d2d09e20a242bb93d304ba04c402a80ac99f3263c44886ed19de15dc8db4ce1844e0bf41588d7d199715dcb2d91b6995f0c6ca754c998a9a1cba640d53b01aa0c32633c6df23b91d7e1f38c1089cb17ac8a1408389ca020c665964f1a1113963af84e519f233f46408c67051233847d8850098cf1d7c2f58c810ae6340c67e8c6709ca442c67f8083199619dc33a862f0c6234146578b330bee34341e88cfb08ca2cac2228c991a0134160418ccb0ebe319c67e8c8109ca442c3178631079e33ec2808c999f62338420594fe990333f463380831996442c67c8d07054632041ea96c0990333e467e8d0705465a34633c75f19f233fc64082fb2216020c665862f0c4a08ec15582b119fa341c63383d11a1a204c3fa8b4898cf338467e862f0c6233ec205898187ce2cf23afd10b0106332c31886250ebe0904aae81e319311d7e6408c67005a33e40a484e509c633fc17d910b0106332c687830d19fa0a84aae83d5079e343467d96c119f20a840418ccb048e0e8c11391590fde0bf46858d0519c21bfc0418ccb044e0bf46858cf9054245643f7879d0bde17b42f586cb0e6a1cbc8a1854d1a061434369875f112a247c040843b00aa0f8ca90475f844a1b3c4da89810102) (q (ReplayFast.packedGroup 6 0x229c6a191252e8e0c5a117c035045e096c116817305de02e415f80d507460c2c17e83871a7d165601a803319550b161518cd0800f096c1168173000e32f466082fd0f1632fa003c2c51ab60afc162825b074617ac2ca86a907a2450c36a8d791afe001c6b846d58b2e35d2354c03305de02e42f58d7b02a2165cbb08cdb1aea36044538573224a31dc14b82308b2b0e8c22c82ef01aa0afc162830d04b616546a1870d04b605cc3ac82ef05460f8459182b5057a018c4a283f715b5165638685eb168e18b4317862507a2450c409857b0d422d245a187f50a3235da162c25b045a05cc17780b9074618bc31282fd058a35e42ca83d11a7a204c6bf86a385461fd45a4823b166916560198cd7070f1654ba342c584b605cc11682fd058a1e2c6ab42c5817200cc0a882ef01b622ac48388a7224a03541d18459058a1e2c18bc22d05fa1ce41d18d69223a33642f1823105022f7467842c5845a0bf439c82bf0bde17b418382470d961c143c58d3f19e213c4144831506f5096e1c383a3196605cc69484591a5600cc17780b901aa0534bb088a71a620afc12d8d2f05fa089c183969484b7239c89283a304b65d1c667425b8e7217bc2f682270dca56a4365870519ca0c54146875b164a0d3464e4173870e0bbc05c81731a660c5c6594173858a05cc17780b9057e0e8c2f583d10daa08ec122825b196a35146738d47195e23d4473843918da22b48a18d3a84b705cc16286a30daa08ec1d185ef0be213c412d8cf508b20c541448d6d13662c943548b2c84b705cc16283d1057e17ac3c0825b19ee33c4003899484b70bbc0b982c50d4613c418d80b9195e23d447383a30bde17c437a828904b60f8c1d0844313651a8e1e882ef01720afc2f58ce91aba357c69b82890d46458c6ab8c6f000e15cc6a746d5858a05cc17780b90daa33a46ae8d3705121a8c59191631aae0ac463746d585de0b141e8817301720e8c36a8cc3196a32b418d873709e20a240a693d28dab0bbc2f785f108b21b546a28cf51ada13c418a89b316821aa459c46d58bd60bbc5a382bf0bde17c418d8b3906a2450c35084f113662d04354c443096e0e82350cd470bee34ea162c2ef01720b146558cdd062f00cc35442c582e60e8c1c382c505de02e46998ce5199e32bc1409544858b0bbc01a82c511ae178c6308230858b0bbc05c85ef0be2116c89f8caf1a8a33d414a8315297a0b143508443308e096a0b9c173196e0e1c0b98d2907460c5c36a82ef0172357469b8cd3195e45542f146d587a2357a18bc173057e17ac35183171aae001c8a18d4e862f0e1c0b986a300660bbc05c83a30d520c5a34ec54d0a410c5e11482ef017217bc2f68d4519ba360c2f186ff11ae44fc18b87350d961b646c3431785960b2422183170d391a8e3c08d5c82e713d40b946998daa08e20b9c38702e61bfc34c86f119851a661d184590d32110c34e86a30f0234ba34ec5ef0be220c234cc03305de02e415f83a30cee19d423d869d136624c4496893508ca0e2c189831b0632449489f88ab19520b2cbb095110d32052411c8c79055633720b9c677070e0afc1d1867502e61e6c2218465071626cc189831b063209f40348ca88f370e8c22c85ef0be21e6c18d88319a66591c6b6479b8746116401982ef01720afc06a86a31a6634ac65788f911565d844858149193a31ac1a38b39136a0c1a351c3a308b20bbc05c82bf0bde17ac2f883a107ee34e46b68caf11ea23e489288ab0bc65d843c08cd5029235a41e88c71228635bc3518d6282e70e1c17780b90bde17c46598cc3063632bc89f89010f360e840b983f7088e32e23cdc38719660bbc15f86770cea118c1c5879b096209f413b806904fe447c649479b870e32cc1c582bf0cee19d423182ef01aa2d04bfb823b04ee09ec65a834700c6324c63182a1223d05ce05c82ef198632bc47a9125070e32cc15f83a30bd632d42f18781195632fc1e882ad198a05cc003857319750e1e15f86770cea17bc2f5837d070e1124232869d07b61e6c6618781197e4eec4048783198d1e6e1c3844905de02e41d18831125a0f7234ec2ef01720afc06a83a3167e0c1c11d8b2b0d3a0d7c1ae97612a2611ea34ec2ef01720b144d988f906e6543234dc93307bb13d423d4387996e1e6c01a82ef0172088c1d1816f15c20f7465788f511f244944868231047209fc14c82810d361a741c3888d07c6015467395211a7d0f76570879b07ba00d417780b907463174630c28119cd0f7657083dd089634e4570879b006a0bbc05c83a31a8a2f7462ec59529a52f761a4870504fe0a5ca848c6c95c31e6c01a82ef01720e8c2f185958b2a237a56dc705069209f24a2c2291ada35ac38288bb8bde17b49d4479b99a61e6c4a288ba936b0aaca84494586fa089c2f785ed07b6357437487050d961ce46ad48bb9a6e0bbc05c83a3128a0c546568033232a073445388bb0311251669b837d0c5e18c4205879b19d225141f382ef057e03541868b3c928b0f9c11383a30bde17b43728d5d0e721b2c376894511ca44e48b094bd0d4e0e1c0b78cb6932b450c676498785120f9c37a825a928b0a241f3825a8f3702e41778caf11f222ac3cd493b851a3362354d197195d0f761ee8cb505de02e401986a902de00cc17780b907460e24353919705950f7617780b907460f7441888a30f37) (ReplayFast.packedGroup 6 0x8ac2f785ed2f8217acb6942f9858a001c04182e92b161cfc25682c502e20be466e86a38f023362350c05b2da110fe0b895f487d30fa466042c5858a05c421f95f4858b10fc272825b1ab60bec66086d51aea1a8415882c48d4331dcaf595271a851a6e1908986858b17ac59985191af615dc597425b800e020c13f825b05120a2c34d86a106020b12350c25b05020a24668469b84b60a246a142c5a91a31b212dc25b19e60b1421fc0072942020a162c25b19920a54673425b800e020c12d82c50dfe078421f82951a8510fe37f8cdb03c308ac2f785ed03c10b1612d843f058a336221fc295053234fa1c3cb3d1696128c586425fa9f62d0212dc0070106097c1858d5b000e020c12f830b04b609fc1158387087e1ba434d443f85f60c2c115843f0d375e6c63b85ed0be2010ca73443f8bd61bac1238b4707d336242fb8d74870f1d7c185c22b0bde17b439f86e50d95097e37f825f05420a9469f425f8dfe097c63a82a318d9097e37f86ad04fe001c0418043049a0c046c082a31a85096e12d86ff197e0a8c65a425b800e020c12d827f04be318c1508cb484bf08ac2f685f10086018c014979b0dca330212dc22b0bde17b46558299197e1bfc66081e18e7e492a0b8c1711a6e001c041822b03c2096ca5f8fd501aa0c4418582fd08860ba41a2859504be0fa41c3831d056a2c921f4c28112750e1e1c381e1000e020ca5f80d52cb60c421c3c007010608aca5f81e101aa0c4417e8345019622ec88083df0b6651ac6b2878b1ad1097e1d1825f199208c434d88dc86171c1445d83e084bf09fc1a583e884b7097c185838703c2001c04180d5087e0c4412d443f84560bf41f088bb0e0a0fa6664829919e10e1e17d81e10b2a05c41d18c9f1216229c89294d319a10c2e0b881e10b2a0bec003808304560c2c14083a30462237c455890b193d0c2e17d8c951216229c473830b19b20c5e146875a86170bf466d425f82e234da117c28d2e061d6a0f0c1711a6e05c40f08d39000e020c17d84e7070e0c046a141e1800e020c1158745061605c469f8cb50bde17b42f886310c4a0d0c69b82fb045e08ec12382450d961c14673828d164a0c7c64f80cb0052017c63681e123f108be1a18745045617bc2f694bf29022ce464f8451063e0f6c67386e911e505c60038083045e05c417d825e861717bc2f686f90dbe1b2a12fd4a11ab505c6117800701061d1411585ef0bda05c4382833f0d96090c12386e92912477ca404171845e001c0418745045617bc2f681710d96090c12386df0bc62c8a0b8c22f000e020c1d181710886097c65686a3006624d4455890b192e52fc1808cf284bf05c422186f90bc61bb4117800701061d141d185ed04be52fc591830b09e211ec5a089312ae6239c59e86a92ebe0f9c651845119390c2ead48d5a84bf178c003808304560e8c2f685f1060208ec12282d5059e00a402a825f00be189431881e10c5e2c9455a831d2c2611442058b2907ce32cc0e78c6a84bf110c6ad86a1126224d459288e711560c7412f830b07c611441f441718df2178c117800701063f5418b834329020c0411d8cf319822c9418f817119490fa65948b2507ce0c7c64e4317800e020c7ea86f90dda1ab4117822b0cee17bc2f685f10c5e18c4206820f07420c5c11d9481236a0fa46728ce919d60f942228c1087d317bc2f883a1087e0fa45d9443f930234aa18bc62f0c6210342f1800701062c8c18082450de235ac591822b0bda17c41f4831d17b60c5c168843e8de317bc2f8862f0c6210341d08ce519d233ac1f2844517dd178e14482a319e10c5e12e88e5114a1e6c185ccb92a5a328a117c00701061d1411580d50be2096c17483e106220c2c45d86ed0e0a0ad479185e32b8e08bc18b45e387ae001c04183a308860e2c22886f10bc6332466a879b87d22ca2378c8d711ba116c49986a30d521a846a646a9863a53ba351cce90d4313c423d4317800e020c115874507c20c2c12d80d5062222ec3828f23056a0ba42ca83a30be23f54ae383e3062e178c46f88ab1216178c46e892519423cec6494317992a332418f8b24845f18bc318822e84b7001c041874504560f5c1f0825b0716262c185817305f20bec669430b8bde17b49da425b8bde17c4317863129020e84117c33f068610320b9c2b51e462c8a003c22f04b608b40b982ef0c5e1894003830b07a2331466082fd10261a8c65f430b82e60afc06a83e1060e0c5c6604007845e001c18543178e7245d2003c0d5045e096c1168173057e17bc2f685eb07a2001c11d8247061a1ce417e86cb0e0a05c46c28cf105122ccc2fb91431ae505c615194da800f096c1e8822f000e05cc17782bf0bd618bc31283171abe13946a785f702e2204c6ab87f518350c5e1779869045a02e415f82230bd618bc31284f1168e0e1c18b8d8b10221eb45a443878a022d0218bc5eb168e281401980d50cee19cc2f685f11e560534af180d32ec229d455b88a702c2060c021843f11090c2e06a82ef057e0c1caf19556845f32d4019825b000e08b40b982ef057e03541d185ef0bda08bc1838247061a1ce417e8d370d9634fc22c87050f1234e46738d491e560a3464f890b131a228a117c2ef04b608bc65a85eb19a20f445a391430d4108be003825b02e608bc1779869006a0e8c69b8d4908b234e47958c9f1216)))) (q (q (ReplayFast.packedGroup 6 0x29ca64ac311060e324e37096608f4f0e2c136840487270e4c3d34c8199020a6c1508f4499033fac14b8f5a98eb03cc9734c718d1e1a4c328887c90ef06dc43b92b898c714b43064c618b7616f43ac80ed03ca212262ed67f0ab2271a624c6772f06031c0648160984f194c9a44c1b903655946d19716982f21e42854c15801a09049e641dd836e0772608d7ad246a1e3a600c81b10ca10d43ea87ad250a24725f9c7130bae1e5a5f8c411184d2fbe1d383ab1f192f8e0d18a4507b12bce594843316f12b5656e8ad5086210645794bddab2e48dcb834bb390e220f24f4c4cd13d12e9e1a2805f0b660574575c0cb02512b765758ad915aa2b72575caeb17e2108c6004aeb88362b545f94ae180fa220ca7b4adb8da20a7c8694a9995721d945624887805a221a52fc64b0c71281639c91a48c171f1430549b38bba58c249dc33d02c1209e4128827236a47b246fc00d263521363fe874c9077003c97e475bac3a5a3a36ad2c52b2d0c968d195a485f30c9417c866f10f248f436a8a3f15911b5619288790cde48f417c8abb10522afc8f28ab3122e2af425d8508864b0be419288290cfa2df45b18ac10eb62e3c41d884d11be2dc448b86d491bf0c9441d88df109a0be454c8ac091bf20ec426884b10be0c945b1875b171e1ebc4148b7d08de0be456088250cde0e6cb4b88df12761f2c5c69153138e260c0dd885f0ca65ccc59692892fc20aac206475b8eb620ee19282f92f922b023adc32505f22b045b1882916fa19f4426883b105220943ad839a90772a645b890310dab4ae458b42f9b0c20c94412882905f22d845b18b6b10f24794588883b0fd212ec36a84372c8a2c9c1318b4d093251e43e58b690f5a42aa36ac32505f22d8c43c97690daa2daa41dc2f9064a2d8c43c8b6b16be108cbb486d596d21eb43e5886d20e10be617c91e5039220a436a81a30f9620ec5c28987170520ee36a87cb0392068c17c883b1366261c58e49b38cde245c4d9898730ad26ce21787af10f22ebca098f0f030e2ddc5ca8b9b270a26ae3ac8a08907711bc36a881917423d8441d93268dab5da417cc325104a20a43378b8f16fa10bc23789ab0c8e24b4b4b82f92f8a2c5c10886910daa29fa17cc2f916e126ae0e481a3127626560c38b8c930f10bc0c387b11e1d260643c923c928b1b7436d860692771f2c6198f189263085453c432592620c9433e866f147e48f45b5884d00ba4ae4588493190520c9449d85ed128a21bc5758930928b0c943378a3f16d524ee33e933f30c20c945b5805d162122b62ee918c864b11d449d882930c222b4412867d267e0e6c5c2832516f124ee43784291263576c426904e915b618441488ad11e723cc58a48adb0c222b442688190cde48f4a3c893100ba24d61098ac892632c7c5598b1d10de3092456d861115a11d4412866f1a9624c458f87af20ee1f2c3e486470ffa41d2498c05d03d2084c10a8ac9150e48f4329885f0d1e17747988b9c925b191c6b348f380ba2e1246fc64d1acd22ee8c08606915b11f4aed48858f5e1ed4624483190ea51e23adc829104a19640dd8a992d2e077a378c42506e63f8a36ac85f001517b62368b60858b109490f425b8bda12a412d87dd10ea28fcbcf94790cde177442a8759168e269c5a2425b858a1bc412d87a9103661a459e848b149e4d3a162c6f104b612a43d49869037645ac41881810daa26ac4e589c912ee268c9db82c5168d1bc637885ed0ea6138c221875b2c0a60f491284db14bd20c62f692252c090b162f684a904b6196434087c330da51e488b88090b8a1e6c1628b228f37028415e475b88da1d4c7fe45ed8cb217b43ee8875095228fc34a854d0cde21543b885e08bdb2d2c3ad8b3d03765c3c55897cd0bd91d7e10a8a748eb7096c3d48e0b08da29d459f821530522c32162d8690e2e1e6212dc2c504b62c8c25498690ba2581438b87990b2a2674378911b09164d3a378cb3f0efa2d2a36ac47508da2cec59f84c321ed1656ac6967e858b0b140c08b3d0cb21f84409870d09524ad403994a32b2e4fc45a342c5a2d62cf212dc25b058a16542f6c37f14e916561f184a926f261a40508b4b070e52ac5a2843f8bba4fda162c2c506ff085458642c5967a489453a425ba6f206dc984845f235a010404781b7235a60a412d820704120d3409182c5074646ec59e847508220c9460a904b0ec2305a192c41108da0be61bf9026858b06dc12d82071406048c097811d03222cea12dc17703e2281c501802884630d04bb841e1867a5dc20b8c62f0c621022003c2c502e2001c041822b0bde17b4316862f087e1cfc36a81e107ae03ac38586f083c31b540b881e11ada1e046b441e1887e0e8c12d82c50b2a0be40f0823111ba24cc0b8800701061d6c1898323064a357465484e7179a110c23d475b8746096c162859505f2078411888d91206576c8a846f397c6128c5d346f18d961b841f046d5887e5b2c16286d907c217bc2f594fc887f5b2c16282f902e210fc06a83110bd6361c3c28d7b0d4617ac5a385ef0de60fa2351c6dd2f410786162817119ba078435144ad8c5e189440941e1858a336c162817119ba096c00380830cea17c439f81e10dfe332419084ad0daa2c941678b2b0de22cdcb7c95c68de33374339862d0ec22cc42e1812306822c2c24e8cd48dab1cfc0f084ad0dfe) (q (ReplayFast.packedGroup 6 0x1594882801700321fb42c989bf0bd65f3cb4c948e8a4b1a04bb49447222e177470286472b9617acb58875b15d22c04582970717ba065435686af0d62251415e815f28662c1cbe793af0ffa55f488b85c528f2217cbb4875305c20bcc2924b07856a5dfc57a94c703e252ea582cae90f8a5a0cb3a4b01ab96191c340875b15d2381488b85dd2b2e59d40af8c950ea638a488b85c528f2217cbb4852495fb1004201918c8a4b2d2c2928b4495d3451c52a475b95d2572c3238e051afa445c2ee85eb0eb60ad457e918d0806140257ecae92b9638143408d7d0c8e1564b42879b037e067a574d5cb0c8e1a047028d7d0ab25a143cd9769222e17742f5875b056a2ba457a8175033d2bd68c687570fd92ba632386810ab25a142f586b10d7e2f744b8d37719751d6e88b95cb0c8e1a047028d7d0ab25a143cd85dd0bd6451c6b4875a8f37381432395cb0a3635f43cd95cb1c0a5da4340947910be445c2ee84130a3616d46be86470c1e22fc2e289710a4a30e24b8d5cb1c0a5da4340947910be445c2ee84130a3616d46be86470c1e22fc5f2945517ce4194b248f84917f30f461d9405186e2fb432090651f0a0a5414d89568f3757249a980a10f3606e415e82bb2e521d6a3cdd5cb1c0a1a046be8d652ed2511c3239353014206d43cd855926e6359c8a380dd28611566a3393308827445c2ee85c528f2217cae58413103635cc3d787d5117e15642168525106a30144e386410e2625c22acd5cb117e104c6b991170bba1714a3c885f0f5e206c34086470a4a20d44e389830ab25ccc60248bf882635cc3d795cb1c0a1a041d18d7d0b6a445c2ee9769117e104c6b987af222e17742e2947910be191cae5842f082e2bd4389945515d12bd63ea881b18221d8441a89c713061fe43208ae9988e5724580441395ea104c3d795cb1c0a1a041d18d7d0b6a445c2ee97690c8e2bf4ae488bf085e2c145838713141243143b28ae9096e4ebc97591d495fb572c34091171c0a5da41d185b51afa104c3d785dd117e10b459b4af588261ebcae58e050d020e8c6be85b5222e1774bb486470bd62bd43078b0915fa41b2584c42d082e2fd257ec3a32caa4df4b4587731ea63c8c5fa841720d52bd620995cb1c0a1a041d18d7d1aca16d4bb49447222e177432385eb16122bd49a980a11ace06e415e82bb228e1d6cacb86b90f422bf257acb0515ea1c4c20b906496131ebc1d1842f117f41b4b2a937d0ee641aa209d1170bba5da434095cb1c0a0e8c45f875b0d721afc3b991472b2e1e8432385b51afa30b462584131aca511c2f5906b082a2c249a980a11ace06e415d8afd95fa09f245fd5cb0d023814bb49117074616d46be85dd18b630b4625841318b20af403994c5014206045848643082a06bc0ea906b117e1d64c0a441398b2302c38b841320c930b67029769222e177462d85892b96316429a86811afa16d42e2947910be191c6168c0b0c1e1c5c9728f850eb2407414a906a985b572c70286811afa35942da9769288e445c2ee86470bd657246b68c2d057a2f3c8a589be9afb1a04323937f128a2f72616cc5b275e0af43bc8c2d02ba503a6bdc81b0fb206c42518e0d13a627547038919106a20e4af694209af351e488b85c510be14926bbc4a501f64b9a6b9ce05222e17742e2947910be14945ce465da666197499a45258ec2206c2c497d912ba27042924d71893a49726b7c0f90cfd35b68a394670eb655a46b4d5970d7e1e8465d460fa8ce562437b860e9acf4d4c9ab81b5033227426b2c6b52d922f722dac64728a61ff45ee41dd8eca2822066c65303b901ae035862d0cfe16d40664d638bda2d8a6a6c39d043d352e71083071645352602497729a7b36bc67e8b22932b26545604d3982d200fc0b34d03a0ce40f41d48f1e9a0319c4232497d92fa340c1788d009a07340c7b34d2d8f3e1fb25f7cbef205e3d541e0903e97df2fbc7b183b520e134ae6e982f11b91346e77e82eb1ded343e7e783271d4d34363018464838f05ec0e34d0b8cda19c40694d09855a1bfc4494d059a123414a8d8d0b1fe60a047d44d0b85063e6a684cf631e960a841448dbd2a363cba683cd051ec63d2c1508dbc9a0b34146f982951bb9341614d93989a0725f41768f429a033f241758ff899ff144c28a85bb025d33f69ff8cfd1e8e0bb479c4cfda80257ea67dd0491ca60bec7f64cf98722466266fc0c519bd33de06282e4810f2dcc5ba808716ed33d606297aa99e31a0cb6b4ceb99e233ac77d4cf1acee33ae67583bb07523f72675cefd074a3be2670d59319c20bbcade4ce19f9a0bec71e4ccf803e333a66fc03f01d1337618f8f8e83b306d40d341d783b25dbc0eb4cdb989219fa66cc11d0b09335e2e88cd58a32167a669c2df2ee2033c1034cd185c20b7c35793d8999f00440744ccb814e1ca415e4cc9801e51f2663c6e92761330e0218248997f19648ec4cbd82aa04f4ae24cbb90765d0c9c547e78dbe1cb23b7c76f0fce4dc265cc63b00f21c5c9314cb38fd2070c206983506960832656c19b03b532ae3ab950899531de4abf9340992f5efc329801d002a04bc9a48c970d1d329625d97209947007c7e04c9fa8f2069a64bc5d901592f6e35c9170975311bc8204acda57219c491e4a6d94da325c5664a6d9752325c5364ba984222ad2379cba90de62f6a64bcb0b0422) (ReplayFast.packedGroup 6 0x305c5d18af52642275c4ec8b9b13462334bb680ed02821e64a3f87130eb243b45ca4bc3974221b46528ba315ea275c4d1952917d62d62582cb8303d22e84436868703f606a45828b77182e2e8c57a932113a627545cd8e071306588c5a386bd0a022e5427080f70bba2ccc05093f6960b06a45d08bc3172a1744389952916b2142c43c922517462c1459947e58fca102261dc0a32e3530e638a933c985b5b4c1844c19847659bc605d46d061130168bc816888cf43ec23386ca960355ec43b49cfac0651fa494c0952da9149641c8da32765079611d9382835306a48f28ba310c607947908dab01da2ddc3ec852516b21d8c90984a113ae211c4d18b9b0cc224a2292d58103cb06a48f28ba310c62e0c0f28b590ec64ecc4ea89d7123225ac4d1852512534f3c5424525835247945d18ac70cc22f445cd8b771772469cad980ed172a2ccc2ef89ce83cb2e0c0d491e51746218c0f28a851252149443d8ba114c22e6c9e186712b6929863ea85d51036218c9824525835247945d1886303ca14945424929835247945d18863158e2e54494887b17422c0497894272b5524a654281a923ca2e8c4318525980a3f4c5cd41e5835247945d18661297660cc5cd867116ee54bc5d794ab172906a658e8a6103ca2e0c0d48b1c8a3f206c25281ff8c8a10dcacc41a9958e589c5d188630a3e2e54a0385df175e21ec3368ba103fe2d642529157241a27544eb87af130625ac5b496cd03522e6c5bb936b24ca1c3465441ff8a3e2e54a03887b17422ebc338866f0cda177cb138ba310c61a1c258923f27ba2e6c3a985c9264207fc852451fac4e2e8c4318ac7035a174428f8b590ec6455c4eb896b13465b34a348b9b17421774c0e451f8ba22b1c32196271746218c25897d110f62e8438987d5125230445cd87590bba04544d9835502ce34e42c882cf01d114262ee980283cb2c745308b1d03d21a1c2849407175e217c43c887b0cda2e8c5d0849d26420794b738b9a8a132b1c0d68b950ba214245ac851f17361774c0e8ba110da1c4c292887917461f543b18c108a132e542e88ac70a122e6c2ee981d174221b4389852510f22e8ca948b008a13302c284887910f62e8c9788ba0981711f425b84bf16ee2e8c43194aa98130034c0f4c078bb21a52602c4bd024638924a8c95112ce274cbeb4bf58fba52bcab64bed808e29125f5c763279d278611d93ab13c12f9e9e3923526052f963bf8ffa97a312e42804b09aa2e25a22b2c4b930121592530ca6115092c1e3b088408dcf0d9c3734b0589364cf2580cba116ee2e543898c1283cb2b1c58e8af5035a07a40f24afd8bae59c257acba32c4a2e82530c211158d294692789d293f33cd45ac8b77145628b42218dc513f25fd4c1e8b6923762ccca838f9c943b509408e820c937f028c53049719a0a3c8a3adc4c30eb522fe36f86e910251e6e2e1812e8eb706ec87b96ce8c3f1f7442e460f824604ba2c9c49d03d2208c237844c8acb194c9b489bf0082566a292d0bd2cba4302209c34722dd05ceae586470d0214940b9819595d2183a0b9d5cb1c0a1a04292864702e6452ca1d8161032a104c102c311040a0c1a209c7310ea6187c1798b23183232046eb8deb052a36ea0cac6810c8e05cc8a5943b2b96381429287311b5e352c0ca8311040b1ff4b3041958ea629420b9d5cb1c0a1494398879b02e6006c35a822904561b0c057874d061228720b9d5cb2d0a159470285250e621e6cbb49117032a08140af90ef015e018c03291051a5a596c1888e2902e508160ca95cb2d0a159470286810a4a1cc43cd8413222e1774bb486470bd6164c3de87c5117e140457a8daf12e21d4ca4e874d22fa1cfc64a80c32f0608141a9875a92e317acae586471c0a5da488b85dd0f361494b4281950aca104c2c987bd0a022bd4398897114392bd6b448af5097a01b49fe4a1d82e634f44a58e2892e3572cb4285651c0a5da488b85dd082614940ca85930a0222fc3de87310c8e17ac18489712d1236bc3ad4971a22e177407c97690d0217ac16984bd105e336a3adc525222e1774bb48e052b963dec59a875b180e077460445938d0216d42c948bfab96445c2ee85250aca065445f96852f0e381439897690c8e17ac78396891b5e1d6c59b48bf9c0a1cc434086470bd61d4c28084b12d1234f43f6c0f92745164e398947910be191c2f5937d2d1622fc7a98daf17d651545f34195ab965a142b2879b0d02445c2ee8e050bd6164c0ca965512e10656bb494470b261fb4ae596850aca38142928731222e177432385eb032a0f4c28084b7095e2bf450e8c9502b60374af78c1d2a3a01c250ec75302e634f4aa58e288fdb572cb4285651c0a1494398879b222e191c2f5815f015e005c03191370fca1f241e984051e4632546a584b7095e0b7a2c9d1170bba5da434086af0aca1f1435895cb2d0a1e6c2f58cbb2f9e20ba2b2c6812ed2511c88b85dd0c8e572c2f597070c0e2f7402786af0d6a15943f697cf2d322c04624867f0b26031c50e4b018972042a3f6c6470aca5da434095cb17ba1ab435886070a2e381429287310bd61fb47a98daf2b96381429291170bba1714bb48b350eb6301c5e88c088eb714947028b35222e1774a2a8b308acb445c2ee97690d02572c5ee86ad0d5e191c35a86b10c0e5c1c02785250f36511c70290ef015e))) (q (ReplayFast.packedGroup 6 0x447459a52c59592447456552bfa57e2a0c07d8a76a57f03bc0788b56a5772c6428c8b1ca51b5d4c5645285963e1c4c58c52758ec22e72931cb5d0eca2e7a927c5191731492e25b8504a4932a841734bbf977e2df424e8b90a4772d4c5be849b172148de05192b4a43f2e3c3d68b8c98831eb4620499993322c5c5388217156526664cc8a7f042629aa606ca890ec629da5e9cab90ec62b2a417cc0d17a51d1e3a3882ea3f3002c5674d718b121d842e4895099e3208c67889d31ae1314662787ad18a1254634289509e1355a432386811e1147be0cf97432cd547b601f9342a3bf206c8354cc39986092402681daa2770ba489d51dd9ed60e9c81a51d982f251ea8eac7531c5144ee7148e210ffa44ea8e4d115289d40f62f5903ca387129461c50c58d0219445ee894510252ff6862857c93731d844dc4aab8c8a1c549464a9597fa2a5403d8aaa97fb01dc03a8bfca36b275448c89a4a2a71d34abe465d8b96190c3ec865c960f126c7c6465d8ec214d432e496986c25d9a2afc7130c82175c3ea8b0712d214d48a99271027a157a8d3c7132695468625e93c302465162580c4b930122c025dcd791177146663eb81af090e0fc2400c7d7083a200233cc67901a5465e3ea93c923de499a8cac12f022651928bcc191071a4b3a54ec91d15092a6e95c86712c29095e54e8a9a8367095c0d983f4a2e7133cc04860ea2a71c4c8a94aef883a2bba307d7310c1e5efa8b8c181267523b644888eca2d3172cb7b4bad883a2eb4b6d46e78b9e1c4c3734ef78b0e3bda62dcc5b2479375638a83751ba945661b294a9091e49da8a9c7610f2e26744b2911b28b528760dd85b909a62872873c5c921cd454602580e2889b208c226514b99fe50f2392c7c10e49152e6d5854a8b7316e491d45ed88ea17b28a4c4d319652b562718ad4a23b18f4c434adb805e2b6a1c9c82b07253e8e0ac8fa2a22b0f44975510b8da2530a5c6c1a9171943be02592c4810b187404246ab90ce1aaa16cc21d05b1216e3ee885a825b1a1409650e790e25e2a2c6c86f0b19438e4329852a18b1444a3a444d892e113252bc64514ad42ae4379748a0ef02f488a506d90e64aea835c63f2dbd185e23f86169073271c41c503f8d02191c1888309018a5b9281ec0c72dc92a7623f8487153940e64a296b6a06313448ea502fa57e50c22dbc1f30b6d409e1c892ce9fa704441a798249f9f25143954fc19f8238f257ac76715e916c62d88638904f06dc9b3476b904e1daa7e0c61b10853ef69cb85e09f3b11fc82047a78222135410586713049119e26198091f2a130c94c87a704de180c2334ab190ea1f7432894af2939119e1c59299098608a42334a478cb21f0c0cd8ad303b64a7c7ce49f5859e27d22b4c4d12df2602465d454b836e1a04b0a9117148e17ac32887e115625c3c8b592b5220a064c08f8569231a152c81c840a9eab06dc558970f2f9906763f081c3099e25fc3e18f55033a5c1a7d8d78521cd34f63b38d3c9f3b528c4094f9b8326066408e4f8f891652aa7c6c76726b252da7c2c5eb0ffa45f27b1c029032657927b0c5bd025d3d6e95f90e2869f08a4115834e9eab070c7aa48f18fc223c27aac7e1081118ae31582068b8f316c347455b8c76171c2ad4f53a2364b6a4f0c2cf144a27827a5c12f286938f6341935c8fd738f41ec427385ae0b5436580290fd609ca7a2c197048a0f5a79dc10d286a57bc12297509e731d5c2064ef781da16fa08fc1b7272e047c77b80289e6b344cb448f909e5f123c43583652426104493b4f1f8eae102a783c041279910262678409081a0e34136983a9df306e404481e293c30284bc089e09def3254bf5455da4e21572750c7e12acd394e11d95711c7b49241eb47578c721d5cbde4ddd84765d426e4d2d50f3136f60f984c927b528ae0918a2a927b24f493a4da3899e45ca6c5c6890cfd07160e28c1d0c0656fa135c26b0569079632981e49b071c5c2b049f593ea58ba6bfc197303135ce2f987b52c5535b626a8d69284a04bc66c4d6989aa3a8409186370419359e314862b2391359675691c31f79352e26a83549a7b03ccbfd4d05803206d49c94cdb86125b141864c598d72316265dc771025e46d2552d1c726a92a6e55284811535325633b820698b719c41034337890e0cda62cc6bf0eed312e38b8796989321d43b889b30cf24d52623c4d51599047e9cb811f005116e632984d3240a4cfcc1a9731175e19dc2dc957897871f644234af581e660ba516c23b26ae02849d5974d032257bc9b94a2b836e60824fcc4cd285d261622d898493731724a0b48778d061f5c21187130b96478429a89af13722594a2e48498c8a01dc97046e78a6a1b9a0d4cbc315ea2c740d491d3170628b45158877097227e454291cb17462ddc3ec88230a6e11f43b1836710922fae4eb89a32f252f0e5d08bc316ee21b40d48af5163a474c5c18a2b145a194c8f28ba32a5e483493787af13ae2da44d192272f7e2a145f58536978706a457a8b1d145a159257ad4b915ea2e844368bc3150a17546238b77182e2e8c8f989d7134656049f68b58988f5f3c57a4bc395ea2e844368a2b145a06a4ac08b592f9e2ddcb138ba323e635ec4ea89d716d224644b58a2512525694b668b33173602849648b058bba05a257acb8303d22e844368687160a2a142ea8bc316ee) (q (ReplayFast.packedGroup 6 0x1c663dd93068553108407b871900f226dc47782a8aa271eb47f854cfa99e550c7c8550d8302066c8ff81a8930f07242f98986a71b1dc49c654ff96d614e45b254fd97162e244d38b8ca9f703bc1b38eb4a9ef2a0429c8a8695e72bcc20c841d1669479e29c8b8c813b06ec0cb809c9acf2c7458c89a716351a4626a91e71ace1a42a7ac8712565162e410858a9b87370ca4e54f18bbe5e7a9f3c8632b9d49b69f38abb08222af265fd23d0cd6501c328926d197e06ec91298169f1f21ac7c74a3b96ca2e5451d8b72a7cf106c2138b5e930f068c3e589868bf3146431d87b527ce17e2a77ca61170153ae58d8a611641539e1088b0ca9c71f84aba54e183d22df25ddc4d10ed5256e4ad8bbaa8db4c2453d4bcb90e2218c5c84bc990c62f3a2afc8670abd2f1ea368a7e978b2f2c5e28bc714d22f22a6dd5e129ce4ddaa6cc0650155535ea98835480cb01840329104a9a7084c58f437386e6106427f54d18a663182a62c5330bba3182a61c71316e552f6bdc89b096131c4c2e58b08a96f14645c454a58a722c72a48d247172d520e5b694831595523e29c84a8a68f4d1c4ce52178c82485aa46c18117b1182e32986810336182c7845489951233c61088b20907307a46784663a7d24bbc6dc8663107104b63ec812c988747fc4108b86931307244c4841f188547e65648a8704222c7a620d1f915fd20de6208836960f208c5834d8d9b1a5fb4bf44d8d82a605040a68d8ca16b032c19e94d098072eac6018bf6988b52240a681531b21113e411844e97772eeca7a8c44977742d45dd4efb83963beaa44cdd1028e3902a41c1a3130d35ce5b58ac9030e35ca93acba5172e2e7493a9826a8fb52fca17547580162c5a66cd42519b12f06981875923412eee5e08bbaa8db084458b543186de0d9459c434f89aa0444a18834f01be1612a33d2af099a50bc5ad945d81da439a950c7d725415016a028a86a8b7194c9b454598ec22b12a2ac36f06f229d2a1eca83042a2c6aa1dc37506f229caa13d427164150de3b289a6a51f16242ccd28f0b3150d607d90e6a8671d842e79562a86304440b05427842a2a22516ca2d03c9508608a85dd228127be2ea89eea62f128c20b83f2a3d31a143ec93172ac9101e40d87d5080e47a2709c38d1e3d05460a281511b19052e0a58e12a82f262456e541389222c3aa07c05d1565501610a8b1ea5232a1c10b8ac8a28317042df8627252137de5a4805d161909768a0825c9a9b00440238d4c9beb37d46fb4f65a0fa0a647b24f4f8e0a0cfc7a75401a86e46ca7b0cb4d030e2ae21ccc17b073137de8428df70aaa41ea289c5130a2a3d82931c76324c54ffe06291f0a7fb0c149975399a732345a6e1c6e12f5d0a161428dc31f2546ae36f91ab2a854fb63cf961c9acb1c1419f86cc9a1f343c6b24f0b9e163cfc6e9829f1ff5262e4c584af29054f861568577008658828d5c6ff2a0a01bc8d54f4f9e9e1b32525ca4b2091480614e90489497073c78b413ba402292c09d8eaca2ef1be42d99100a26304f4a6c4da180c244c218ac31530bd364e02186f6850b370c1428f3e8897368470a813b1b25092e3a487790d9a52fc8bb42498496092435793e087cb0f942258c3ea35701b48d54f4f8e0a522413c80170a621dea793c6df230d21563ee88549e0b583c69b479b8d8a145465d879a9bf30f04845452ba9320e6a141cf2727da411c1418f688a5314ac294800d0d5a09e26facdf920fa155c6fa4df98aa2154c6fc43a9874e3d3c1d48eee874f0e9c1df8f04a7db524479353dd8276050c0154da1826a051c6d04fad84ee09d4356800d04993e7e314980e90ab2154b97975494bf17ac52f4f279f5a3c9c14e8f9e90af1d1437c86df10ae1dda0cac64703294926437886517490a161428dd290af1dc4097822b0686215a07cc0f90fda49229edd3db2b620d8c1ae8a72a7b72d4c596835f14fd4f6602e8a70a79f308418b53c38df21c0440a4aad90da2ab28c2c6b930250b8617482e09d4f1b7c8c24cdd85fe4f02107d2df041d0c5666e8ea7062a3a7a66ec31919b94ed62aa88e0a3db47b415e47478f42115c3a353af8086553a9bbcc1d0815464e093937723254eae0168080a71b13449c653a98f5a06a29ccc00719114e2e9c58d93026e36829c9cb8f10c22e429c5c13d029238529c2c0ad01621964bf55383839e37ea9bbc067024d4dce6af8d4f0bee32da9b3d13f2f2d292e0a98a4a9a1f343c18d83191da13c2e7858db7054a3da2785c299052e37e26e1cf0b052e0a046e1535d8a9a17829acc32129c51e6e289879aa6971534296502d845643ec816533180be4cc29a1c57725154cf603182af26694cee1829536a67315bc8a35335807e057ca955333816e0c5c02d95f0a6630574056528b8df20ac494553218dc64ce28f5c0b70266036a203c40723d54c6e2d99360a58b4b14563455b828e156a982c03f2ca1389608884d51c494a0e9418b90a5fb4bf4ad68b8709162dba97ecb7d1722125c5b851e78ce219bc26a91e6a5e303cc5c552eba5e24bac5a8847f169d4bc65be8b5309262dc291dd23b25e212042478b86a5e32d442428b5ca5d712042438b6ea5cf4b9c5a9837914ed4b9e1b3836514fd4b962ea85d11501301e3278c06a5c3498c3b0876316ad316e0db8c5a95f7002c5c74a6f94de2bec03c8ad8a5ab) (ReplayFast.packedGroup 6 0x11f40fd80f7036210846c99053128a182c45d95b104a60fd448d8919119a2754bb692c7028256fa829c1a90f5a53acae087151fe24a947f54d938a16217c28084bf08fa03dc98695ed0c1606a25f3c0f717912f3e9088c38979307ec5db4bbd8e2a414a5dbc5010a1621e427040f7af9e03da546cb0f14e22f9c59046f3951a470c3798b4c951b2db4379c715085a3b1a1afc12b0bb24cc207bd1d301ee2c2c8e9962701ee2f24ac086f3179e2ef45468bb724261d8c1af98548de7474cb1380f72b4a560488b85c50de52f9e38a876317cd22ee340864d0c163c8c6c988ba8de72c3c5898b21094230e207bd62723a6560407b86f30a16217c59a8ed594e62c9459b92dd1d4b0d9cc3c49458d02445c3268ed50e625a842b78945195a1f2430340f7ab025694b13864d0bd61404285885f222e1a049f285c523a611f407b8b4f18722dea07bd5a92d12108479a95f1103603dcada877902561fb475255a5af9e56928cbcb0f1626465c59055a5ab025694b13961ea7cb2e94ae793e52c39587e280850b08fa217c59a961d974a2a1c5bc8b5b2b5261e49a755a5ab0256923ffd5cf0ffe4f94a7555a58352474c280850b08fa12d442f95a52c272cdcb07c7ad241953ae31e94eaab4b18f43ff94eb8e2a27723ffc7ff08422dea75bd4eb14e13aae5438b9d25662d6a752d2bf1d4a2cc45308a729d4b56a47558ea51d3a3adc210832d169d189e313974493bb1f543d689dd25b952eeb3983d8a7ef1c54b6152f7ab4a03bcc2c506b904241aa294c82102e606a429495cf174a55cc5ad923f0e622e5c38b865d173a17749fb92f72d6948fe0b981a9175e19b4338923f29762e7441c8b1e8a5305cc0d48879280e141c3988b97097e1c5c28c8b5b18260d84294900cac1b05cc0d487ad10da17a4b0f89b0ac0b05cc0d48ba51046573c835c46f20d5304e5ad8b9704aa1c5cc40486790ce304aad6ca7d2b5a29ac5438c1314f5580e122800f0c8e1a04a3255fb95962acc55d8abd2bea164aae4d5c9157d0f3653e83cd14d557d64318aca879b29ec1e68a78abe32d7412a8b7aab9f21b44318ba490072e1455f8b8716a2200c5b7526786ee29ea5e0c37714d51aae5c28abf14fa2e1c5b795cf0c8a0ddc38a92670d5626bc5c0911b1781124e249849b169d57b65c2911d170d57961bb8a70abc35704adf55cf957e29f4ae4c211162956fe5b6846f2b7d57061bb8a88a61b2e145c38b6f16c21c5440d87af0ff626bc88d930323e64c343ac8b1523422e02adfc27f16da2e943d787152002597c7fd5445970a2afc5c38b5116c2191440d87630f5e5112adecb6f08de2d7aad8ca71150e29f448b8a78892756c424984a1170d56c65a8849716b90aa612a82a89e7704540978f3aab5b2a244338a86ab530d841bb8a7695cf18f457351cf963e473c5bc4c3da8225a8a3ffcba516ba2c845bd95a5122a26bc3ff4c37986e14e461e559f90c646d23ffd4110e2a1ffaaccc21116422c4c58788632ae5564e1088b2114262c6a911d2231595563653d8a77150e200c544558b98120b5aac4cb6b223a2db296ad2d5166d0fae13b827507d61c1ca49806d220935beada8d6e8bfb18fc2fe55758baa581a8e7c1b10946473c8f95573ab661284c4251b5836246d48f953e5894a128c5a74803ab661284be940f79c1a1f644ea89831232200c5ad80f716a94f560118017001e007c9f24325864a499a911cab31572455c91193d4a91352245654bc990da2f22a32d6e5040904960929464aadb5fcc7c2556387c2558c1ed53e5843a4f9216bc30706220b5c3a65567879e451c306479b825e04543cd5563879e60e2aaec7390ee5129e188830d048e129a3cdc6b30f35555e0cb81db2a9f010c02083e09b275a946c981da97fb150497a8bfca8fb1ecc41a51af832e51f203cc079235d55163b197acaa6f0ba40734d8380f2360a96bd2d724254b2e0cd87c325962b4a928c22d24a14a5640392949817302c1884cd9897a3362a98c00d00322742a97c6af2af93256a888c952d1154b611686b5044e1b1c3e383d8aa4f1ae497c9498aa3b524c9e6543f899a50fa3f2c38f0fc93a3672c87f51d1952d6776904ea8fb09041f0543f891251f4c0354338b9252d29fec863286546ae15691aaa66704dc999524d8c7649328acc86b22b124f6435893ca75f5a0cb7445138a2650fa950c423254126262188988832b1a040ca5177868a45da982c15b27f90e9e1dc83a6a3d700b48f54d3d85564eba287c159260909ce1158272810b143c04249d193a2067a204d5e1081116d634085b4927b121449e4d058be234120ebc04103ad30464318c108b2b21c42ca485b897e216a443c4a11a7921262eb884885270a4c443492d8d0224b21c9c393269a204a08ec123025e04729cec24507c2011c183482d905a4e728cbc4a1232d4b5e9118968a433544413a81c1243132ce26a95c11965027632b809c9a3b079c10545a58c761692666c1b72eed305668e8ccd053a344a2d2c1b10fb2179434285a525ad25c604b8c148cd325c4a8c8d068b4b06c42f281e90c7614d4311866911921694bb6551786b61e42983d30714ed4e365c28dab163d4c1e0918a82a45f10dc9174c138e2a304a780cf01201e17dc811456989a26024391960d0e3215a23c9c70d0f252eee3e1864b229d23be5dd938d025d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dfc11f823d222a151a2cdc08f30cd151e30190fd05aa3d8a287c0f7093a589c8e995810a0211f4285850f047e08f42cd868d0a8e06d42f481db17ba069a2f4c0f72c4e474cac08125093a5d64280847d0a1e08fc11e850b0b361a342a381b9036a00a416a86030c6a17a40eb970703521b5416a919d2cb60e7487e46d5861a522ca7b94ff0f6a3b822a3c50b10be140423e9627272206042a386ab8a3e25043ec8b788d1b2dec5b68ba51732105c3d7871320cd166ebac885f024a11f4b9a80a72f6a5ff4510942d1d563adc0958603035618c42e286890a2e504495f87ed2cda0c3406a868d25b6274c4ec895f119a080c332859a8d1b2a24a7d8b5c8bd3142c42f850108fa589c31b87d3253e5ff40c0851f0a8f2f740d4451f8a3e4b6c4a089d316d62e5c87887b5276d147e5bd8b6d174a105cbff450f856a5dfc15e87070e12029c0eb8504893b03dcb1391d32b0204942858501093a5b249be87cb2caa4dfc27d86db21f61a0436595b52f6a28643d187ed1a191276b1391d32b02194c24e823d0562076c0f181b5034e12ee88b93392b2d1276329849d0a0211f425d81b9279a029ca63850587de140e53c8b6d16d62d3457e8b648977194c9c897fd03c601040eb86fd2db2302a24ec6370c5e51dcbfe86b12d6d0fae1f0817907b107fead88a7a801b003478341218236048490d412983524a94a8940f783fe04a407b8501097229b2094c12907d607fc07b885f0a0a12e4431948889271d8c9e392352f590fd64e98e0727cd04a61f581ff01ee54a41fa8dab0972070c902917f0a0a238c10686770cf604a4314868f0b8a4ac424987d3093a56a428184370c8a56a4b514129881a0d2c034916f0eae04a42a3868b0b75127653e8a8914d629dc543843715550fd624e83f52b52140c03a84bb1c0a21ecc0e86510fc24f2c0d488150f521c34108959325a6176458c450395962ae455f8bd317d64eca1fad5a914fa2a2453b83f5181a4ecc43d981d0ca21f844eb85c5102a268c3c9449d895e141443d83f5093a0fd425dccf123f21f54322843704222c3c38a87630de512765658ab91566488c56484a5057e2bf461c944b1586171499643f594e22a245358a870a3e29da1f5cca503ff07fc280847d0a1621e442f94b901ee2cd476a84bd14d907fe24e80f70976140c1f58b7b1036218ca5c850116f211f40ff43eb81ee127425d8503083e0faca5c85012b9e12f435583f5042247e44338b2087eb56b454443eb883e56a41f5885f2b9e14149588f7b04aa19ac328968910be0fd403a8fa51b82370c0588fa70d1a498a1f5c3eb10f6143c40143eb883e14141f582551ef5143e2878b5d10ce2d6a287c41f04aa55cca678ba48a0729ac55f8bc1157a2b2c24b95f524de27544eb89831346140ca5c8501159212f421087150bd257ec9628feb0f52445cb0186d48a072f4ca3f44bb893a03dcac084bb0a062dec5a788630ec6143c259850510f62de4a0884370c8a1c54379d3f52605143eacc8a7a8a0712ec28184b31e424864282885f10f6563420f95a90a1e2d745ad87d90c8a1c54aba450f80ea107c12a95731b822e9428786451c5a053c61e4503883e56645388a892b3e29da25dca6b157a2b2c55c95f5093203b40778f211565127607b88790a0621e4282847d2c4e479424e84bb14f6084458944bbac4e21e4282847d093a479420f84bb04aa0fac43c91e510da47e43288bf52a2a3e921f5c3eb1f5112ee53b8211161d0fae1f595071e21127643c91e514d62afc55e8ab3157206c40f492f701de2b2410192b1119619bc47f93550eb225a224cc4a10ec64b5a07bd4b901ed0fd653d8a771512303412a88631f72370c7db435fa52a4fca07bc0f7166a03dc1fa850108fa12ec25b850b10be3b5207bc3f501ee54a41af85010976124e5438b85174a2d6cad495cf30f24eca1afc3f52a5203dc24e81a906be12ecacd849308fa06044a08498893b0fd4a94945b0ca606ec2f58945195622ea24cc8212b9e5434af0435f89325c841af8492893360249028c9686bf141442f97212b3606041af8a8d164217144cd891a86bf5c84a2d959b0082060424c849d128206a488b8945033617141af86f289332084282885f2e42566c5ae8499138a54345b649c5885a2ea248dd1170351124eacd8181170e2d4450b856513362c540d484a5179d0fd62498b350926142c43c885f0a0211f41fa8b0b097a3b52249c65307ea124c58f8a31145e479466695cf08fa12f4b0e44938ca603dc48d8bd9036e309c8f2818100825aec5de8b6f1422499c5bd8ccd19b21c5424989410a6e06a490889c4977b06dc32991e52d7610845de84bd0a6e56a412a8f34977b1084bdf8a15146a5acc24b8bbc92370fd407b8b1516265794210886d0a0211f47f1846f16222edc25f860b20a50fd61fa80f703f62edc28084bf08fa2cd45948b2b122e2c9c305961303510fd61fa80f7150e2de45c281b103d2125448d885f2b9e5e7ca3c85030b8a06a45ad931301de2e74bb68c0711922e5c9388cb892370fd407b8b85104207a45bc8a870d0e2f2428084bf174a49bc2c989d313b22dac4af88cd0c165db40d480ed01e204d4ae98b9d0b0e43ac66b8b9687eb2f9c285885f0a0212fc23e80f707ea499c5bd871529d606a44a2860b2b7a3fea1facbe70a0212fca08850b10be) (q (ReplayFast.packedGroup 6 0xe3420246fd969a4ecc5b045e98c8a48ba25dc3b11fb5127675293b2885b10b483342d78baa12841b387630fb2273a0fcc647222e181c2e296fe824b1ed40c3958681f31ca493f8ccb014e450ca1640f794824472055c23b2a4e0b5cbbf81f909765472006c0f7001a08ec2f4400d824a51e40068bd12a5221ec09286810c8e17ac07b80ab0dfa140407c883b2f0643447c2830d105e0b9a07cd117093a08f407c85d92d091bf6055887b024a003407b945b2b3606ec9e885e9047e0aac5ee916527da102a2f4c49d024b142c006952910f617a409243fb84760f841f5949517c618449ce93652cdd049607b8125047602ac00685010a060fe61f083d917c60fec1fc83f70082459a2f4c12510f603dc11d80ab001a5d349e885e910ce0ad22f4c50110f60fdc1ec8503ac9a58fcabe439998862e92092c50b10f61f2c43c81a9001a03dc280847d09720494379960f23f1049643d87cb10f2217c0d4945b2b3606ec9e8809b0302069c2f481790f6a3d34155840b0fa6049496d894113a62e5c87893b6824b2e948d38b9881575f3c006c0ab01ee08ec24e850b01ee02ac11d812510f6549c2818501097a5dfc0fc800d0731140e05581250a0512565648acb092a250237dcb6f170a108caf6449595662afc24a8abc8a07140c07b823b10f6549c5db85010d56524ca4a86fb25fe443cb3a833b273a2f8a37dc0f710f61404355839921a2585c19d96788d5708ec61681f92d55140e43d80f72e9a0e6607b823b183246740ffd63f293102ae055850a82af0ab41a940ab824a217c43c887b01560c4c0ab83990d02191c2f5831301ee140488b853703fe127411e850310765d0c0718f85061a0d046c6931d0ae235bc3a395968a0712743408647125a5c1cab4919d2ca6530499c903d061a0cec15d43998f9606a4280853703fe0e6437991f916222aec9dc8b5e873306a48fc95c9130e57ea0abc0ab062621ec43c812501ee194c280859b0a6e055c5718681093a089c11f823d1e12064c01482d10a060e642da8bdd061a594c81e439983fe029cada813b07322db45b58a6116cd0e6623783988a071a0406094ad1f0a0c321cccb8529de2e1a0abc50108fa21ec43c81a902ae07665b6960f16d5055e43d87cb01ee140423e8653015621e442f8125079a08fc11e81d90a0607643e583cd044e06a43da83130a0214dc23e939103b606d41cc82b103fe33ac3558d0302ae05049428fb513d6178429f8ed3075e3b020ecc0a72ffa07640ed45038302069cbb786ab036a5ada1e6cf4d23760fba055c87b10f2217c09280f70a062edc2808537079a445c24e823d0df617646be80aa8df71a043239463147a03e441d88df2e864b7c9f140f98d02191c2f5892d2e0e1afc3d0919d01f240f4186449d8d02191c37e800f28c90f36280847d03520f34ac48abb16be108c5b543cd8f9606a424e87b5079a4002281c87b10f2217c09280f70ca62edc280859b17b2309c0db847d030246ec053809b2d76140cb5886fb05621aac0c991171f7a00a2355c1a90f961aac34646fb85ae4df47a6449d88de2dbc5c2841728890f361b383cc85af5dfc39596d92a5d0496a5c849d024a03dc11d82d70e0e191c34096032c523f3c37d86ff29b20aca383c0f704761c1cabb931923da4bfcb69966e8e0f08ec0fc92fb29260fac97f86111bba4f3216bc0f70476193c16b96030dfb1a0481f956d04090b5e07b823b09f65f4416b95772efe027c28242d7847607e4393949521a20b5a27dc23b09f655dc04f85052efe12c416794150a8f291461645058d5a4be45f1958489f708ecb1381f9292612ec9e684b1282a2fb46ee44bb8e42193c2b5809f17c6068427d8d2d02ea18e2092c49d01ee589cac085010a1611f4259885f0976141411e81250156151a36ac13d154502ae36a937d0156237cb4240ab815661fa36ac6470bd65134b83801902ea4c74a2082ba8a8f140c0d487cb0eae1bcc35581872519049607b849d0976141411e823f2eb2142c42f96270a0212ccac0812508fa151c36a81f508aa5fcca26945306191b5632785eb222e1a04a288f850bb21fb487e830d26fa038c00f944c8a8f06a43e58ca926821bcc7558eb7025625043d692bf1ec21d8c771450581ee140423e95812c4e0ad4bbf82bd26fa1c1c384880303460fbc281809f2cb6302a25dc50b10be1404259847d093a589c38685470032141425d937f289a1e4a25dcc090c9e03dc158870d0a16217c280847d2b02589c25d867108aa1a3c186856f28a6565c36a4505893a151c46f80f70a0211f4ac096270dfa1412433d65d18151bf6393958a8a8f1c3407b850b10be589c28084b32b02049423e849d0a8e089c11e82b10c0612ecc3f937f0df61bf43c98803a89a5c1c0ba91048f2706a43abc6f323f22c0c4ee46f3a9062e9225dc0f7047e089cb13850109665604092850b0e4243ec25d87cb09f644543408d6f08c912ee07b82b10e1a142c42f850108fa12ec36ac1a922865c1475594830c7a27722a3d3cd0a8e4bfc282d37f0a09151ea8d809f21ca1c8460582d7234a1cfc8ce80e301861b0ca4d90fc893b03dcb13865323a65604092859b0a8e12722f4cb6b128230da2a3c23b144a5d349e680a72d6200a416a83092cba143eb2d977e893b03dc329859b2c4e474cac08125093a143cbac937d0f96) (ReplayFast.packedGroup 6 0x49040ea425b825a096c5a28b41025661a41c385df16861d4c2038b4b10ea1f7484d846d08ea2cfc59d972f24721d6412f44079af21d8412f4387870e2d043a99087202e13c482e425f934e2d1a12dc387168204acc3485dd080e2d2424988751696097c55b825b167250c4ae18ebc84bf04ac330825e89271d4c86044078256198427d8b0c870f1744254437f8f523722095c12b025b04b45a4412b82562d04073887b14ea61a425494790ea61aac74393150a5104b6a47849282571d7c586812b169604b4236943f167d04b60958b4b28aa29d4c34900310ea2d2420384930f5a400462b8ffc825729d40958b3f090a11b40968b4906fe146c59c437f82562cfc53a9869093904b6adb849282571d7c586812b1b562cf2095ca7530f61d7c586812b14ea28acc35412b94ea04b45a0837f025a2d040958b3914ea281c50183870ab6135410b97bf156d156e5a0887d0a37096cc35438782562ce43488b4b025a2d045a28a7528aa4e7a096cb4514ea04b48f28b4b0952206c2a6855f30ea2d22096c12b16722d1453a812d097e5c82096c4a90a6a2c340788b4b103604b42af8b48825b2d2c2548b0d09c661a443d8e0524961aac59e83870c7606c4096412b82562adc2b28b4b14ea539c53a91e52e4904ae2b28b4b06262d14c34812b0a36479491485b916922d0459f8b3d124e124a095c56516962d1453a80f306262c34095821514ea61a45a0976910f212a435580e70ab6386a2b2cb4514ea15942e684a88acb206c2548a750aca2adc3b380f330d214d44208d770faa2c3428d8b488acb1d9c0799869103612a42e6884130d20844586881b0c3a1f6463a987d1679146e53a80f330d2146c5a091d323962c0459f8b4b167a208c3b387d924de21044eb8b4311fe4aac4438b228a3729d4c3484a90a9a173429a97df1696123c40d8c7489272d1c24986470fde12a4a3c851b0cc205cc0978b4110fa2d14501906d0f4e2ce228dc40714e9124e5a384070fde37dc5a0817314e9101e28d8b0d0d7a191c34087ef0bd606dc254854d080e26049148b41167e1c4c1bc846d20723fea203c6bd222e171434081b72c2a1fbcac7840716821594254986914062d2ca088cd90e26124c59c4407895219042a68681036e58543238b4b1862066c2038b3a8d7b12a435e97692e4a2ada35ecab70fde51e443e8b4b0262445c2a685e10bae1c4c28d98690faa124c59c86bd13aa4c3c3ac91a116191af6c34851b13065c2c59e8bd11619146e02e8b410a36329428d8b4b30ee1f5440d98692b36066c2548713167619043d792808a371af4c3b84a90a9a190459e8b4b262e146c59d46bd80ba61ba355c1a9168113eec34800a8983130427d468da1360bb47ec45a58fd206ecb87897f09a6286c517805d13f9151e10a8b188a53051c708451fa03a140e80b877f204113ee85d8785218513063c0878b217d12965a98b91094a2c5a24dc35b0ec60b049d9849b2e2912e60f28354892b1eb43da8b6a874f38a4aa58cfc83b338a44408cfc82530f44ab340ab83d224aa006c1d9001a04a428084c1097a12cc8ca84950a0652e40b9850b097202ac42f847d09f62e145bc8ac90a522cd20ecc00d02e606a409494b90a16217c280847d097212cc26083a70df641ac0ec43a7801a04a428084b3097a13048ca84950a0652e41d3850a8a072f6461381b70ca6489c6ca80a10b8e0564bad43a790be2b241d38aba892b1ad411386c322a50fee1b08c4a87e71724a198761133a1e3a094d4b9025109d6008802702f24dda0f2c1151e9506fe2f881bf1c2504a69108c1707e600340948b1f174a1a1c40d81730a0206a423e81e5096e12bc5ad8b850e1207a44e989d92ba643c4466858704ea2b240d6820301da03ec5ce85dd21d650ac0b491411a7202bc5ed957f0f8e0fea13ac00d02e606a435e94912b35079600681730352179423e8ba510362c7c3438b79269e1f640d889d313aa43c448c81e5170a13840f4923f2ba62e5c2c385a50c762e74a62938083cb2de40068173035212c45ad81e5159256cc31f8b351ca608ec4b884510a8d07965bc800d145e28c435e8653145a1cc477c8b3504ea304a094cc1707e600340b9850108fa079424a84b70a3e04a411d850307f504a6006817303521eb43468129166e290496a4129835210dc88e8b5d06c21c540948fea8d1b18f4b098abf15964fdc559451f801a05cc0d4959b03020e664a08398892b0794006850108fa0fcc0b9952d0352305ca2384e109f628b43558181092a1416a08894127ae108c5bd44fb801a05cc0d4961309f6141437d84372c191416a758aca89f700340b981a92c261af46df94110f5a53ac927938683cb0034280847d02e606a41f9850b182e12c4257851f2c2608ec0f2897109f61414bbf90e12db252ea28fc63d0ffe465a216c5db21610fce28583f316d600340b988790352140423e83f32c1e2db21f9c50110f2217c1d3800d02e606a45d2881b0f6a0fcc0d18ac91ae6581420a8b85095e2de21f9c00d02e606a435e8b9723fa47d21d3c00d02e606a43d8863d0a0211f43e583a70de61f541f9894114ca4b6a1d3c00d02e606a43d8850108fa1f2c35e83a7244a36fc398842d2c250e9ea08800d0d7a18f428f818126ae482c1f797731b7e277434643a59e060e9c1dd83a51dd51c269d98b848e0f))) (q (ReplayFast.packedGroup 6 0x1de43e385dd07f2090413b818107b60e34087956f25ea07342998ac3251a493213bc50108fa12bc0b981a904ee25045c24277801a04ac1ad81730a16217c070849b058203b477a91c502cd097e48c88c11306108c12f40e184ee03842808399087e305c05086a2887f489413b439984ee0384280847d0a16217c9ab8181014212fc4638173297210fc0d4839924e91ace7fe8393a12e0b763c0908e81c31accac0801504ee028422f81b50cb2166c95a919f2f024d5c00680e112e24f34121860300520f3c9fd961107260b7423246b3802a09dc050953f26ae0604bc08653118e05cc60b92250a161404ac0859b26a606a442f80e112e24f340da8603079e00a460285dd0d121fb4232881923fe49d2351cc2709c109de0b9850108fa142c13b81a9297221e435146ab801a04ac1f096d32c9a187467e46a3ac262cd2346c78b210d15961768db084ef09fc0068277198624a412686e50dbe1594346829185223fb2346c68d05120a34832468d9f660a8c7d2461d801a33d2148c29120391696428957e85230a447cc456584ee09fc0068cc3125209343568565136a516c7d6456584ee09fc0068cc31252093428086ad096e09ec3298ef884ef140413f800d0256156c1848e29018a5eac35786b70aca1cb4791833b04ee12bc1d34565818a09fc32c8ef90abe3c8c4df869f03b5157e19d82788ab700343a943a7801a0e9c09545299fc63fc41e38f3c8a3749249c943cd88a214020cfc3a307de3d340bc83cd033d114e2298df91ecd114e1dc83bd1f010f361e69597002a0e8c1bf83ef1e9a05e40dc8cc900510f3600a83a306fe0fbc7a68179037200a41e690d51056114c28d8c0f002a18c433f91db01a2089228dc3ef07463d348ce90d488a700541bf84530c0606e48f74067802a18c40338603221200a228ac6e12de9144632c8812885b34649498cb087530054a9a874f0d861ce4552401b804a004c010801b13e60ea4919440f86ca123c93b8ebc87535c3c51743a58fd208a411684d30386103a1bfc51506fe2834113822d002600940cf89f3084e3c0a1bfc37f141a14541d2822b075221d4517805d0b4a27f450898070c2e28521d4ca0d28f2089c0128013045a069c216821e874b089c11683a5141a0ea478143a5941a0e941d4c22d044e3d34b64851124fa5c3c50843a5844e08b41d283a88a232834288851586fe286a288c227045a3d343d48a3508ea382a27dc22b044e59f4710812a86130c2467e812a885b1b1c35a87ce86ff1b1c113802500261ad41168a0d06fe51e464f87cf043d0dfe50686c7044e1ad4116887b0f923d32097c00d02561b0c11582270d6a1d3c67e40e78d5a5182072c01504564f12070c00d26ae028407280e1279a09f4356963281cb005400b953081c30aecb4882b2804f526452190930499008e06c875301ce398200ecb79170a49bc5d240158d661aec1bf801d002a1cac360874d0ab604bc51385dd2225005600a837f085a04ba00ec01506fe2b8c0704015802a0394362837f0d661f1c35d8529146221cc00e872b293e432200ec015180e04ba00ad59109f60dfc0978511002a0074b5c8ee5218e5c141588c0a803b1acc0979341144e217c1bf8015004e008c00e852914625bc4ae844fb81ca0dfc35986c10eaa04ac36287c708ee14a484c40e581ca14549d484fb001a1b04359874f06fe04bc28d866110d1146e006812b06fe5e244f6851b01b220cc73044fb801a1b04359874f02560dfc0978879288e5e249d489ed09f627bc2ec8a628a2b03941bf944314b90396072885f06fe525c35986c10e9a1b141bf87c700460034095909908e214541718fd705da408a28ac6b30d821d3436485150f36511a28ac00d02561b141bf86b30f8e5e2474280d92fa2279a072c6c506fe1acc3e386c10e9a039428a855f001a04ac866909910f2511cbc48e8505f6408a28ac6b30d821d341bf812f0a22005428a8023218e5c142ec90eb268233fc1a28ee509520ac4b1640e58d661b043a686c506fe1f1c072855f218e279481140e58d661b043a686c506fe1f1c00a8023001a04ac17190991fae0bd474290cd01ca21e4a23455f86fe297452d853914b1156e1bf8a308a530dfc00a80270046007451887ad2ba1146e006812b1d0e426c17d902489f70dfc2888a6713da0364aca4493892613d427c904889273ff42798fec86ff0dfc09785dd288e101643a980286ff0dfc070c0e113ed0fb62a88e0281c3278c0708217143d03860068015004603841f684a9001a1b04359875087db003401186c12f5614021bfd4b906fe287c23a801500460074abd80272466104436086b30e9a41221bfca1f09261964097957b0a220054362802700461acc00e89e32466283c56983ed0baa21c427d8a3909164d3c40d89d313ae257c70389a324b620d4a3f879902561ea41bf87630e1a467c94f8a0b2682543c11d840489f749a410a89fe89533384186c30d0255124e00a802301c5119e3469024880f3f8c7ee83ab200110166ee949887db287c1bc89e2861f0c0c4a542f3840241da112c30f05e604aa110c221044a0fb21c3c38b07b2130c2339659117d096e3f09136825b46c41c5833f080904ae096825b025661a40b9887b095260745a394070ea6177428c90b9168a4dec3518407101a2d2a12fd3bf254249940c082530e1a) (q (ReplayFast.packedGroup 6 0x10545b84329a0123e641948fc2945b2e643b08b9294571414103451fa04e4a5c26c44c18982147a514cb7117222b045b1919b16f9289e23b847116f928865c7960f1721287e3258f84943b22fc3e083d8941b46c416a83f88f27275448c87668253192c3e18a0d07b60f84394812885d30ba43c94a1985d233da013c2e9004d285e174943e80470ba401143a985d20ea2507c2e92909076617481d8825750340954a0d85d2558a505d3d502550036006812a940f4e740954a0385d247c21a7c34f0255092e174824a84930ba412449ff85d2337a4fec2e92ac12156174885493ef0ba49ff49f585d254e24f8c2e92a8d262e174898a93df0ba4b1949ed85d24c2a364c2e90d9127ae174902e93cf3d1409549e5ad3a04aa4f1c9f5025527866ee812a93bb40fc09549d185d23d6a139c2730255273eb3c812a938b5c4409541c5838a04aa4dfcdbd02551aae355812a934f3cec095499199b604aa351c6a30255261e1748cc693030ba4894497f85d233424b9c2e919a525c61748fa292d30ba4667494b85d2552a118c2e90461078617481e0928b0ba48eb492b85d2449a494d25f0255249e174948692370ba49d8443f887e04aa488c2e92f55238e174975491bf0ba4bb8474985d21d2246ac2e927f1232e174917491930ba487f48c785d22b7a461cc2f02552306a0a812a917727c409548a191aa04aa387c70f025522361749638910f0ba4b1d488185d22202434d5f3025510ae215812a90cf55c4095485b85d254ea41dc2e92a9109c6138812a90670ba4aaa482f85d24f02415c2e92901209e17494be90330ba4997480d85d24fea401c2e913211a7e174869e8fff0ba446147ed85d244aa3f3c2e922451f26174916c8f4f0ba486b4305860a04aa11ec23d02550916122812a84a30ba412842ff85fe04aa181c30302550c06180812a85a70b4c09542d185a204aa11dc23b02550936174824c85bf0ba416f40e985d203a2172c2e905c90b8e17482e286230c44095423f847e04aa123c24702550c1e183812a859f0b3c09540dd81ba04aa06fc0df02550b5616a812a8f37394c0954793826204ac23b80228a87070c2a1426f84de0902102d13b040a04aa3b6d11b1f81129e253812a8ed700fc0238a4b1bf51d9e24594228e9f130cb21460d801a04ac306874e8df7047426c86fa8c1f1354307475f903611d44b9411d836e35fc0ef859b032204743abd1d100511d5633388128ea70e2c1ec47518dfe1f9a3a7c1a90e571cac78082fb1ce23a142fb8e1e8437074410d474788b64d9a395cf1720fe17dc84c43878e8a043a00ac015070d1c9e00a885a894f0054253453f802a14fa090c01502411c8600a94728e130054b864569802a15a237dc01519991bce00a94da869f00541a746cb802a5002364c0152059083e00a820e8d8f005455246c5802a2872360c0151fa51af600a8826823f005408f46bb802a3e6a139c01504e5067600a819c838b00540e24409802a1022355c01513c11a8e00a8a2c8ccf00548e64603802a1daa2c2c01513a1153e00a92c88a6f0054bdf4505802a4b7a24dc01523b5035e00a80d6887f0054be042d9802a0b62215c0152bdd0fe600a8c1c873300549a642c1802a52b2148c0150c05042e00a810a84f300542c24277802a4eb212fc0150ed9090600a91b2836700548e34185802a43ea0b9c01521f104be00a90fc821f00543654029802a00a207bc1d1209103d69c68b78815702ac280847d297205cc0d480e101ea03dc006964d18ae043c09786e9049a551c00797ab095104be006812b0d5638a2087c00d025652549fd97ab19f903de006812b01c205cc0d494b90a16140423e80ab01ea217c08780f70302524c4a08b3506d604bc026824d0d5a1b9436f829104f254a413d412f82e60384006812b17c6011c8ea40f7801a0f841ed912b06fa03da087cacb166e2e941b587ad086e3fc207bc47d01ee2ad4a758ac881ef11f4006812b2c1e2cd41b595df08e22e1425984af239e107c5bc40f583461f2c3798495241a2cd45b58ac9085635ca055c50108fa142c42f94b902e606a407080ab0f961bcc24a80f5241a2e145b59605159103d623e81730352038425984b1095e03dc0978ab88157140423e850b10be52e40b981a901c202ac07a810f025e583c564412f8a6e11f4006812b2c1e2d6c58f8b79096247cc52886fa821f0c4c070817303521404a5c850b10be02ac07a847d001a04ac1ad8763021e28a4330812f0ef23f1416086fb157d043e280847d0a16217ca5c80f78ec60034095835b0d0a05cc0d485e501c2206c42289d313ae276470389a3106a1e54a8b87ad0e1a2de45688ac90fb218fc45085330a9e50245cb40f5874611f4006812b159628dc5198ba516f618fc28287ad2822108c0d78183030a436ca0e825f135e11c446489c7122a2e1c41a83f1096612c4333881d07122c845ae8203122206cc07a888c8157142c280847d10be0034095952917a212bc07b8b87164202ac5ae40f78a0254a40b981a908fa03840878ab901ee2d6a087c501095e54a40b981a908fa0034095835b0ec604bc08793952bd904be006963b29024082087c763001a04ac1ad8501095e05cc0d4847d01c2043c7e282c1157e29045c2410f802a140423e850b10be206c3b1884513aa49c4a948173035204bc0708bdb2afe) (ReplayFast.packedGroup 6 0x33141dd8d46941f0ef41e48cb4851f17ac9b9828e92370dd41b08b528feb5c9c5c646d58bd632c468b842d1a460f245b446059a8633041e18d88849f177c4cc423f8c0a18b4312823f001a283c48d86df0b020294a9b423fa7d60124113862d0c4a08fc2c0857d049e1b7c156872912361b540ad80dd00e11b56a3785eb0bde1f3468f85eb1b12329c36a8c76847f4fac3168625151e15ec0af95370fea08fcb9e85eb0c5e189468f88131b1230cc1bc8aa28feb18b43128a8f0af6057c02480e32bc6063217ac62f0c62102c6488c871906321463f8c8d07ce1fd41b88aa685df0bbc64482ed19050bbe17a82ef1a2d1596026976e85e3516456542eb85d60bc45a181cb0aca36ca175cb4505d6072c68d42eb9a560bac6e64b459dde072c6db42f185ee0bc4a1c4b439dd20bb47734b4183362f82153c2a724b12cf63c5877f18562cf47ff4b3f8ab60c2259ec2f11e912cee1d18f4d183e0fba59cc6b113dd2c9e1e7969696472d3c20f8b2490f321e40554b119a6e5a4c6af402785ca1abc35f802680e318c431685f100e12bf6a9b800c8a0f1b94026824c874f0034443800d157654dc00680ab15fa141c25f9687074d2aee0068879015654da550cc17015529e60e88dfa926317ac34089308fef1d249d189308fe754dc11247f18fe239fc72887f31d011fc674687f10fed292ea9b8c891e0a60fa51ad4b51dda411c3f8904c92631d244718aa105bd221eb4383108efb0ce45b146fd807e011c0ed45ab801a221c1d344e387f249ac0144373a7d24bb466b433990e20ce4588893106722c4451a85ab06e61bf43b88b6706722c4427188750efa2d846b181e91ac23cc237ec33916221bf451ad4d516d51bf65a6836506e6194443a8bf5204916ae1b982f906722c44271800b16d6131643a935486e70ce4588837300ba2daa1b9c339162208541b98b5f098a0ce4588821314f248dc55d4373898a0dcc5b6833916220dfcab289d313ae381c4d193e7042a084c27a8a791576569c51e8b66898b0ce458884c512610e561678394898b2db426287590ec61d845a6942116cd13165b28b6d10360dcc19c8b11092221144e989d71c0e268c2e893e709ea1e521b9c86b16d90ce61b98339146a19842e48b6686730ce45b3866106e628d219cc373146a21c419c84c506ca2d34957811116c217b4410967f21c627045b6935109aa347219cc33909c60dcc20a8b5f0eb21d843b28b6d169a122426a8b610bda3e72262c58906722d7c3ca899d133e259488d8e070b565594b3f80ed16da27e45b04373836e13145a6836506e629e43308b6710e2439c3b285c901da1e54bee8207133a2d840f3882126a10dce2628b4d06ca0ce45af84870dfa2db49148b610bda21c49598b670baa500c2ca89cd0e1a250c1b984ff164e1074b9a97df16d51bf65a6836510d6484c4eb89a3169a1d8cbc944c5b0522d8419c8b5f098a40a45b644c586fe183a19ccb2314f213140e18dab041a2d84076833902462d9c2e786fd16da21ac242925d0ec2573237eca4b10be070c26282090cfa4c8c3ac820d06722c8c53c81230b3a2d9a19cc33916da2c8c2dc8a34867336ac5b08b4d0902070c262820d01da50945918a7906f221ac37e876313ae23fc19c82532d4d2c8e26281c316462db44358dab16c212144119833041a2d34076811317722d9a591c1c323c61314591983316992c8e2718b6106ca12046b18ff4898b134c26284cf16da21ac5b097bb0df91d5604b810a845b08b43aa40158fc20052207c865081d29d63258c6284eb007c13a449d90c61272252ca7509492c362eb8d8280f3172c03c4ae380922b8a581c64f28ad2c06a53830894c710a4531426b8e3e09aa096c4c302591b1618f9332874b0e9436240e181c2002a57fc03d2e7d299e1148a66870f08ac1c34afdac4e02aa4c5c049260924464c5800c872f244400643079c420c1a116d25106fd0616261821d030a11844168397021d088611687a3021d021611080848b0b0dfc2c2466984fe19a2571c3a31a992b7e2198dd48e031c048c244098386102256ed71f22864d6c1884ad58a324e22188ce2906212b4e3378d009313505c56a898915b92b469788b52956f020c555cd5b05da347a552c4f1165926062548981061126264c48afe952b1c349c3407180e200a2537c21714e51d3e23a8b2c872b130cc04874f072a11722e9ca9514dd062e26191b082a3174c66a414b80be039209cc14b0316054409c4a8d886610c456441398272367253aca7528262d7253ac48d091e2c824a0d2791281055610b8ab8829705540a54a6d9b6a0bdc6e84a2194422e32353ca871512583c5424383a27e1b3c1c1838500121a9c16543318e6e02f41984a67818201a40144a65852211920a8c151197a062a531c41116f1298662f867e82a332f40a843878df20e1a42ac82b10a929763f0851094b710a42138ac8946753248a741a5852a375a0a2c659034904e60a281391b1d055609f8a32829757140aa814a9227244c8694a4b85f2498214fcc8114960a7c79e4a599fde3eec1968f9094a30d541fb835294970a946404a45808622fc1284a4385a6043a520c193005128f605186590bb62ff251cc5cf268e4ff251bcd6510a23d3a51acabb042e29e2519ccbd2b8a04cc7234a31923612a21cac395005110569368ac116c6)))) (q (q (ReplayFast.packedGroup 6 0xa849d54133801a17ac2788c4d189e2fdc52987b30f560a844c7875d18f101fe113823f000e0f541e78033047600ec15f830d074615346918d191a2e3444641879d006e11240a482fd1a125484a8d8d21193601546348133066223d44868899070a4eac20f807e829308fc68b8007079e344422483d51a4600cc11d86750cee0afc232800d0bd618bc312881315e6314201dc00d0c5e189401d881302922bcc0b7818f1a2d05be2f185eb154a55646af41498c5e189440986750cee0afc23285eb1a6e344c6a38d3f1a4e339c224828d17f21eb45fd403b857e0c3400682fd007615dc0a48c871a2634ec6a38d2719ce351405c850d0da61e7439b889111f632ba0a4c149031e05bc0c48c7e831f19d433b82bf08ca3444c15844916dd06260b78ced0b2e33ba0b7c2891549052668b8d5d0f0a354a01dc16f0076345c6448ce918de05246ae416f990e344c6738c6d1a8a052605c828b22c500ee0068149007632120a4c6750cee0afc2328449029213c4c158b6e82932fdc61f982b07ce0a84632403b9a2231ac6728d33029213c49d340338066001c01d850702c701c4647403b8c5e189411f800707aa00ec409862d0b0200cc1778083079e090c05282ab05ea01c40e7830a80e3356c17d8d1e8077001c02685eb0be218c436f824d2ffa0682019c007009a089c316862500662adca8580c506b2056c0af80710b020ab441d4033800e141c11f83cf07aa089c2f780331a9e357c68b8d290a1a1b4c3ce803b10b60bf413b82ad18de357439a8ce911da10e201dc62d0c4a00ea019c62d0c4a00cc01dc581267615ea019c0070a0e08fc1e782270cee19d4316862f0c62189442d929b05fa0ab42be94a11316020c232835305da34446908ce33056326c22483331845001e11f86770cea18b431786310c4a00cc37483d1000e00ec2c090f502c605bc0c48bd713e2020c2328ab71a26344415687290ab657fc224840b15f22bbc57b418982c6001c17780832942347a0b7c1630c6200ec87a86250c5a15f42ef8a4a82c7001c68b800702c60c0468f41638cee08fc0198631007643d400383d10cea020c2328d131a2257fc2248abe8077001c11f803307a20e8c33b86750312344c6588d191a2e344401d816304760c040418465089205ba0b1c23f00660f4400381891a22345c37482270cee18b4317863113ea216c1558ce3081660ac4958d210e160c2c097808305de1124196816306a6308a0c4c0071a3d05be0068b7d165610c420c8189070622da003c23f00660f4411385f1031e093c041800702de2aac1db8d5b047e020c1e88369089234c21b4c23f01062aac11d800d0cea19dc1e8846506d213c46a1436997ee0ddc554428f89e20a8c5fb416f844e058c1118305283e0bb442d82ab196e353c6ab8d29194233a401d850d02de02f43508316800f19d433b823f00660f4412784650106001c6428c87273212a422484f10ab62df2127c18f047e001c01986e90c5a18bc5eb8c8f06160c041d989f50556073e495870a831f08fc003818f17ae5284647418f847e00cc31890f50c4a18b42be8581000e1ba4113818f19123c140e78ab713e2156c17e898b055a343c1a988c715c9073e0038c89060a356a0c7c6750cee08fc01983d108ca020c31890f5000e19cc33582ed0476063c6428c8718fa298422482a1039e2b5a0c7c23f01060bb4122823b001a19d433b803307a2119431890f50c4a18b42be85f1060a093c1478a6718ee063c15084f115b2073c660418f85da00346738d27051611240c78a92851f1894316857d0c6243d404182ed001a19dc3188472849f003433b863102b611ca0c7c37917ed00ce0c7803317ae020c6918d5f05da0c146c4418f80662f5c2a6818f19623464290803b129e227c1278ab72a6e507c098835904fe02940ad8c692a06326a127c3051a3d063e0198bd70106063c6a782ed060a35d20c7c0330a9a19dc2f58631051e32dc9b985210076253c44f818f06b2057c0ad95eb040e06a41274359844e17c431686250afa15ec42d83b6831f17ac5428bd700921534318818f156e20641b6835906d21b942ad941f1256328461488e12e320d4c69e8c6e831f08fc2f5800d0476063a147c03317ae020c176830507d200cc11f82270bd617c4006823b051e0edc0c78a84876f0234215428f801a19dc2f5862d0c6218942be818f150a056caf58472831f0ddc1bc8bfe806708fc2a68033085a0a3c0038c9080674e642f58b8d006611b45c140338bd62e349cc8033000e13c46434033888617ac5c683a31906348c6588d190a4200cc4a3894d0d9e22f41db818f1a220e2c689841b16ed0a3e216800718fa17dc645423f8c4a08fc2b2828f00860eec46a888d0c0a18343be43bb87761ba4b9e43bb8aca00341478a8f008617ac31786250daa598c053881307762e343e6937287770ce452d83bb1a6d1b5611f85650daa00341478043044e17c42548a0f014e028c048802905a24f6a507c28f151e19dc006862d0c4a15ec0218631141e093c103815d2ca1283e11f84a90cee00343168625051e2a3c2bd80430be218c4b2b80e508e7081c127428f88e60034312862d0b021b7cb9e85652bd60a3c3e6c3bb0ef911ce312862d0b021b7c2b2823f0bde17ac318894505de1ca404190f50f9a5284395828f171a11cc5b443bb941e) (q (ReplayFast.packedGroup 6 0x490a1ddcdeb299636d21dbc00b16310ece8cf8510875701642aa803101020d6c4c288948753305c0558a7d001a156ca9b9680870b538458b4383833229021b6c0a128310da602486df04a10d660db912e8667296c5c7842f15810cc65318b8f082e2dc2196c2ad0ea10c56399800b172e1c5c59a430da6c61a3c34989990ca2217c620430b90360fca17bc0c50d3d0bbe3b984c085b3032c06082248597199c408428f86e20dbc53f427784ee0ef41d58fdc84fb0dd41bb8a7e84ef12ec7f14271844e08ac184425f88da24f2127c5c91715088e843901705ee3df20f8c6530df5073e512859b2e9a0b620c7c5e126c5063629f914a82e311dc5c7411783e2045c103416f8162174c015413f818a03a2071d4952775021e0b8937902de21d43ee8651039e088c51f866b0cde19c4340922b098a021c3dd87c11976097c13b881707aa093c40a870d10ae46ac2548465009254dc071823b04e23714930818d095216a49738eb515a2376413e813f08da063c18a8b231fc509f65958075157d09de1888309018a51ac86883d6849f29dc3ee8817102a215c8d584a908ca16a453e831508da29fa043ca3f0cde131443a922b0446073c0b89379049e021c49386f71322003c1a1877b30464b9c13e877c810f088c51f866f098a1a0443a8087095248ac1a18171049e073c9bc92e70efa09dcc11827d84fa11d47fe427da5ce2d4c58b8a7f0baa53ec903901684ef1df425488170ef6332467540878ca221d43ee8815147e05c412793790d02205c33786712a16119437484c50eb2073c3d4816f10ea1c3439482770ee223bc2f08aaf29fa1df404385ed0822411213bca3f0d0205c4127804901c633249bc8817039e4b9c675877c84e3135ca718998849f088c51f866f098a1a0432888750e0248ac0e7817126f20c441848189018a5904a0c90d1181251ac1a18b01220214c4b82827d049e1b6c1599186849f36bc15b8b2d067221c4779424785f240f2111c8750ca22fd20e7c8750fba194400681cf295e0ea20e7c875001a31cc0b786510e4e21540b89537095105c64188aa10ca221d45fa93790fba073cc0d94072fbe38943308a3f0d2a19ac33784c518b2039c3e7822307aa205442b91ab02e24d0c254823b02b6119c5138f0d062a21c4572422383122c020e7c65110ea2fd412781cf061228fc337922b068613120e7c875049e4de40b786e90c06088c1a181ce84474de43748875049e19445fa816f0952088c3dd8cbb039d088e024824f189221d49bc87dd0ca25af4b6289870d72037411194f126ae34142c24223880a17142ef82f9098a1d64127937918921ea46b394fd048e084c1118ac6849f093c43a8508849f2fa4328887517ea4de40b787dd049e32fc91e84d70ce25cbc62c80e7102a4f0c1c38309102e04ba127c875049e28fca03866f098a1d646b3821329f9093e5608ab3157250d45624247aaa62c62121c871165908fe2e88c54844714648fa89751b7225844e388712651073ec3084c4831f2ad455f83750b2906263a28739061105c643a922b098a461c8dc8f270d5e0c241a18b0082df08ac11388750ca22fd418441499e263c542cb8e1c826729f42368471001a29fa047c46f16f9020e3238681289e1e8c8b2892c80ff22bc07e405580be00a201dc08f005100ce0d48c4e800f1394019805501060c0468f823f000e350c6ad84f107aa36243178631079e00ec2058171047600342f58a371b0e01fcaac82a30ea2360203fc03300aa020c1808d1f047e001c6a18d5b09e20f3c01d81710c5e18c4205833b047600341ea862510261c74bd289b5194e31dc19382a117bd015611f8007079e00ec1f18033048e00341ea83a3044e19dc33a82bf08ca04cc02a8d371a8e350c693879d089201fc1c282fd121e351447b8ec28267348c68b8d111a3e1e742248305070a320c48780b911ee463c16540558cea19dc11f8007079e0afc232862f007600cc11d83d5009a0e8c2a682270c4a01546ad83050266204c6ab82a3162104ce15f862f0c62102c0b886770ce617c417e86ff0826034c379814880ab18bc318840b07c6003402682270bd6189427880551a6a34c41828133102634bc151955882670afc3178631081605c433b86730be20bf437f8d3308261cdc06986f302dd0156278800d0bd617c4224828f189e0e0c48f81a1039210f43f787ad1b0a54cc6c4403b847e00cc123823b001a001c1e783d5044e19dc33a85eb00aa020c232803b060a356c6c48d1f1a8634c4278844907ca0a3c6288c3f1ad6360438e83e70bea1d2a02ac23f0066091c11d800d000e0f3c02683011ab6347c6a18d3109e201548c48cf280ab17bc2f8862d0c4a09c4aa195070b0100ee11f80330476003400383cf07aa089c33b86750c5a18bc3188625057e0c34232803b00aa34dc6438d131a76349c05c8037089201fc17e8d091a8a5754657813729f223e203fcd470bd618bc312881309ea314202ac227047e001c1ea83cf006608ec01d82bf061a091c2a6862d0c4a01fc02a85812cb6546202ac6750cee0afc232800d044e17bc17e86ff1a12550ca90951b021e0c4c02a8735029213c40b7844902662fdc1508c7a82df31ac64e82a1226105266a78c8918de3574650803701720a84657953d11c104ce339862d0b86088c16388f5113204cc6448c6f2716) (ReplayFast.packedGroup 6 0x43c470389a3148e5fe4b8b8835150a1ea4aab82512f6a00a407c95a7150614fc46d40f981f250ea128d55715024fa40c089e51e350936544825114ee3af44e98e07049a59fc0f98a7c84a32a24431982914fa208c128959d21b22a1c7aa8a7a84a360a4bdd8a7c849b2a24974824d25d203b495c847d1512206c4358c0d25ce29dcadc89d713462ee43c8879515061c342e292e51c1231c45398a8910d619c497480ed049a303453b95b90932274c53d8e071b5659fc53e424d862660a4983813321c507864cf89a11c0e260c95190e906721ea43d69713163906a6450833882930804080408f9ac617b404741298db61b241108460804f09344a2804d07b60e2c01340cf809a0f6a013c0cf128a04a436f824d001e1fb442d8cfb09521cac01381e1013a06a4b408a850bbe289c56393830291078636f80cf049a003c254903705c9033e36f885b044e1ca425487e70842451439581e10bde1afc172800f019e032c12883db0f4a19fc1dd86890ca20a3a1ddc13902ca2a120f0c3bb07b607821ddc6df10b61c7c394842109520e1c1dd880b228a1cac67d844f07424a2421e444f82f646a421ecdad158d0eee11386c70775108636f864b14ea04a44e843bb8a16289c5e5909a853f0a7c1dd440d8ef21dd43a191be88171414ac142c7a2aa0b1a02ac03f01820152203c323040213bc5da43ed806a244a1e8c241071e0f621e5c5dd0bb22a021d4cbaf115a1a3a083c7e1020e0d1c0f283f92a010e9e086826d06a50e5e7fc8be51ffd0d5e35a86c30e9a09c217ac62926dd0926025888083c309240f042cb96622cb48718b3684930bbc043831113d609243be84791ffa423c1b7878b0f122e445c690870bf2177c5c4424986221b7c4a2825113de4d5c124428f8dbe0b2a124c04d13d60bbc3be84791ffa3c5c1b7899483c35a1c12481e10fe5092632882ef03c227acb438a31117e1f843be828f08f209241ab8cc91301092620a8fe283c30bd4a5082f505de542c67d8249072e266420a81c32b56133c3f08dab03c210321cbc2f513d619441778357101a4914147877d08f2101a1abc1db253e2912124c2f50ca20bbc4bf8357082a0bd44f58651010e0bbc12492d917b2032c3d382e2849309242cd897f2a160dfc26f89932bb629fc6c68a4500864a7c1489245199223221abc7e11b56291495a899885eb54dc44342ef800e142a170c5df0a590b7e1d0839d05aa0914014424b965a10845b84231867e53ca0bfd2152709058e5c88b7109462c5a068ca19062101c60388e01213e1554851407180e237fc2ab90a080e3154c1f64007801a102c118887913ee14042ad83110462003403889f50d5e1ab442d887908160e5c06880cb0796001c0b186af072e033c068800d0fee4e8c33f84bf2d31058e60b868921d60bba080c101000a040a071c2871f3101c6280840b00e20d0c25883a7001a08c442d855b08cd01c611883a7001a216c280840b0ab60b8425a807119ba058c12585010816115c22a800d0e92362a038c40b0a02003411883a710b601c402188d5101a0b8422a84b307a21d242ad827101c6032c02f96a929da00a40ae817f0c6a16ea071c00d04620e9c42d855b01c6131416f40e38a02003411883a710b60aac038804311aa0b84257840b07a2156c25d8cfb01c63e647f083e7169d0b86006840b0ab6252c41582df07523ff216fc2df05f61aca16fce830f0239f2071cea320b501c6006840b04620e9c155885b0a02156c03882df1056237c4bf80cf01c64ba4260800d182e24c434484e106ae1fdc0dd95a281c7102c00682e10d7e0b7c28082f510f6305c49884e106ae038a17ac40b001a0b7c06788e31056156c3a489730c62362c26040718a0212d420584510ab608c41d384bb0556003442d843d0496003443d88790d121fdc03882f4887b1404205800d0ab608c41d3885b09821a24afb87f6874f102c2ad8311046203140068879140508c61d388790816542c1188d8d001a156c21e8a6b03b6113c36f89ef195a140423e887b182e1a9a21eccfb03a211bc6fd4231801a102c21e87490a02156c0658827046212cc26b9764887b1404205834108e23634189843d096d11be0e8846f05f6365a25bc44f0a020034238840b068236342ad8cfb096212dc1a186df0a0e12f453c8a6a897b33ec0e481db009a602c126827f1ffa425c7308dfb1d9e3ebc81a869b11062ec2238d50b0815113e283850108fa102c15f800d10be0aec6e38509097e0d0425b84bd0962113c6c6861d0d5e27c2227ca9315162a5c548847103d2113c937450988160034419954d096629cc6c680cb2c160e5c357824c8a0f21ec19684c50816140419d89110ab6003426084d78d12058c3fb44c5881612ee43c950a88e721443bc446f9bb207447f6435790f20d5a233c6b30753003423883a8887b29dc2588132885b4124151908e8817156c55d84a8879b09941e6440580d25a6a1f9c3cf24890d5e1ab800d0a0212bc1f983cf16722c9a1f9c1a906ae450c43d8af10ab6003457e872a879b547c15d4357801a0f341ab830706221cfc465435786ae14048998b3e86af0d5c28043e98f163ff21abc309018a00341e687a308a203ac118946b12960d5c4b483a0879b156c18483cd06120c4400685ab14321afca94852a87070e0c326859a87cb074453543d5909e))) (q (ReplayFast.packedGroup 6 0x1e14843815f1bf600bc098844e8103000c7b580010d660c4484b8ffd0f0a421c877907f0dae057c6fd8297005a3b3c02b813105663dac01782632092074403e889711b208dc7ae91dd077e5e1c78b4003805a3ff400080031f5e0d4c1288027805a3b3c02d8ffd0002425c19394e911d6116c44e89010f0a1acc01880591cc2009c42d8493223d016641d82fe8063421c09882b1209237ec01390ef20fe00c4a724027805a0582001c003010239840168ecf1ffa000484b8d5b0f0a1e0c359908721360cb415686df18ce195440488070a9a15dc7b78dfb004e0164bb5408184fe3ff40408c670859020600185df005a059a001c0010d66012400090971ffa09c46ad832d055a1b7c37f883b0e5e003406e86550006201c7b783f90f0a15d48434003a1361b1c5e540019ffa09c46ad80011f5e000c04091ab065a0ab436f833f06923c9c25490750caa012441d8d49001a0374074880701a241247b782a107f24a546fd40e9a136180c5e540d18caa356c404880720923dbc2758569002a10246014081a11e000c0008faf1ffa0344254823f000600047d780d1005a3b3c7e680bd1ffa0c640988dfb00ae02041a4907509de080407e88b311a6086c82440819ffa000c0008faf01a23f346fd802d02d203a4254804901ce0204170907e81033ff400180011f5e03447e68dfb005a05a407487050eee1cd42e282a51d9e015c25480d5017a0c640988d590a1a00c42aa8081112a44fc457887f059a03fc0f5858a81d30a940168ecf00ae02f418c81310b42176c07f9147116241fc44c803127690346382833f220633744da96c6800700047d787051ffa09c40168ecf06120c440c4833f018a35943ff80df05ce00342058003080e5df42639074800700047d78309220600b458240019ffa00b47678001000603447b5830901d21a5c017803d1bf6528c83f40e989fa13bc84d918b20e90346001802d1d9e3ff418f813101a237ec0b0828b05fe3f344c6890109260dea068c0010dbe000c138802d1ab62a3c94582b1268602342bc8ea702ce10f4215880906be05ec0ba83da800700047fe800305160a046fd885b1ed5000e00086f91ffa09c40168ecf000637ec42d83090622062406880c5105e057c01f92af068610f483a800709de08045d580a101162b3c14890490252592c88b8be2800700040168ecf00b604c4039816902c243bc83f8031000603dc03e4003800200b4039816902c243bc83f86f91d9e3ff418f805b02622254457893700060c240c480d1105e110c1a1907509de08042558103107e16843b94003805a3b3c02d8ffd063e225422d825907c6226c4928897129201cc129836910760e8c824849303a20f9c0018441206a3c5c3f787c9221e1a7484c4059912e22948f5400387461b7c145802d1d9e0c7c02d880d079e426481a83e704b2239447488eb2272249444e979d0876000c3f78fcb11c100060168ecf1ffa0c7c02d908f062e23ac45a813100b23f3405e80ff0b420a34377907709520c24024845b12022274472916105e641d4074815f1bf61e2484d885104ba0dec16482130e6a00043b986ad023509760af8dfb1ffa423c146825302620eac83f82bb0fd903a63468ffc80b33ff484780591bf603a411fc15f0d1903a67fe802d1d9e0c5c47588b5063e016c0988e61016e1b1407e85a1040241d41a1877910a21e2484d405980e61d147fe802d1d9e0c5c47288d902c2031402c84ef20ea0d0c1718cdd15b63daa02cc0c5005a3b3c18b845b12020a3418f813106f60eac074907e805b04c47fe823f02ba056c6fd84a9072600b498d91771e56209c2d991030dda423c83a8faf054a13bc02c831d04b900b611f815d1bf6056c730802d09520c447fe81311ab6425c359840d1f5e113e07b83e8881b0cf48d543e9851601641908ae0872708fc0ad84a91ffa426c1c98783212d0e4e84d91770f12423a11fcffd047e445c8a183090622012c0ac83e90c9e5c6c8ad86ad0dba4d841c943e9a22e2b7211fc43d210e3ff43c2909707d2423c206911720fe001c24994b7047d103637c80071ffa2ebc206844f10fa1ca41a5904909263ebc1448b2c889f001c42f808710a241d42779475171d103600381130222103495393612f4e601c9759074887b421c7fe878d2135108615090488777445c8ad432985464122172d11722850946144904881d3012c074411b8a9a1554296907e8157001c84d8c170156046c4318a88823700341b88ffc813b11d43da908a80cb02749728a8100ca046c53d87e101f24314542411b810e2a24431824d14e20274972881b1c1a09444eb8c0d25ce517a07cd2b522d6297403981810e1a3782032c09d1502021c5448863049a29c440d84910f5220d44e089cb223625dc8ab90d925b647d453b8a7b0fa62a140dd92b522d61a04523961503260194a8796dd225a512204ec0871512218c1268a71103612444ef854d02365fe407c87a9106a270488d943322ae211486c8a8314ee1d6453d83cb013a063208dc8630efa11d46bd90e314f62a0c95a916b0fc215040eb40f9af6a021c5448863049a206c4ef8a472ff2555c07c802902362a0c147d4331499046ebfc854d010e0f2cada97370a82164446d866f0ce216ec08d80e52aa20d2cabf949d09ba0ca453b42519036194c43189df1c1a35ec4e989d70672) (q (ReplayFast.packedGroup 6 0xd945928115020643ac3368bae82070bbc59680fd01fe0d9459285dd165e174409481032c6d04a61778b2d01fa03fc2ee80d1023713e4822410385de2cb41b780fd01be035407f8365164a2cbc2e881150bba110c167870f0206046cb708b328237174428c90dd06e63b5c83d8fd11eee0f1c3d989bc82072cbc0ca941f215e2cca07fc2ef165a03fc27a82ca81ff0bbc5988b371036090c14740fd85de03f4596943b14e62cdc12185d505d24e7c0558b310f2a03fc3b18b250246040a07fc2ef01fa29cc59b8243165a046c07f82e90155046e17780fd165a50ec5398b3704862cbc2eb82e901561e543cc87631b7e2c9459a821516163d5410b8ab48207085458540ab85de2cb44ce899f2236381c75e967f27ce2c9459580ab035103fe1778b2d287629cc876875928fd03f61778b2d166e2ca42458a73042e2ad4ab289db128603f44e98e0709e64f9a07ec2ef01d22cd4596943b04862ca4bdb83390ca229cc50084ff01a208545128b0b036e371429b8c272fba60a464a819700be2c943908aeb1fe65e9c52c40e985de2ca459687ef083a03a443e8b3709164474a3c8b3281d30bbc5948b2d083a03a458580f71656034423f904109aa2c941b28fe281ef0bbc0748b0b165a48a455a8a6f05de13340f98b2d0cc24abc598820b28ba2c92074c2ef00ba2cb2072c86f18b903461778b2b08da2cb2066c6890d163e1433e903c81570bbc3a7408185de266203ec2ef08ea2e2202dc451102e14541844059a22e191c0ca815f0409015602a800080af1abc81b4055a02e0bec73b404989e64162021c1f30992118a01dc217150100be10b8ac2805b2a345c7843715810036512803a800726248274001801a00b40018001015600bc0438a7f14e62a24431804307ea56e2021c491091e122c538946d14ed00be0178001015600b453f402f805e0004055802d0006425c0218aad10e62a1a003c00710f9010eb1a909a801b010c006802d000229fc1ba8ffc805f00bc83a404386d63ff2017c4ed209100b67fe802f005a010ca588ece808705047fe402d805a3ff400190971cc212a409b8ba71d9d00be0a98dfa805b175484340278e0a4ef498d8224800700b40018dfb1ffa054c1778001092629fa001c0ab00061d6402c802700be00bc2548759266a1aca013c02f00063ff400080271f5e4f8416e40279d9e3f3439b802700061d6437a8049127100be021802f1f5d010e001875900024f84359402f8006015417f8e611ffa015c47288a500863b3c09b80b7005d016615886b28087000c02187590002017c35982b12a55015e7fe83210dea412401380010d5253a483a8ecf0682124c0a68a9e80ab000c3ac804990b61aca017c00301b600dca60907e804f4124001802f00923ff4013827f0eb200046ad82a305420a248478dfb1f5e016469e951b0dfe5884a8483550cae06ec2b584030c7100be7fe827f0006089c00084a9005e37ec82482a30512423c7d78a8f10b6018c69e951b0dfe157ca8481bb0fca129a013c0271bf600be2108ffc804f09fc001800100be010c0568ffd0652423c2bb827f004e3ff4194908f00060004021965100be02b432b856b28e1009e001800104fe010cb28805f015a195c6ad8ffd095203940da802704a23eba013c33d1955000e7b58027005a00bc0018dfb00be0c4413f93352402423a017c31106123ff413880270002015c0178faf080a016c02a8a671bf6011c3b58153019a29aa02dc405284a03acc3192ce805f00bc03e805b1bf501f61888ffd005a3dac21c8c210101016e013831105b20004a0c4057805e0c44184802d004e3dac3ac833d06823ebc83a805711ca236411a907f21de1aca02bcffd0dea1aa4824402f804e0c441848ffd1ed60004017907f007a015c19e8faf12e237ec0a983e903960bdc78b40579ed600040138311005e41fc01e83091ffa237c4fe969b1b56200c40c89f71f5e1dac6fd815307d100be0258818805b00b47fe40279ffa00b47678ffd00b637ec09e8f6b052e00bc02b8311061203140008027039201f444b88d90102092483f90490dae08dc1df89ed1e2d009e7678ffd00b637ec09e8001004d020656d8235211e43bc83f405b9ffa00b4188803f061203147fe8ecf1ed600040408faf00b60a049ac88e511b2034411a915120fd034600081d881030c443ac933d0d6500c6221912c804f0f94824400385364122000c0810006009c15980d10002425c7fe815f005b1e14843402781a2020413f802d1d9e000484b80031f5e53a447588b5113a23948b0805b1ffa0c9c09880271f9a02f489e80ff0b46421c018825c81a3000c7d7808104fe03a2001c02d1d9e03446fd8057010209fc0018ffd0002425c193827102621e143c186b3210e426c1568f6b06120c44824802f018a43bc003907f0926074436b8ae500fa4d5c44b838311b208dc1d191d923b903460408001055e1aca040c0010d663ff40408faf04a203446fd8ffd0002425c3c2908702be03a61888027095103460168ecf00063ff40009097064e0a2c5924081800600b47678ffd0002425c1938d5b0dfe54248d58dfb1ed60a5c59240038002425c7fe8271005a3b3c0018f6b06120c443c287830d66421c84d815f000e37ec14b808101a23ebc19d907509de08045d59833273609e2068c0031ed60c4400090971ffa) (ReplayFast.packedGroup 6 0x42c02c886f1b5648240948a7b14d61f5c0d7970b135e26dc48a89a307e2121c53b8d69059e047c54141299b56601c0948a17059d04a6081810b24520554244810302160d8c01780590c8221bc91487590e262fcc4d08983042e200455e410b85de021c5c782ef065647043ac931f10be29fc914802f02160c4c56092e70bae1c4c3cb89a11b56260c9328b7082170bbc53f82ef0c8248a4c038ac116a601dc6b482cf0e260dc44ab8b8a8207040c266821d13d2601c33092af1b56285c8f1942f0912042ca1280df03824d8462c82df2cb60c42081c02f05de2df43308b810a6a021c5c2886f0c821c4c2e58103306a2dbc40089b712b2268c90b807314121d945a8834f023f0dbc8b441038cc22e0404389ab1709033e25483070dca1d3201dc2ef0075009e9d0802680b3021c02c8103173a047c0678b84823f21c46b48b5b09024a442dc802380462bcc068402385de35a45ad848108da110c4388a87145e16e40db9397004603440008331233a2f641c1877d017e08eca4c410380b2033c5c28a8706f211b401785cd0b4217847fc40cfa4524a4202cc661173a0164a338b8480b300bc3308b9d0a6a033c5bc805925c62d6c2e585892cfe1d943a085a6819f11b43308b9d005e070cc1984d3267e5f1cc1a8b5b041a19dc2e5848107aa1a2c0744059959211b43308b9d005e11fc20d805910be172c07486890d1603440678b5b1742135436040e9a0e613544288b5b0eca4222067c5cb0a3216242cc967e80b300bc3308b9d1c4a51e45ad9437174100ee48d80aa805f0164540802f02062e6410b821515862c640439229172e21cc5bf803b1ad22d542dc848116e601f620e80d080b300bc5cc8059010e2e5a02cc2ef020621cc1db81fb0206198401d402f805e040c067805916e655944e98e0701d22b0c03e93e681d307640674059819e01640ec8ac280b3033c02c802e819f0bbc01786510206047c067883f172a03a456181290eb645ac3f081bb26d236ac5aa84a50302010458c836522ae1d8c3af89d7067223fc512838b0de6538c0fb8253066a5bb415f8a812aa22b4c33a83a882530bbc08180e91586047c41f8b7302522d540da80ab0932106407691b525b22c620dac10302522d543b18365023e2dcc60d956513ae268c0748ac31476288c3519793150104a6081811f16e6306c40d956513a6381c01780e9158628ec067865130522c6441a87a92aae06d405586ab025106d608f80cf059e60a458c81b1020655944ea8919144a288c20c82150ece2a041be8ef9134e0a442158a650cf200a2094c215150103a60818b951036047c0678c25067204a458c8dab16e603fc1be80e916aa5c7426492af255a2e4c4608a8101da28e2074d56513aa24644e990f101fe0df420d863f081e56cc23b879b015500be177883f020621f45cb805d28f22c6401d8b950cc203a40178a80823f21ac08140cf82062dfc2368485036a071456181eb05de040c5ca8b7f08da288c41f80cf16e628ec49e8e0b2ff202ac3d4955703e2151c10040cf8cb2040c242846d144645ac3f09369030201043af83392ff2080409882151632047c5c985cf019d0806081848508da288c540967f21c627045c9911b0796153cc168759228107ae177810316fe11b424281b5038a2b0c965877d03d601645b941eb820611b45118593089a382c7978b1903ce1ea45aa92e90d765c1a02cc6810cb2040c9b4854b16320854540922500b106d61778103107e21f45cb95b70369076688b8103042e0f2c6bc8b92838b040c236821704262a0458c866121c62e4a0dad479172906a60d4838b08ae1c640e282728353283487b41959012349209bc3d1021d01f61778a4700fa1df2094c21302070bbc5c440ffaaca106c0d7879281a311b4b3f8365127d033e54087e10386021c3288b991036033c7aa802e819f28b45cc8b9316aa1de42478c751aba46f200ac38b0ea6033c00a403b90de2e4c0688b19172a18f43d6803b1586194c0db80e924522dfc85589c713065b6c5b985b92f8e56ac99f80fdb06a03de33b83d481d306dc32987ef1732001c4a0847d159900ee5ca843500762e643b08ae6807710d4511886f00762dcc2698dab16fe11b441090ab106e272c4bb96690302085c5408dbf0eaa36a201dc4350f5a18f443787d7035e5b6c2c689af16fe24544f4837d07e2121c5aa92af0075034606886810fde2b0c58c81b7247a585400383a524522dcc5bf861714920ce2068c6470d0217ac43787ef1726288c58c9479000e179c0748b7f139211b42e489a301a2000410b8b552d0e4674b2d87fd293a2a040888a431a9503a634085eb0bce42dc5bf40ab85de2cb40558087166a03a402e9149161503461b2938e815703fc07e82ef165a02ac0688a010cc217745858213156a017488b8b35166628f459780010a321744b8f907a815703dc09480f701fa03fc0818137166e2cbc1778b2d0ba202ac0bdc477027b5a1c00040ab85de2cb443280ab0f2a1d643b18b25022a230a09bc2ef01ee2cdc5968b292aca274c7038137140203a407e80ff166a17741098ab52dc228f4599985b165e14649f385d1009104de07b8b0b01fa198407f40f7810e03dc59a412985de090c50080fd01fe19845858129156a038451e8b3482530bbc59680fd01fe19841098b0a82070bbc59680fd01fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef40fc8a7b0fd2070c26980e90a861c24059863902e606cc7d88029019201aa0fcc64508fe2eb46b682e283ab067400e8873042629c402c854d0d021914b8395970302148cb3f89c11396271c0008915065e258c4c1949d0e9a1cec9918a7b035e11fc950880103aa034414981f88107007453e83390106185c9928a7a833b001ca3c40ff842629c43e18087151212142078a77033a29ec07f846b127a0df443380aa8707084c5388469084e021c1a78a892336103c53d8a77099e576a1b5c64f005d0da6043801c86c7014c01742ef8c9e15ea032c2ef00c90936177824c805b0bbc016400385de000a1acc2ef14410d3e1778bca86830bbc1c2433585de0d62199c2ef0665058e177816286630bbc198424b85de092a186c2ef061909f6177827c83e30bbc0f8424f85de093a196c2ef0a3d0cae1778a2886530bbc513432785de1052190c2ef09490c7e177928286330bbc5e2431585de256a17dc2ef18a10bde177921e85e70bbc97542e985de4bf2171c2ef25cd0b7e1778bbe85bb0bbc91d408f85de023a16cc2ef13290b361778c7085970bbcaad42c985de537215bc2ef2891002e177800a85630bbcaa842a985de314a152c2ef14350a8e1778b8a851f0bbc5be428b85de2dc2144c2ef14fd0a061778ac084f30bbc5c8427385de2bb2138c2ef1869097617784dc84b30bbc26c425185de2d4a124c2ef162d091e17784de84870bbc26d423f857a53ca11bc2bb044b371c055421d9b5e0adc055421b857a02aa105c7d50f5a206c527930e81a700a4148842b05aa034a100c0a3005d03be17780ef250653f20f5c087038b21b400e419985de1df207bc241229d03d62bf802e81d31fa40e1929c8047029c017401d85de03a45ce801d03d62d6c0e280f510e203dca0285b924524bac0118b8481ef03dc0748b9d038a07ac438801d16b60d9451786610bba5b849b18ba1033200bc2e8851904021a8c24a87cb203508061778731062a42b485d4199adc217743298199187507160748b9d03d62b240e2929083ef4fa48fa83c32fdd03d617780e9173a00740f58b5b174a1d8c28d836510fa3af4603987113ae4b94a2f40e9803a07ac5ad9435003a2d6c3b28b1f01ea17240fb81eb003a168410080ed2b5e03a43bc8205a11213cc82f40e988fa07ac07284cd280e2e1423680e8840300740f590e716b503d607a81f7803a07ac5ad94f5150d03d617781eb163e00745ad85df005e016428d8ba51f1e2c1c07a41eb85de2e3a0f4d2a7175e03920ecc2ef01460294a8380ab13123e820dac81b03624e043ec94d08333193c2a080990afa014402585270cda4daca4e8310803b0bbc00e8b8e81fb039426a81110bbe56ba00ec01d01fa06640da8b1f0ce2135479940fd81fa4a420dac01d03322c7c5d78058833324d407ec01d01fa2e743b89421003a35a4a0240fd90e2007407e8b85145e06d40db805909aa35b495c8edf03ce11b40cc8f310bca2e820dacb1f280a03f45c281e90ca61724410846d036a59fc7988001138217946a8965b26a22e842ef86891f9e34543c08d54838b1984a69401d85de2e3c9248007003a2c7c10a8a87036b03f45c281e908da35847988213173a61c4564401d81fa2e142368ba5090a492483c84cf003a274c70380fd170a11b4924940282e35bec450836b015505be9b5802e82ab3c8c055411f8ede132cb9189e281fb03f45d284cb05de576c5c740fd85de2e3c438883f10fa577207bc2ef02e204f2077c2ef010e2e3c43682ef010e2e3c01780ef0d02479a077c2ef01ca03dc4cc8087171e03bc0178539171a182c17780e501ee26643298087171e2dc43eb802f14fe175c389864116c635f412385b5066239f40a6960681df0bbc07b8a7f010e2e3c017871301ca2c5c3f480fd1582194c0dd830d023e2d4c07786e7171614e45c685eb2c02483c2da85b11f9e3b7208fc7e909a24b0cbf840fd85de2f1a07bc2ef01ca2c5c0438afa81cb0bbc017808700b22e3c07b8b5301ca07745c540e58cc20bbc02c802f14fe175c07b92e701fa2b040438b8f10da1c4c29c8799171a268432389832e162dc407297c681fb0bbc02c80f716a6021c5c7886d005e286c0db815516e207745c58661272e29fc97382a90a7202ac5c6838317b103de17780591436135429b82ef00b235a45c584d5010e2e3c436802f158203dc53f983302222dc4106820b10ee18dc9a240f79ad204c42f082ef00b2021c5c7886d005e2b046b48b8b109225644db970b16e2070c2e581312dde05ba072c1c309a603da02cc05910e6016407e811f01ca0554a618a11005e174429c859516ee0de435e8a7a81cb047c0728abd09a603f402c802f0e2606d453585d703830de42ca41b583861984c19820d158a2ae454c80ed0a6a172c1b2905681cb03f4410846d023e01640178435031e530c41b8b770c8e1a0488b85c501c9063e26995da82ab134c0e18653159a03de07b9834823f00bc07e80590fae1074a5e91e0821708ec15e40f7841a03dc1044103886a466207ec2ef02162df4085810314fa047c0e184d302aa085c55f8653188e4ae407e973082ab16e410b8abe823f042c0438b85020629f40178b6f0fae107408f8b5102530d8c43786410bae1c4cb03411f8216040c53e84d51ad2085c55f92b90ce2063a085c103005e601c4f4837d2452) (q (ReplayFast.packedGroup 6 0x41a09dc93b067a041e6c6805281fb1bbc1439428816302c407e8dd305363cfa07ec2a1052a36da058cde31eae0a5c7f140afa22e5bf2034c00100c3507c03480610276014c0b480af01560a1437f85df236d02be03081d0814715547fb406180d2507c05180af255202c4030806301560a0c2bb85790b8e0202057c15f014600fc034941f061e5a1c06e965b06ae03f468b911701ca557c08386d9236e1cb440592951012527404383f91fc62f8c68780af07c249b2083c0ab072e3fec0ce828303121c540179509003a0bbc1a48ab10a82535a07ec357283e00fcb4380dd061e02ac0af80a300d2217c1ba8361222e557c07280af010e599c00e87f51eca002c07e92ba815f0d5cb2d80ab10be001c16686510cd619b408380af005243ac0cf95192a120fe494a835707f21f8451983950f521b841a0883d293a0aa44e0835508fa0a8c3b68278833f0d5c14186d906be2024a4e83f9033e0fac1a98b4c820f023403191b70505039606e815f007e5684282842b040e023433880e50599028e034941f0156028c02983771d5a041c0a18ff918124cd2083c1cd1e7d028e055941f02be028c01793210e2e596c8db819d1ed20a540d94069a83e041c05594b11e160a140ea80692a4254cc37f9505082602043f08087236e368c90281c3059a19dc2ba41d59e160a140349521256a54ca0e6c1cd1ff5041ea0f815902b6041c01793211bea46dc37f81d8820f0564a0f81d5020e076614280aa820f05640ad857f283e01a4a9095332a0a20240ac92b504522cecb4380df020e06620ead5cb2abd0746a0f8f0b0155073614e8fe28367410c8228551208d06767fc8ffb0aa23fda0c7c1331b4a07346e8413383a23bea081cdfd2102155484840ff8afe37d401740fda80e03f4330885f020503f6a0382a30f5a1fbc42f8007049e03fc14080fd0207002c12440fd8d06177c327863d0fde03f40f4825105161d940d787d708460764447870d24a903fe0709253049103a6ad0875681932c3405540b3878e1a62049c3112cc20c1a041d609005d01ae049802e80cb150401740538512019453e806b1512218c0298a7b24de274c703808327cd014e07f8053003a01ac1268a6b0106019453e8a891046218c05993090a4a29da059c0ab287610c47f1405380a62a14035824d14d6020c6008a88810701942368a7c80d7019453e846d00d629ec0418a6b0426063c538408380d629ec043801d10e6019453e888914e2014c2dc95ab099e4ae45428313260e079cadd406b810e00740328a7d0fae1074444858d14e2014c542406580ca21ac439808280cb01ac0328a7b0fae1f64041c08300390196032806b016606cc54487d5003a075404040b380ca02cc03587d503f101960358a7701922a243ea801d00ca01ac0648a890fb229ec081840f14d606742138338819301ac043801d0fae29ec6d593d880d7040c09981f700d629dc8ac8a89010e007448e8a8500a60322035c06b016706cc544406b80d629ec26181f7020603a400e80b303ab040c0299829220e2a1453591df067103a60358a7b03ee04cc074805330522a1453591f70bd20752074c4c3020602ce5388491208101ae0fb8133020601ac53580b314ee456407440b380d629ac0fb8133020602cc074ca89010e03a454e801c81670c4c1098a710992122ca1780ed108e4c1a035c1f7016606cc03540b3820629dc8ac8a89010e48a405941f783ee29ec20d841d14d607e6032801c83ef07e40fb8339084e01ac53541f783f201ac0ceca6b086a00748838080826726bc88d813303f22a24a54819d14ee29c4c148a6b083610c421381f683f3021c00e841d085210d453d8339245a29aa0cec9af223606720fbca7b03ab0ce4b7d80aa833b124496d41339376250c0ce81b315120754248848b026507567a989ae8367021c0b980b2833b040c53b82e309fe121c246813394f636ac538410389ee13cc07f80531b562a1453d819d14ee04cc544808713d248a400e837d14d61f5c08191a3123904ce0ce8a7702661c3407f8053150a17946d58a7b09ea13cc27484f70d0a20fc3ec8763242609344e989d513ae276c53590f11232268c4a181af0c7e56cc1f8862301560df429981b3005e32a40ea95a71505075601783cb1de256d20d9c5d103ee4af43cd8338833b03fc6d58a7b09d213dcb8e92ad150603b40b98bc3151105ce4148a17137d04ce07f8dab14f613d427b81331512021c4f49229003a0df453592652346040a099c7632426275c4d1879081ff29c40408065111101f638687132e6a00ba035c24d00ca02ca02cc4750671014e4ef868100a629f4099887100d629ac0db824d2c2a01941d28d6d003a29ec12b807d14ed014e0f986470d02277c2f58f85000211d419c80ff10520164266910d0bce014c67c8721041d03fe3408a8901fe35e4ada8a8281ff07cc32386811f0a000423b847506722ba44ee40e980d629f42f586810b6e032604380b3911229c2035c06b086a0074043806b086a007421383390f860724acb851701022a24242806b086a007420d8a7b0fc2109c19c87c3086202ac8ae802f0c862eec478885f0e1a4c240e18c0d14be60b429989d503a21572035c06b07060ce407f886b0107021c544406b833a007422189df039217ac340864710e6084c53880590106014c0ea87a90f8a) (ReplayFast.packedGroup 6 0x18cc05796d88023010c18481890d860c1c00880192cf65a1c21540198032062400f805712fa2cf479b40578086006400881890d860c1c215810d2a3e05a200fc0190022011c02181890d861adc35783070612214c397865103a210ac06f951f0a8a5764b838809222100660218189060e056c1a9815f0612004436196870856099402b401186121b0c00c80110be2007c148917b06121cec00f801900221b0c148846314ca0e44023868100b601c61f78198803f0c2418386c30d7e010c008801f008e02c40c480810ce203340538243062a0d540ad86812abe01c4060800703660e6c05f40c1b006501cb2e40a7802200640de80c0810317c405883090e761cf4040941b04850206183804303120d540ad82cc808f02c4184873b03121b0c18380470102006400f85f102ee05e453280a7019a031c8bd40cd8d8652c41aa8a2b0485031e36183090d6e0c1c04080c7014e0064023873b02f229940ba85f1008602c439e8189019a26cc32880c104860c541a883551126056c8af80713006201c8c640cd8d7e0204053834f02f21abc00386810f8e2fbc1f581988183044407440a781020c1c184873b02ee17c40c080430e7a062435780d50cfe031c05383551c72216430f94b102b604447cf885f003a1a04017800b06e62c72053c6b706120c1c05394b1068e087404382b310a5029e1848307010205dc39d85f10e7a19fc06380430d6e1b0c35f89690032011c0bc8a6501620624357835304f603040af8087003a1a042ef8689005e1c4c05386a32db2023c05190950f06040a060c0870181031e300955e818300640bb873b0be21cf433f86b704f65d2c35f86af0d02029e3e38be281031adc36186bf03120c2439d80b1060e011c02181e506a6020425c84cb03a210aca8f806f00da099405580a710a60692053c7dd14be4d54a3d81a510125262040c043010200740c48307008e1b0c0f2835306121cf435b89b303a210ac1a780072a3e01bc13294790156214c0d089ad2816316c0708318810302040c48307008e1b0c02181e506a602c4184873d0d6e1abc1a7968701a6547c037806d04ca02ac0e68669100e1cbc52f8b03034102060218189060e011c36184b90162090c0c486c30086079418383092d0e03942158169229a015e2ef80ab00ae0692021c0b106121cec35f83071946020402183a1014e031c02380c103424adc97440c786120f5c05fd619043e0662053c647032902061838ca30312029c1a8835514ce0c1c37e8080814f0c1c18480b1033e062406683070d6e302405894b106a609eca8d847d19461afc05f80d70742132c0bf8081060e0c2439d8651032a5064a5880530312029c01785d7030a0f4caf181df3092031c31a80ee830b014c1848307005e175c39d8651032a06244078511095a18cc06380ef8b1e1a240779427040a1d84a1e417f800e51e40bf40cd860e328c18486bf0162067c06b80bf0742132c066800728f206120e9c0ab04f6214c6d74185800e11f40bfd5dd06b1033605f8309060e02c40cf8ca32d0e1cec3288195019a05fc1e981db010105fe50383e12462117c0d040cd8ca2033418383090e76065465186c32d0e014c0c48a0707c203040d081e30c4e126c2c7868902fe0612066c809039902fe18483070162067c604873b0d8602fc043824314ca011c1eb40bf86120c1c058819f18121b0c35f873b019a090c0038a6528f2011c05f83de819b0c2418384cb03a651e4066911683a71afc18480b103fd035e18486c30d7e02c4357885f069e51e406b808703fd067e65186bf0e760e740cc8ca30102194c0ca961928f6087a0cac681207906461638afe830b00ac9ee81531d6505fe557864f015d02c635f86b70d5e1b0c3848189060e02c401f951f29620d4c1aa826308020fdc20180ab030a130ca6481d1032a06440af817f04fa30520c8c6bf0d6e1abc361870901620624a8f830729620d4c131835508020fdc2018185098607440ca80ab0322014c13e85d5033d064635f86b70d5e1b0c38480b10312547c18394b106a60d5413184c303a2100c01f8185299210041fb8195102a06440478068833f075480a829d1e85065635b8307007e532405586af267a1cbc2b586390d860c241a783070be2067c215808f04fa06541ec41d1ad0e0c220c2c309003a02ac0c486b72b9e214c00387151f0e41a414a901e81631adc0e696f30162074435240b183120c1c05883d907d60f8452880c1808e1b0c06081e521a102c6b7980ab01620734184873b03121b0c35b86af060e023c0c284c3008619dc06181f506a211741aa8a6704da0ff41ff804707de0ce439788530caa604487a919304e60bac21541d1839a02ac35f86b70d5e1b0c3848809069e341a0c8c189074e0c2439e89b30d7e1adc35786c30e12062c18394b106a60d5488b840107ee0f641eb87a90f8e0604b43834f059a1944c01842b0cd60d7c034819103a213d414082a9106a272c4bb85fd0fe907461a781d103aa13cc0e982a92ad62e320eacfeb1fde1dfc7f441d1850213ccaf38ac4826f1bfc114830706221cfc36c8136839b0af405581a5853e0a9c64081a51b7506ce40483ea82ab0ad40aa407180e203d2006c09b0019067e68b8d5305fa1e146ae40a39ba6028c7fd414782a6051c721419d86221b84049416186225a7c183410782c2))) (q (ReplayFast.packedGroup 6 0x23c14797b3042a2dbc7b88b1481f304dc4e98955157e00cc0cd85d703560074431881b107e18ec28c828f161a559405580f916dd04de55f80f30ec62d4403c8b81033606ac00e886310362854019895f1c0e4f9c41a808f0f52291cbfc955717065abc29f851902a20a3c09a84f31d8903ce55f819b0356007401980f313a6275c4af8e0713464f9cbc9808f029a291c66b8b8281e72afc019819b0bae06ac00e8863103620fcadc930f08fa1f4c3ec8b6f01f24ad48b596ad0082018c0564079957e218c41f8a150ec201e4adc847d0a6e04da03ccabf01e61f645b78615033614d43b080330bae06ac00e89d513ae49c44b580790b5a2bd405580f116a24c2458a40f38ec22afc019819b0bae06ac00e8863103620fc50a97ad1082275c4ed80ed028203c407989a312862c545a887971eaa5cc438b8b6f051e11f405597b7031d066e55f80330336284c5c0419b957e218c329803300ae01949b1866b0cda066c2dd8759035e5eb460889d70e1a268c017879500460ddc05541af957e194c3e987d90c7206ec5b741ab957e218c41f80330fde001cbcf947917061eb4b788a1300ae2e02094cabf010e0074019816b1ad22d442dc8b6f051e1f5c20e812883372afc2ea8032831f07c45b040f9957e45ac0c0818f170618ec07c87a92ad5063e3f0854b148e064c15b808f073e467400041698e1a1c4c38a80ab04c6008c15d413785be2c52012c025010e2e1c5c18133a22e01ee0af8d7917010096012828e808f044406f8106804b029c0198abf142a021c3288b8710d600945a882dd008e2dbc75e89d321e21f843b1836505ba18fc2f980a700f602ac0df84311ba23f947f7813304ba1de43088109020d01ee11d886904d2042c3f58137071a066a023d213083606bc4ea8919134a5d5c055825310d100960198087170e21ac55f802516de011c58a811102d2206c06b815f0cba2e02012c0a70be600cc55f8a150fc2016c055843106ea374403d80d72bb6063c0b48053068e0094308419b81be037401440a7865204f2019c0a70ca6066c2e280d702be2e042c4853503560074320871326da2e1c0ee85391b9e145c5a88201162a017401986812b2e2d04a29808f000108060db81fe8357194c04392b5170e0d3c5b793492f1e2c520cdc0a726c65e7c336867110be081404392b508be066c5c38b6f0402189c0d583350ba2206c3ec8b15062a41cc828978f09e62e041a08c60840b029c00e828f00ba2c540b4810901da04445c090e716a1066e06b93632f3e217c33891170ca6029c04392b5170e2dbc1008b151af62d8422f863503b6065c0fb40a780e602840f480ab014e2d840cd85c50e2e057c5c08535040a007490b89551c0e023c8794205810e051c5c3419b814e2d8405080ab03d2025438b91172f3e5abc047828f10be10945c187b50a3222e4841907d10120072053c0a7051d03a60448095036e044407440a7814202ac0f48089012a285438b819b036e08140748b6f022254440538b5106ba09540ea8f968337194c0cd8bd50415066e0f480a101561c5c039818103364fc45c1420b91e6021c12195da820b041407442058376022404a917901d204140144201836e4ae4103811104b107fe26a8111041907e603281d283ef00bcaeb81d083df01942de413182626102056c131015905ae098935c815304c405441278262049a029c16b00a5059e0b3805282d305a402940998132014a052c0a500a50236046805283d30804029415f8bba014a0adc15b00a505760ae805282b3057c0294097812e014a08ac11500a5044608880528117022c029411382b2014a084c11300a50416082805281bb037402940df81be014a044c08900a5025604a805281a3042402940bf8902034202ac0bf00a90796536813c83c707bc19641df90c60c2a012c02504e902b62a680ac83b3153429741d58a9a1cc2017c583005d074e2bd802e83a315f401741c58ade00ba0dec571005d026604c802e8367158c01740a5814a00ba04fc09f005d06962b5802e83431c8c017419f8ace00ba0cac577005d062e2b6802e811b02340174091812200ba0c2c649005d05fe1bf810e82ef218c16b417587c260c411d4165859e11920a3c34f061505161c88ad282734d7c017407d8e2a01f2086cf3901623c7a077c02f175e014a072c62d2d7d0386394802e81af00bc2ef805281a7218410540a18142014a03ec07d0155033609c816500a5031e0a38dd28183171417240bf84462f5c7c440b1848e0e2c12e40af918a446c42288430eb2188430d82031dee25ea00ad299002a062a053c08704b214da040c1b72ff2117c8d680410e4101c6439836880b7098c11d801f087e09ac1e840578bb200ba023c213157d010e5898b1504be2c8200fc2d30015005600a82db04dd00660bc80191026453cbe540198c960512008c657005d002e18383090d5e1adc36181890086011c00881d101be00646a58057003e1b1c00e9479280e0b840e2802f2cba002c38990b31639007e42f80870bbe007a02bc0110d7e0c2402386af010e445c3e396d300e1006602183090022011c39d8189060e52c40ad8111003208741a3885d10b2187c17a885f003f007401790cb0016529200cc6b700220c1c021810d02b60c24a5880b10e76062400c834706121adc04382b303a5006642e861f0c52) (q (ReplayFast.packedGroup 6 0x4e416184e5222228d483890c900ae06cc198820b2af205a43bc40a9804603848cf81eb0a2100668a1860b003101d6266802480331bac028934b228604cc08791430476021c0558019025e35e48a180ab01821f0c375805126960614272815b05020a8c03a841f00ae0984145825b0151056e3758051269610c4562805705c904be13c8431159500661bb86eb00a24d2c17294c100ae006403a8acb273e2b12087c23b015600b400e810f01560b9499c83770e2a3faa087c6eb00a2450c9a58132820b005c08240bd84220a02037caf3049501b62638024807b015c18f40199bda374401e801906e231141828303234a002c104403d9ba200640e68ded06e20c1462240198032372c01e8ded0602073400c8dcb1bda013639f91a4807b00646e581e5294237b200ccde300320bb46e84019807a08a40e6815b007a08a411b82bf007a08a40e684a90dca1ce46c8806d1be2089c6e88de30e0a043c03780191b4e0f240cc845902160e3cc2e8de4803301341e7819900321ebc00e406f80da37c401e8229057e378c6ef83b108920664012810b08ba3e54c2e406d857e00f411481cd044e378c63686e9017a042c11e82bb0e0a087c254873902fe08843cf87a11bbe1124012812f14ca07d40cc806f00da0ebc31c8da70bfe069a10fc03d045207340adc3051bd902f66f686e1007a1ce41148dd1060a5a946c88da701725d84451913f044a378c1a587051b3e088412993de807b00f412a8de8807b37bc39b82bf1bc6374418d825702b6367c10f84f5017a23d412893d3224a0d4c13f87830f0237b46f98deb060a54cc6da803d101202cc6f842579ba20afc6c88307017232bc47c88ab01b600dc6f393390f0237aa01ecdb5007a00d46f38d9121de37a411482559bde1e146e842538892377a126c34d232108a65028dec844700dc485421f9b3e372c89e8dee841f3f7c2229006841b0e5c84287812111082e0cc801d011e0cc41de847510da5c8c18f8007219d07661b5864703b108261bc836704a10816008864d03b1080626588c083ff008c08541f180ae4d8a0f5c2c303b5078e11d801f13ca1eec365839904cd072e01282cf061106fe0f5834e83730dac03281f6835f0dac03d40478c8e1a043fe804714aa007c3a6404781ae4d2c9d7804682cf059c2e380dd01be14120d5c68f0cda04242de86350b8d065e9148024812314e400e4021836e371422f8197012200a2009c0210026448427d41a5859e00920cdcdab004902260dc808908bd0256bfc8029032e02540ed418f8e2a02aa0c6c75b0049061e45d8024830722840124175836e135454d8d6c826f1ab436c86e52a120552093c613024d04a608a816681ef5c8c0124085818a448203dc0650796074203cc0d5265501ce0c087a90bee05d2024c21102bd00ce3f484e2804b0214012803306d601e40c14033810a0094ae7801d00e600cc03d8b6f2e1601e44db804912b203da03dc025003a02145c387d52b9e00cc03c85d100f602ac2f489b712b204a203dc07900f627540248085170e01cc012801d006619145848b810e261f54ae78a15000e4b7498195451c1e423485e847d0eb22d4404b808f055e1c1c0c64129804a0074039804901ef4b0488b8b8280f7009400e8713010a2e1c3ea80330c8a573c039898324e257f43fc85610f52145cacb82fa8093009400e8713010a2e1c0af81471701009603c8651010a2e1c0128b830d0201ec3474025810a2e1c012881b069e194450a80330bca18fc094813700920264052808d015603dc147818f04261ea458a868f300619b4338880903a6061c31a956b16de0824082818101f2078c014418f804a012405280ab026e00cc31f85e5010a0d3c3288213162a1a3c335866d030e2dbc3f081c3229e069431c4187810a2e1c019837504262c54ab991e92aca2d4429989d7022216f44d195a7170103de0128049013204a42f98651142a15cc8a1915b0d5a1abc35887c101ee5262024c025026e00cc31f85f3010a2e1c28c85d114d22e0402280490eb21d8c5a88115201616fc2e087810b0e14cc6e74049804a17cc0228519026e17440c38049051d011602296ae830f0004844907b02831b8ca4e4137810a2e1c06b815f14d22e02094c085170e061c0194025810a2e1c0198129004a061c5c14073810a2e1c0198073026e2e0c03c8141004a061e5b0834f011e477a0c1c0d702a3001c34a41418066072c00e8085026e2e0c4cd8b86826f01e4094413381ae445a094c08502662e1a07cc1112b5502160428079010e007488b80d702be2e040ee8a0916a21d6407c8b1500ba0a3a07cc11103fe13549794085810a01c41474085825203e41d18033010e2e0c2f2801d026e1eb429c836b0d1e4a9c5b787d7084638ec86d9301243a0a3c0c189af136213a428e89151c0e20d432d881f103a021452b4129806604a458a413780f2021c00e853901ad04a6109828e81f300cc0e48087170600745b081a30f62061c04787cb1e3103ce344869080f300cc10b828e80672afc0198079170e021c00e80f317060a3c10a886f162a03e42dc8b6f083a523471d40f9957e01e45c38033051e085458a8a150c1d03ce1478abf00f22e1c88b8681142a00cc10a8b15036e58540948d6d00ae2d44a7a8b8080f32afc01981ab003a01e45c080f30ec62d4407c8b83148e) (ReplayFast.packedGroup 6 0x4c0558081033211d4378403386f24e7c2ea801b01561274236859500662d5a017c003010e06fc2ea801b002602ac012837916ba4acc5cf802f08da1654019cff90e2e015a017c1b7010e02ac329819b04f657c464a808100b23e4a001c1bf0baa02ac0128379003a1c5421982150b2a1e64001899d133e268488d8e0713064b7495190e903321ea43d69713163a065c5d1401b8baa006c10a80ab003a1c54439802506f216543cc828503c1006e055802506f206fc00d85d70e2e0854043817b0b2a0a14590881b0f3226744cf911b1c0e43649f3807100b1006e0df87ef0156009432981c902f60de401984250832066400d8a47042a13cc27697f9005e17549f3881b273e00044e089c92cb6446c4d192db0f321f4c30a870d299a144403487a904821cfc03880431eaa2f54bc68b1c80871fbc0e4801b010e010c5ba8119004101c60c18285162500ce0558025037e021c10a8033164200bc23682848067175410a802506f24e7c019846d09d20a1458d805700ca4d8c828866d27dd00ce0df802502f60de49cf93e7139a250c27f847d090a0694142826103e22c6a017c08716420a147aa9403053e4a1c5bd4025842e00cc5658071004a1c342ea817b06f24e7c562802f003a01d438b80ab013e03140cc84752f66085409340c5815627ccba081e3057a0104098409f842e00cc565807106f22f4c55c947f246a3af203ac025042e00cc5658379273e2b14386817b00ae01941698019018a01ae3719665293a05ba017c70d0fde1c4c003836b00ae01948609111005e1c6c1694033842e01c44f980250e1a17540bd8087003a1c4c38a836b01560b540cf807504a60abc15d8ab9038a015c032802f00d6027c0198abd05ae121c828419f842e021c00e807105aa0de42369403139227344d1894328fe1d64c1a8abd05ae5f9a038c07110d62b2a0bfd14f13ca204c3ef817384760fac0c594930c22553c14982b8804b17540e08379042e0854559819b157a06fc3cc899d11fa446cab28acb02e609f40de802515720afc3ac80ed066d049e55993091579000e1bc8003003a02ac38a8594800713a410a821708fa007443982e3024e2acc0cd8229157a000c318904509161a2414a8aca824f07541b584e908fa0de412d8127064205fc7fc8d17033e55e2093c21504b607541b580ab003a05ec0d282dd04c21a3c91e96a100ae01a48cf844b1636049c2c48adf04da2c82171c01d01561c5482342e184b60c8216fd11717190b7633a8677048504c615e82b500c604c216dc7b521050b662798fe8827b11e409e406f80de007216bd2090502108c14542d5a81e0a02169c36b03a50b4640482cfab2e062a012c9f9004904be221812e828b051401240a78886029a0b2c1650049005600a80248087110c02142cb88864d920b9c17300490586221816082e305c4012400d801a009208fc11f004906a60d48024858f110c1a041cf839e0092161c44306550aee4df8024856f271401242b3ae3a0092096c12d004904ae221812a856352cc01242af94160092154c82d00490a9e221852a8543110c179429f88860ba214dc44305bd0a5e22182dc852b16dc012429393c20092148cea10049023e221808e851f110c165428988863f52143c44329310a16c1480248507110cae3427fa6e2009213ed807004909eebee802484eb179c012427385620092137c5af004909b6886802484d74ab40124269944a0092131c29100490986a25802484bf4e94012425da45a009212dc909004905f6221817c84b3110c8b2425788862f3212ac4430ef5094e414802483e707cc012424b88860b9a121c463004908f62288024846f110c1cd4229a1be0092113c44304b9089626580248443130c012421f89920092109c4430485083627d97f9139e0b4401441a388ea10447f140ada2d61f840208da1015904ee2aa8d9a820704ec10e40a389e63faa04ac0a30f02040a044c089012903860d180e08417202c1af42059636084c562420186de0d6c12841f5810e0b320f5c01103d207420f2c36b03a1062e5f1816882b70b5401240c380ce030c00c801f02b6012c3a6831082b7019c1dd80c38dc61b7426040678186019c0ad80d681870064033818b0186035a0ecc2a3273e09e20e2cab925662b120dec489004906ce12887650545030e37180930096557c89080c30d023e120d3c6e30e9906161dc83c71d9105feb9d8b13090e2c3a09dc13b060d05a61f783e10331056e00c80c4825f0b7c124410f84a21d8c13c40c586220c24025808480cf006403386e30dba0c44184804b018a44840ac81cc80cf4d2c025809280331bac028934b05ca1714375805103b200640cc80670a2e06f402b80d722861a040978087003a4724436810f011e11d4100815385464acc128410f821e0a8c94790f2825f03c423a810f86f20004063c305018d03c613c8d790545038600e87af06663c3c826847505b1030610683970f161e1484840a99bb6054c0a68d9880cf450c34086eb00a24d2c03381c526c5019e00c91810dd601449a5806701520072033d143003246043758051269604e40c982c30d02008c0cc82270fde1ebc0608067209a516c1984067800e0be40cc808f08ea4d8c613824901ae015c151945b310603c419880671d91030600c886d03321ebc3f791810dd6014410291432696)))) (q (q (ReplayFast.packedGroup 6 0x1661da954080a3236448188dd12665a1c18194a109ea0dec189825708f60f141d683c7033a40ec0bc8f1c80131c4c14c86d12d0e3b3470b8ed722160fb40ce88dd016a001400480bb1db6460c0148039078e3a4c97781790f6e1e7475f404b804e010414c80aa8083011402080a50156012c0228041011a029401387812942010c386828d00a205747bf82311e49014674d82311d2d012e0228041011a029439f81a7004e035c3c09687060652840218f7f1c4e3ddc1188223045e3ca2020c73f008a069c01387810f125a1c18194a100861c5c389804b1f063dfc7138f7700b23ca402880411d31014602194a10096009c02287170e261e247c187811efe0164794873f034e3ddcb4383031c4e00dc7b3834509ea014418e8f7300bf16943a640598e7e069ca508f772d0e0c0c7138037033a3d9c0318d65067e4b3442883e31ee63d6427384530876248449788a508f6242c0958e9880971c4c38887170e7e01140d380270f025a1c18194a102ba012c7bc8f6d1d3638ac27a819d04463e2c45388a91156239c49189a91266241c18b911f1e5a0c8c7ba8f5f01d60ef47a8843b08f60e0428c87b680971c5c02594a10e1a0ad4055405186f6241448188e7114a537c00280da8097057c88140458e1a012a020c037045e242a013d68706065284021870d00823d0c0338f4100a236cc2aa83cb020e08740818027216a095c0228f4880a35a1c02094a100863d0c18180d70e2e02ac04b80a12d0e019c0ce82ce80835a1c181804100a20a747204051ad0e0c0c02080431c8e01446c780671c8a1b44a5080ab014a1c4cb43823511ba460c49989251c8639041dc84f308f610ec1f1919d033a0a9c7268e3f0a321e743db4051ad0e010418180431c8e019c722855501ad01063868041009501160de92e080835a1c18194a1033a1b44a509687008202dca9283ed053a14a2020c04300823ab40ae8ff88083010cb43873f034e011401a86d100a23ae41e380b32a46235c46e80b5000a0024367893300723a3c020847b09d23abc11e95411d510106020968704560b2c18980fd1d3a018c19d80291d5e05e42228ea880a300d4b438303294208ac0ae80cb20360f1c059952311ae001400486cf00be00e477f8041005205e47ef879d071205841074045a016057475840438e1a17143bf878b0f0e016402296870e7e528418181a71fee404c8088e451e82053c368803500a2549411c8eb111ba0a24499847b09d21744021900480a33fdc1dc8fe6809752840e640458f16011402c900f00a2006438681cc808b1e2c02c900f0b8a012c88b8044809701443c58059201e006418885c50a06012c04280711e8d014602c878b0b8a140c807882700fa0c4472486eb00a21fb4066814f2696029203ec04b027d01663c585c50e1a145c2a880f500b201f42cb89ff1c9101f62a8859700b21c3428b85c501ea1e2c724807d028652c475a407d80b21e2c2a885971c920bfc7a385c50a061c3428b80f500e3023405280ab0462038a02cc78b0efe5a1c18185971c96154428b85c50e1a00bcb2d955d0b8a1c3428b855101ea021c2ea801d014a063a021c8512cb65574017c06505a500963288a1f2c32453a00dd04f208e2024003401388fa0b82001c17b000600bc11d8025003621c42ea83790026010ca3f899d223601d40c484930e9a55fc02c807080eb3ffc2798fee808705ec11d875901024b84021870d00fa07fc0e6801d148e011403a851900f33fdc2798fe680eb2d643b18ba2808705ec11d88710f3216544ce899f223643c402187a900f20672021d2e102f627948d79713056e060403a956517464fa4021408180e205ec11d801f0ca61c3402c826703fe07344e9871312be43c4703801d2cfe291c12081e3045a1c940d2800d030218cc49493e912da16245cd407182f608ec00f8595030e46940518ffa80b305ec11d801f10e21c3413381ff02aa0734389826501360074523824103c614440c087d3041a576c06a847d06e64b6c5d1402f803621c42ea8003004a194c0bd837906fe066423a8001233a00bc00e80590f5258643df8bb30bd61a04426949d22fa27044e489cd0e7e446c4d1894328fe1e643868071100a020400580c3079a156406382ab2ad20b041a940818d0217ac0cc837f0ca64b8404080750376152cb0a86390a92098c0be828e810321c4ab297b7090e2d7203acb7b0ec62d3a038c47510e2400a02cc19920023f8c7fc827707860f040338efd1e7e565c1f9402f8fde1ebc00394532139006e043801d005e000400d819928a610a43d7904c803705ec001823b004a00bc000919d0036021c00e887100ba182cba6963f00b2065c2dc828680b3021c00e8b0f163a4acc29c8b1b0087008c02b81b8805f021c00e8871000600942368475032e066412e821509e6182c5898b1d0a7238ec0c081388037000c0128653003611b423a8253044a073c0cc401b86f2000c10a8013004a4b0c04386530002467400d8285023a13540ba8d6d046e0664a29809b17e2221457180a880370074589841d1fc5000e00d8013004a194c1bc8003010e00bcaed80ab02f6089c12382c903760b140cc8269016204344f38a1d0cea19dc0d48272806702b495a402f837e006c055802506f200bc9cf8033033609ec076804316ea12645ab4043804a00bc019827b0006) (q (ReplayFast.packedGroup 6 0x275c8788e0712d6268c41a96cd0f2a1e3c3d482a306ce00ec100870d02be445c5c68359264e19440cc8813229e08ec0bf87db050d01262ea85d1049e0dac08a807e80570024124883f00560a2c0b1934f22360844024864329560a8c0af9117059a2e3433685e515aa19940da404980120924015828b107e058c9a789d31036381c41a82110f52275c4d190f103920dac06b80ef02661a5403b81510cd619bc3388b8d0bca18fc9c085330092145c17285fb030205a2024c1d103a60234052870d034202ac939820b038e0592015c07110460024124883f014e00ac0cc807700ce0124a3c95970f86001a024c071001209245c6883900920a8a03bc8230012092441f829b058e1a1488b8b8d06b2084441c8651054602bc094811512ba035466b807e805741ac015407180120924152883f103600540cc8125005700ac16f4015907e00540c18171000e5a1c812402b824a2e3402480f080130a940e4883f001201c403685d5093a09447b8812305160a7c3ec886325b6029c16189d313aa257c8788e07130649c401c87a900fa0074328807f0c8601dc01580672b2e2e349f480738a3201cc064402b824601b42ea85c70056553c289407f80ae1a3c33681ee80fb07243f782d72e16001c02b906280db0424036867b02be47ec0d540718012208c41f82a300e20a2c0e1807f04a20a5c03e808101da081c33880ef10c63e32040c863177101fe2c486851b4656ac0f380ed1372259cae98d79171901c6151824f107e0c7c00481fb0fb2125c0df92d1108e186429e8a1300e21624411821912a2233c0f6807e801307ec0f9819b0516002403682a300e20944088826a80e31f6441f84a100e206fc9e494ab25a2274c4ea80d7026614ec703891902a22e34ad982190fde051c468881b28fa222a038c83f0ca20dacae794aa80db057c084862b035500260cd828b107e01b406a80d900e2094410480090942218cc2a95b880fb082441f81d880e307cc10f81a50552033a036c19b05161f64036881b056606fc4fd82a280db05dc1284011802207da031c23b002a072c00f965b0e9a469400b86e32b2e05ca007c003184e003c05080e9011202ac01d82c50331003e00781b702090186052810a80bf04f40334059842203ba028c06500ae0b4a025c5d10b9200bc5ab4029ad0e000c06e80df01ea0294046802906d61a54077806108da0512022d59705ed010e1e5816e808311b423a8293033100e64108834806b02ac1bb80ab003a1c5443687fb0baa495a013c05702dd005e370874c8013000c0874005ad0e0c0c02180270f121e0402086d1053200140258017034a01140048e7b1d16019c73a823511ae236422d8903062e00d471b8e6d22063594382806d07965df409d4009808a001402080272d0e0c0ca50819d001200e403380508073010cb4394a10606009c0208005008a067400486d10532012c73c899711ae236422d8903062e00d401c4009ad0e1b4414c804b0f023a241e3800880a35a1ca508303033a011400b81a500821b440138299000a012c39f805100b208d446b88d908b6240c18b803500be38c202cc2991ce638cc9e7899680a35a1ca508303033a011400b80410da2009c14c80050096359442880511cce39cc01a9135132d01463688299009608d446e88d91266240c01a8e6b078e0f72022d68700821b440138299000a012c3c087890606010c7318e5f1cca019c72e823511ae116c45783171c5e440c6b285a110a2396c1918148802f5a1c02086d1004e0a64002804b0f021e2418180431926005c7318e5f1cca019c72e823511ae236422d88af12060c5c71780452206396c2d083230202120c1bd4017ad0e0104368802705320014025830329421c3402884f1077208cc00b88dd0fe2203c8ce8925087609c41f1828680a30144b4380410da2009c14c800500961e2418183c7002e3962028d68700821b440138299000a012c1818e56809702dc1f64017ad0e52841818005004e010414c86d100861c34a92823311ae237446c845b124a240c18b8009006a00e40228e3122061c1419f83cb0e26005cbbe83e309ea10ec72740458686057c23940399c6a39a44288d64806b139c191837a802f528419f8255002e08fa004d6870da25494076968705321b4411988d91206237449287810e1a041c05580a509ea3954389837b08760c4c1f1850e800b009c02082990da21e04b43830329421cfc0048067008a05740028ed91c323b440ce84f5046a0fb477188dd11b202d41e38933120611ec1bd83130495001602296870012009c02082990156025c045815d00ce1b4418194a1045600d40ad802902da012c70a8ecb22160fb40ce88d7000a3b4c36780391d2205e402c8eba80970a643689687033a012c88c968707b9012e1e283ad078e3a540bc8ec0806b0114004802700820a64368804b001201140ae802700820a6436896870606385401a83ed016a001412a8313067e03f474f404bad0e5284181819d02ba0614b43823311b2240c39f84f506f60c4c3a6815f01cd0116013804105325284386821a80130114013804105325a1c18194a10e7e010c11581a70096022c05280970012052c0318e5f1cde014411a406382da009c02082990da25a1c18194a100861c3488583ed11ae00143678051018241ec0ce8289211600e478a81792066) (ReplayFast.packedGroup 6 0xa8c0df85891412008c6598249005a16740994023802a1d64000800904f20044043801d0ee20a8c50481bf025a066409e80130ce216740774011802a1d640048279010e00740008023033606fc124802b0546054c504801103d2516a015c00904f20004011808700560dac02b8065222e1a3c33586712af2097c0cc87cb01c100ae00482790002008c0cd8249010e007429c8b8d0bd6191c88b826f017a057a011c00904f2021c00e8023171a18f42f28251002a21b441082f70a7200e499b836b1382145c01582a30ed2015c032807f03f2079414494b1234a12a2015c001001209e49598e3d01de4a9c1634023802a1d640048279010e007434081bf00460a8c0a98a0901dd00560048279010e0074000983501ee06fc124802b054616240168681002a09440a981dd01dd00b60df8b8d05ee17948374015adf20be433e866f01ee029c06181bf010e191c00a95971f0a483c05587a9005a3504837402b801209e400080f7014e60d412481bf010e0074152802b0c8e1a0488b802300ae019c26887b9002a1c4c30482f9015607549078121005a3b1a015c00904f20004c1a8249037e03dc043801d171a0bdc2f2853920de161c0134023814e445c2e2805702be019c38982092b2e1e643d4899f1c0e00e200ac6810c8e03dc06190310c120964acb401184a20a040048279010e007412782a3002a06ccb6680fb005a10bc4b29311015606644ce820100560182000c1bf0516002413c8087003a1f5c00880010c821c4c29c8b8d0bd6191c3408295014e008c34780672dc5008e93d803880030dac0048279010e00440008d6900ae06ac2ea82091fd2007416b806f0046309a000c36b0516002413c8087003a1f5c00882a5049e00c414082d70c8a005426a8033006a18bc3f1803b01e609d40538e23033200f40009055088a5094c26902a807b03cc0438d6d048a0d8cb1f8286807718cc26a905d20c6411482896871096213c15d80c3088e0b4c0268fc6806b0044004827909aa093c043803520ba586c71c90610dc6011201ac011001209e426a82a3054a03cc01a84d5000241546a1859d04ea35b4a128759014e023c222824510ba40ac141882504b20a9a01ac28b001209e4043801d0fae5a1cb0d8e3900ce181c3728045171a45c40b4403381ae0444ad74015849e054c06b905d2cb60052018c011001209e41528537184e13540a981e880571c343c7402193ca0662008c01104910056151824f001209e4043801d04a206ccb7581dd01ae417a009c253034a08941214011837e0a2c0048279010e00743eb801100262e3417b85390c7a0dac02b868f0d2a19b4013884f10a21dc4128849f064a02ac00a85d5014a06bc041851715290056852961b214d004e0048279010e00743eb91170b8a057c02b82110c821c4c140860b0332105c3d787d12c0e26c40a6932a802306fc145800904f2021c00e87d703621a1c12782a30022445c3408013026601640a982810c16066417c813d122e017c0d282250562565a009c5890c821c4c29a8dcf0a2e565c3d487f9135e26c44bc8e070cbe20d2008c2a30b12093c0df800904f2021c00e828b03622e3417b85e50a7241bc00880d701de004c128849f2626270cb664013844a09840d2968700a900460df82f7054616245c685e520de007429c800904f2167410881530eb20a0413f919f004601bc01a4009854a00241408011104620fc342834f014e004c3298007002a231488d9433276649bc1518251051606ec8b587e122e60604124812f058e02bc42188450d12019c02b815f0c421d6410180ed026a03941b98033171a016c147984b032600c200ac83f0026001c00880a7069e0a94004828113824f9c047860b171a00541248839054600840af8089061a034406e8591228204a468585bd0e061b32010c009050220fc009801113824f9c047860b171a0d3c00a824910720a8c00397f9104620d43d4955712de25744a98653054a175424e825100764fa431d8072802b0024140883f002600444e093e7011e182c5c680072ff225bc15281b7184e2f640c093e903d2008424e811704a1004e00482810026194c00a401380120a0432c883f069e0044411869528f22e3400989c11396446ca19897724de0a8c1458057248e45aa009c5c5107e0d3c41188350f5200aa008c0130ca6004400ac83f003a05440039479171a14e401e80d28023004c32982a510c6004441f8049002a0a443f092b522d606340eb85eb01e2445c032803302bd01260098653002201241428249054a206c431883f0516058c6bd8e0d036206644e989d713b2446cbfc860b12be381c4b588cd171a20d42f287a92aae013c151803b15aa18ec66b86650b0e080c0da813502bd013e4dc81fd1ae100ee29f807e8057203c9189763032a117a009c00905010046004883f05020944087834f1036004cadc89d313ae381c4d188350f520044104947e80230024140802b03d2035c09981db0c4e07ac02780108057002414085d128d20fec3c7801d01561c3405083b2801320fc0048249035a06fc01585c50baa17441278049222e0dac077807f00ca09441908b8d02a219b4337867101da16ecabf8bdb1036455c09289d313b2066470388cd106a080c3d482c704e61b341c395f8805720fc0df80090492072401582510642043c40d915713a6))) (q (ReplayFast.packedGroup 5 0x421407f800f000a033c01f80dd00d20db40c5401b800205ec0a080c2801700ac012802d0002002cb3f89c71306001c43895db0036021c268801d00ba1c4c32088011625006e000817b02d6576c005846d00ce00840138007042600c400d859480631c3438b8005012a02ac0ae97c2801700040bd806702d60084013965b10e200c40cc81830016047c05583750e2e1e644cf8e07006a00cc7f54035800213cc20c979516f500c6000847502f6019caed82250442006c0d18b7716ea35e45bd401b800221c427c904b0f02006cacb8b9b03be2e8a005c00102f606944e7823b02b2002c8d281cc805f00040bd81a5139e03741ab81e30112018a010c00102f60d5cb2d85190a7200840d2801d005e00c405583750e2e4034019c6d9193100c6000817b139e078c06a818106e500be00085f3233a0664b0c847505b50086000863b0a3221c40bd846d1042198c7fb933703020dd43d487b5004202aa016c02d0001009e000817b00ce596ca4e86e12b2e00ac01780270eb2021c3b88b9b14120072015c02b000100be000965b0a720da4013c02d2ab90096000965b004a527439c96eb0eea1b8437186d9004e00b6001815e804f565c5ac802f010e0242012c0012cb605ec01286e50dc21b8c36c959702d22d640c08027013a2d3406081cd02aa11b409b82b72ef9009e000800302be035c9ba8b56804b00040128671001e001c587805d003a021c0fa8b5d02be2d5c970801521c50096013874d0002001c587873f0e76467402e801d010e1944016824304e60b24123802510261a04854402d8002001c587805d003a021c11395da804f0004b2d802700061c340af80d716ae3f2c0ef808716b900ae00180d6804f00043a6873d2cb605ec0158475169a00b4018823b2032599c64c8087004e4b82018c0010e1a21c43a6873f005600b43cc899f12be11d4236830700021cfc39a817b01aa167c7df81911e8500b627a800080573fe408d8000804742247e4907b1cbe3eac05c80370e8e228c06d400f80060002003c001000621c40bd806d0022596c011811101f20d5caee95db04d611f426a846d2cfe557400389cd01861944007894302ce035c01584f9064e3ffc7fb804705e2106c901402b800205ec438904b09fe0dd43c080ab208e469439f8157003d008e000800300da0044b2d88712dd6008c9708087037a60d400e846d2cfe0a844e389cd1306250c01584ff017e1e043c28b4f208a200432080d68057000400e800300de0b5c0508c268047000400a904b09f23ffa00ac00109e613d47f7401189260002004c3cb00f6044c0f740018002002413c8087003a00543ac80110ee2) (q (ReplayFast.packedGroup 4 0xc000800506ca0024003815f1ff20004004800506ca001c0af82d8800f000400283650926596c18996eb00ea1d94003400980120044b2d85d106d617242e28695000e01ac00540078002596c00283650626001c58d96eb00ba007404392e1002a3ffa005c36b00ca01ec02881eb0132029416888528013000400885c5000a0d94b2780090b2e57a42798e42801300040bd8019000a0d9403c4005800200142e2911702f6004400480190dc6557c0494009800200142ea85d12bb617242e2800700160024029812903d20812004c001001a00142ea85d12bb6002c008965b01de19b41b585c50d2a002401088512ab9003600080050baa1744aed800b00220d5c077867106d6171434a817b08da11d40d280130332054401780ab06ea13cc7f395e901ba037c014964f01120b42005c5d10baa03bc336836b0b8a1a542e48b57009601fc0218009049a462c39c84a8800b0044000817b2cb6009400d800508da11d4005964f003e0d5c8d280172b2e003c06e80df033205540e6818b03060034a8c400b800a0094005800102f60104055837505b1001600080250036002c0bd800500423fe4060837906ea1b648d280930e7e02ac1568022804300040bd964f0182007c8d240058002002c012801b10e242340bd949d0e721b9437086d92b2e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40536 : (runProg 6 (evenMask 217) (s40536,get4 s40536 0) p40536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h38 h56 h62 h78 h88 h92 h94 h102 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s40536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3077,(R (R Z7658 u88 88) u94 94),(R u1 Z3 1)⟩,⟨(R u16 Z732 16),(R (R Z4126 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1403,Z5379,Z1403,Z1403⟩,⟨Z2199,Z6857,Z2199,Z2199⟩⟩,⟨⟨Z164,Z3318,(R Z7779 u94 94),Z164⟩,⟨Z990,(R (R Z4759 u14 14) u78 78),Z990,Z990⟩,⟨Z1574,Z6050,Z1574,Z1574⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7030,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z324,Z3545,Z324,Z324⟩,⟨Z1128,Z5022,Z1128,Z1128⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),Z6418,(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2612 113),(R (R Z7234 u54 54) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3733,Z459,Z459⟩,⟨Z1267,(R (R Z5141 u14 14) u78 78),Z1267,Z1267⟩,⟨Z1887,(R Z6674 u54 54),Z1887,Z1887⟩,⟨(R u56 Z2847 56),Z7477,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 (R u45 Z3115 45) 62),(R (R Z7682 u54 54) u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4153 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1422,Z5511,Z1422,Z1422⟩,⟨(R u43 Z2224 43),Z6933,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z184,Z3366,Z7798,Z184⟩,⟨Z1006,Z4828,Z1006,Z1006⟩,⟨Z1590,(R Z6134 u94 94),Z1590,Z1590⟩,⟨(R u49 Z2495 49),Z7087,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z345,Z3582,Z345,Z345⟩,⟨Z1155,(R (R Z5072 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1755,(R Z6482 u88 88),Z1755,Z1755⟩,⟨Z2664,Z7292,Z2664,Z2664⟩⟩,⟨⟨(R Z507 u78 78),Z3828,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1306,(R (R Z5180 u14 14) u78 78),Z1306,Z1306⟩,⟨Z1996,(R Z6739 u94 94),Z1996,Z1996⟩,⟨(R u113 Z2924 113),(R Z7525 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3232,(R (R Z7733 u92 92) u94 94),(R u65 Z63 65)⟩,⟨Z923,Z4374,Z923,Z923⟩,⟨Z1439,Z5662,Z1439,Z1439⟩,⟨(R u43 Z2250 43),(R (R Z6972 u88 88) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3434,(R Z7839 u54 54),(R u65 Z221 65)⟩,⟨Z1044,(R (R Z4911 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1608,(R Z6218 u54 54),Z1608,Z1608⟩,⟨(R u113 Z2516 113),Z7126,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3616,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1188,(R (R Z5092 u14 14) u78 78),Z1188,Z1188⟩,⟨(R u107 Z1815 107),(R (R Z6553 u54 54) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),(R Z7427 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3873,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1322,Z5258,Z1322,Z1322⟩,⟨(R Z2047 u111 111),(R Z6796 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2987,(R Z7573 u88 88),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u62 Z3265 62),(R Z7757 u92 92),(R u65 Z116 65)⟩,⟨Z962,Z4600,Z962,Z962⟩,⟨(R Z1515 u94 94),Z5958,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2308 45),(R (R Z7005 u54 54) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3496,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1090,Z4960,Z1090,Z1090⟩,⟨Z1624,Z6350,Z1624,Z1624⟩,⟨(R u113 Z2553 113),(R Z7168 u54 54),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3675,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u56 Z1208 56),(R (R Z5116 u14 14) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1863,(R Z6597 u94 94),Z1863,Z1863⟩,⟨(R u56 Z2795 56),(R Z7451 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z3979 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5333,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R (R Z2098 u102 102) u120 120),Z6833,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u107 Z3035 107),(R (R Z7639 u54 54) u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3089,(R (R Z7663 u54 54) u88 88),(R u1 Z12 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4133 u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1409 u92 92),Z5402,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2203,(R Z6870 u54 54),Z2203,Z2203⟩⟩,⟨⟨Z172,Z3323,(R Z7784 u94 94),Z172⟩,⟨Z994,(R (R Z4767 u14 14) u78 78),Z994,Z994⟩,⟨Z1578,(R Z6066 u94 94),Z1578,Z1578⟩,⟨(R u112 Z2475 112),Z7034,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z330,Z3553,Z330,Z330⟩,⟨(R (R Z1143 u88 88) u94 94),Z5055,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z6434 u54 54),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2617 113),Z7247,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3756,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1279,(R (R Z5148 u14 14) u78 78),Z1279,Z1279⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6694 u54 54),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u56 Z2858 56),(R Z7484 u54 54),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3147 109),(R Z7689 u92 92),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4164 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1426,Z5545,Z1426,Z1426⟩,⟨(R u107 Z2229 107),(R Z6942 u54 54),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z188,Z3376,(R Z7812 u54 54),Z188⟩,⟨Z1014,Z4849,Z1014,Z1014⟩,⟨Z1594,Z6158,Z1594,Z1594⟩,⟨(R u49 Z2502 49),(R Z7107 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z349,Z3591,Z349,Z349⟩,⟨Z1159,(R (R Z5076 u14 14) u78 78),Z1159,Z1159⟩,⟨(R Z1778 u102 102),(R Z6498 u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2674,Z7405,Z2674,Z2674⟩⟩,⟨⟨(R Z511 u78 78),Z3845,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,Z5196,Z1310,Z1310⟩,⟨Z2018,(R Z6755 u94 94),Z2018,Z2018⟩,⟨Z2946,(R Z7530 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3237,(R (R (R Z7737 u54 54) u92 92) u94 94),(R u65 Z67 65)⟩,⟨Z930,Z4410,Z930,Z930⟩,⟨Z1471,Z5695,Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R (R Z6978 u54 54) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3463,Z7848,(R u65 Z231 65)⟩,⟨Z1065,(R (R Z4918 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1612,Z6294,Z1612,Z1612⟩,⟨(R u113 Z2520 113),(R Z7135 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z365,Z3633,Z365,Z365⟩,⟨Z1192,(R (R Z5099 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u107 Z1828 107),(R Z6566 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),(R Z7431 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z3877,Z565,Z565⟩,⟨Z1326,Z5271,Z1326,Z1326⟩,⟨(R u56 (R u38 Z2052 38) 56),(R Z6806 u88 88),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨(R Z2994 u126 126),(R Z7599 u94 94),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3271,(R Z7762 u92 92),(R u65 Z126 65)⟩,⟨Z970,Z4692,Z970,Z970⟩,⟨Z1520,(R Z5982 u88 88),Z1520,Z1520⟩,⟨(R (R u45 Z2312 45) u46 46),Z7010,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3503,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1095,Z4978,Z1095,Z1095⟩,⟨(R u16 Z1628 16),(R Z6366 u94 94),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2557 113),(R Z7190 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3683,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1213,(R (R Z5121 u14 14) u78 78),Z1213,Z1213⟩,⟨Z1870,Z6610,Z1870,Z1870⟩,⟨Z2827,(R Z7456 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u45 Z634 45),Z4012,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1365,Z5346,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6842 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3044 107),(R (R Z7646 u88 88) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3101 u92 92),(R Z7670 u88 88),(R u65 Z21 65)⟩,⟨(R u16 Z782 16),(R (R Z4142 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1414,Z5443,Z1414,Z1414⟩,⟨(R u43 Z2210 43),(R Z6880 u54 54),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z176,Z3328,(R Z7788 u94 94),Z176⟩,⟨Z998,Z4787,Z998,Z998⟩,⟨Z1582,Z6094,Z1582,Z1582⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R Z7044 u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z334,Z3560,Z334,Z334⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5060 u14 14) u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6450 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2640 56),(R Z7256 u92 92),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z488,Z3771,Z488,Z488⟩,⟨Z1286,(R (R Z5156 u14 14) u78 78),Z1286,Z1286⟩,⟨(R u109 Z1931 109),(R Z6721 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 (R Z2862 u54 54) 56),(R (R Z7502 u88 88) u92 92),(R u56 (R Z2862 u54 54) 56),(R u56 (R Z2862 u54 54) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 Z3165 62),(R Z7697 u94 94),(R u1 Z39 1)⟩,⟨Z904,(R (R Z4180 u14 14) u78 78),Z904,Z904⟩,⟨Z1430,Z5610,Z1430,Z1430⟩,⟨(R u107 Z2234 107),Z6951,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z192,Z3385,(R Z7823 u54 54),Z192⟩,⟨Z1031,Z4891,Z1031,Z1031⟩,⟨Z1600,(R Z6186 u88 88),Z1600,Z1600⟩,⟨(R u113 Z2508 113),(R Z7111 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z353,Z3601,Z353,Z353⟩,⟨Z1164,(R (R Z5081 u14 14) u78 78),Z1164,Z1164⟩,⟨(R Z1782 u102 102),(R Z6518 u54 54),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2679 u120 120),(R Z7411 u88 88),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z3859,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1314,Z5207,Z1314,Z1314⟩,⟨Z2029,Z6780,Z2029,Z2029⟩,⟨Z2962,Z7552,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3246,(R Z7742 u92 92),(R u65 Z71 65)⟩,⟨Z934,Z4512,Z934,Z934⟩,⟨Z1503,Z5714,Z1503,Z1503⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6996 u92 92),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3471,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1071,Z4934,Z1071,Z1071⟩,⟨Z1616,(R Z6310 u92 92),Z1616,Z1616⟩,⟨(R u49 Z2526 49),(R Z7142 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z369,Z3644,Z369,Z369⟩,⟨(R Z1196 u88 88),(R (R Z5104 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1849,(R Z6577 u94 94),Z1849,Z1849⟩,⟨(R (R Z2783 u102 102) u120 120),Z7441,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z582 16),Z3881,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1342,Z5313,Z1342,Z1342⟩,⟨(R u56 (R u38 Z2061 38) 56),(R (R Z6819 u88 88) u92 92),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R Z2998 u126 126),Z7612,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨Z139,(R u62 (R u56 Z3279 56) 62),(R Z7768 u92 92),Z139⟩,⟨Z981,(R (R Z4751 u14 14) u78 78),Z981,Z981⟩,⟨(R u62 Z1528 62),Z5998,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2317 109),(R Z7018 u54 54),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z309,Z3517,Z309,Z309⟩,⟨Z1100,Z4992,Z1100,Z1100⟩,⟨Z1636,Z6382,Z1636,Z1636⟩,⟨(R u49 Z2586 49),Z7200,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3708,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u56 Z1217 56),(R (R Z5128 u14 14) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1876,Z6630,Z1876,Z1876⟩,⟨Z2833,(R Z7460 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4049 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1383,Z5353,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6846 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3063,(R (R Z7650 u88 88) u92 92),Z3063,Z3063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3105,(R Z7675 u88 88),(R u65 Z25 65)⟩,⟨(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R Z4149 u14 14) u78 78),(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨Z1418,Z5478,Z1418,Z1418⟩,⟨(R u43 Z2216 43),Z6898,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z180,Z3353,(R (R Z7792 u54 54) u94 94),Z180⟩,⟨Z1002,Z4813,Z1002,Z1002⟩,⟨Z1586,Z6118,Z1586,Z1586⟩,⟨(R u49 Z2491 49),Z7076,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z341,Z3575,Z341,Z341⟩,⟨Z1151,(R (R Z5064 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u38 Z1742 38),(R Z6466 u88 88),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2648,(R Z7263 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z500,Z3800,Z500,Z500⟩,⟨Z1301,(R (R Z5164 u14 14) u78 78),Z1301,Z1301⟩,⟨(R (R (R u38 Z1964 38) u46 46) u54 54),Z6729,(R (R (R u38 Z1964 38) u46 46) u54 54),(R (R (R u38 Z1964 38) u46 46) u54 54)⟩,⟨(R u56 (R Z2866 u54 54) 56),(R (R Z7508 u54 54) u88 88),(R u56 (R Z2866 u54 54) 56),(R u56 (R Z2866 u54 54) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u62 (R (R Z3182 u46 46) u54 54) 62),(R Z7704 u94 94),(R u1 Z43 1)⟩,⟨Z908,(R (R Z4188 u14 14) u78 78),Z908,Z908⟩,⟨Z1434,Z5635,Z1434,Z1434⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6959 u88 88),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R u1 Z200 1),Z3413,(R Z7829 u54 54),(R u1 Z200 1)⟩,⟨(R Z1039 u92 92),(R (R Z4907 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1604,Z6202,Z1604,Z1604⟩,⟨(R u113 Z2512 113),(R Z7116 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z357,Z3608,Z357,Z357⟩,⟨Z1173,(R (R Z5088 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u43 Z1793 43),(R Z6538 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2708 113),(R Z7419 u54 54),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3863,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1318,Z5247,Z1318,Z1318⟩,⟨Z2041,Z6787,Z2041,Z2041⟩,⟨Z2975,Z7565,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3261 u111 111),(R Z7748 u92 92),(R u1 Z91 1)⟩,⟨Z957,Z4556,Z957,Z957⟩,⟨Z1509,Z5815,Z1509,Z1509⟩,⟨(R u107 Z2278 107),(R Z7000 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u38 Z263 38),Z3489,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1082,Z4942,Z1082,Z1082⟩,⟨Z1620,Z6330,Z1620,Z1620⟩,⟨(R u113 Z2549 113),Z7155,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z380,Z3656,Z380,Z380⟩,⟨Z1204,(R (R Z5109 u14 14) u78 78),Z1204,Z1204⟩,⟨Z1858,(R (R Z6585 u54 54) u94 94),Z1858,Z1858⟩,⟨Z2787,(R Z7447 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z606,Z3885,Z606,Z606⟩,⟨(R (R Z1355 u92 92) u94 94),Z5324,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u112 Z2080 112),(R (R Z6825 u54 54) u88 88),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u43 Z3018 43),(R Z7629 u54 54),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z160,(R u112 Z3300 112),(R Z7775 u94 94),Z160⟩,⟨Z985,(R (R Z4755 u14 14) u78 78),Z985,Z985⟩,⟨(R u62 Z1537 62),Z6018,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u109 Z2325 109),Z7025,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z318,Z3524,Z318,Z318⟩,⟨Z1107,Z5009,Z1107,Z1107⟩,⟨(R u16 Z1642 16),(R Z6402 u88 88),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2602 113),(R Z7227 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3716,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1221 56),(R (R Z5135 u14 14) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1883,Z6654,Z1883,Z1883⟩,⟨(R Z2837 u120 120),Z7471,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z665 u78 78),Z4076,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1398,Z5367,Z1398,Z1398⟩,⟨(R Z2176 u46 46),(R Z6851 u94 94),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z3073,(R (R Z7654 u88 88) u94 94),Z3073,Z3073⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3078,(R (R Z7659 u88 88) u94 94),(R u1 Z5 1)⟩,⟨Z750,(R (R Z4130 u14 14) u78 78),Z750,Z750⟩,⟨Z1404,Z5381,Z1404,Z1404⟩,⟨Z2200,Z6858,Z2200,Z2200⟩⟩,⟨⟨Z165,Z3320,(R Z7780 u94 94),Z165⟩,⟨Z991,(R (R Z4761 u14 14) u78 78),Z991,Z991⟩,⟨Z1575,(R Z6054 u88 88),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7031 u54 54),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z325,Z3546,Z325,Z325⟩,⟨Z1131,Z5023,Z1131,Z1131⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z6422,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2613 113),(R Z7238 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z463,Z3735,Z463,Z463⟩,⟨Z1275,(R (R Z5142 u14 14) u78 78),Z1275,Z1275⟩,⟨Z1888,Z6678,Z1888,Z1888⟩,⟨(R u56 Z2849 56),Z7478,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z3121 45),(R (R Z7683 u54 54) u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4154 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1423,Z5521,Z1423,Z1423⟩,⟨(R u43 Z2225 43),(R Z6934 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z185,Z3372,Z7803,Z185⟩,⟨Z1007,Z4835,Z1007,Z1007⟩,⟨Z1591,Z6138,Z1591,Z1591⟩,⟨(R u49 Z2496 49),(R Z7091 u54 54),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z346,Z3583,Z346,Z346⟩,⟨Z1156,(R (R Z5073 u14 14) u78 78),Z1156,Z1156⟩,⟨Z1771,(R Z6486 u88 88),Z1771,Z1771⟩,⟨Z2668,(R Z7399 u88 88),Z2668,Z2668⟩⟩,⟨⟨(R Z508 u78 78),Z3829,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1307,(R (R Z5182 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2006,Z6742,Z2006,Z2006⟩,⟨(R u113 Z2928 113),(R Z7526 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3234,(R (R Z7734 u92 92) u94 94),(R u65 Z64 65)⟩,⟨Z924,Z4378,Z924,Z924⟩,⟨Z1466,Z5669,Z1466,Z1466⟩,⟨(R u43 Z2251 43),(R (R Z6973 u88 88) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3437,(R Z7843 u54 54),(R u65 Z225 65)⟩,⟨Z1062,(R (R Z4912 u14 14) u78 78),Z1062,Z1062⟩,⟨Z1609,Z6222,Z1609,Z1609⟩,⟨(R u113 Z2517 113),(R Z7129 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3619,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1189,(R (R Z5093 u14 14) u78 78),Z1189,Z1189⟩,⟨(R u107 Z1818 107),(R (R Z6554 u54 54) u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),(R Z7428 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3874,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1323,Z5267,Z1323,Z1323⟩,⟨(R Z2048 u111 111),(R Z6797 u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2988,(R (R Z7574 u54 54) u88 88),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u62 (R u56 Z3266 56) 62),(R Z7758 u92 92),(R u65 Z117 65)⟩,⟨Z967,Z4612,Z967,Z967⟩,⟨(R Z1516 u94 94),Z5962,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2309 45),(R Z7006 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3498,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1091,Z4967,Z1091,Z1091⟩,⟨Z1625,(R Z6354 u88 88),Z1625,Z1625⟩,⟨(R u113 Z2554 113),Z7170,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3677,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1209,(R (R Z5117 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1864,Z6602,Z1864,Z1864⟩,⟨(R u56 Z2796 56),(R Z7452 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z3980 u14 14) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1360,Z5339,Z1360,Z1360⟩,⟨Z2102,(R (R Z6839 u92 92) u94 94),Z2102,Z2102⟩,⟨(R u107 Z3037 107),(R (R (R Z7643 u88 88) u92 92) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3095,(R Z7667 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4136 u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1410 u92 92),Z5416,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2204,Z6871,Z2204,Z2204⟩⟩,⟨⟨Z173,Z3324,(R Z7785 u94 94),Z173⟩,⟨Z995,Z4768,Z995,Z995⟩,⟨Z1579,Z6074,Z1579,Z1579⟩,⟨(R u112 Z2478 112),Z7035,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z331,Z3555,Z331,Z331⟩,⟨(R Z1144 u88 88),(R (R Z5057 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),Z6438,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨Z2626,(R (R Z7248 u92 92) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z483,Z3763,Z483,Z483⟩,⟨Z1281,(R (R Z5150 u14 14) u78 78),Z1281,Z1281⟩,⟨(R u45 (R u38 Z1898 38) 45),Z6710,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u56 Z2859 56),Z7486,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3150 109),(R (R Z7693 u54 54) u92 92),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4166 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1427,Z5576,Z1427,Z1427⟩,⟨(R u107 Z2230 107),Z6943,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z189,Z3378,Z7817,Z189⟩,⟨Z1018,Z4859,Z1018,Z1018⟩,⟨Z1596,Z6174,Z1596,Z1596⟩,⟨(R u49 Z2505 49),(R (R Z7108 u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z350,Z3596,Z350,Z350⟩,⟨Z1160,(R (R Z5077 u14 14) u78 78),Z1160,Z1160⟩,⟨(R Z1779 u102 102),Z6502,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2675 u120 120),Z7406,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨Z1311,Z5198,Z1311,Z1311⟩,⟨Z2020,Z6758,Z2020,Z2020⟩,⟨(R u62 Z2952 62),(R Z7533 u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3238,(R (R Z7738 u92 92) u94 94),(R u65 Z68 65)⟩,⟨Z931,Z4418,Z931,Z931⟩,⟨Z1477,Z5706,Z1477,Z1477⟩,⟨(R u107 Z2271 107),(R Z6979 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3464,(R Z7850 u54 54),(R u65 Z232 65)⟩,⟨Z1067,(R (R Z4920 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1613,Z6298,Z1613,Z1613⟩,⟨(R u113 Z2521 113),(R Z7138 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z366,Z3635,Z366,Z366⟩,⟨Z1193,(R (R Z5101 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1833,(R Z6569 u94 94),Z1833,Z1833⟩,⟨Z2731,(R Z7433 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z576 16),Z3878,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1327,Z5276,Z1327,Z1327⟩,⟨(R u56 Z2055 56),(R Z6808 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2995 u126 126),(R Z7600 u94 94),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u56 Z3273 56),(R (R Z7763 u54 54) u92 92),(R u65 Z127 65)⟩,⟨Z971,(R (R Z4733 u14 14) u78 78),Z971,Z971⟩,⟨Z1521,Z5986,Z1521,Z1521⟩,⟨(R u109 Z2314 109),Z7014,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3505,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1096,Z4979,Z1096,Z1096⟩,⟨Z1630,Z6370,Z1630,Z1630⟩,⟨(R u113 Z2558 113),Z7191,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3684,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u56 Z1214 56),(R (R Z5124 u14 14) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1873,(R Z6614 u54 54),Z1873,Z1873⟩,⟨Z2828,(R (R Z7457 u54 54) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u45 Z637 45),Z4016,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1371,Z5349,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6843 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R (R Z7647 u88 88) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3102 u92 92),(R Z7672 u88 88),(R u65 Z22 65)⟩,⟨(R u16 Z783 16),(R (R Z4144 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1415,Z5453,Z1415,Z1415⟩,⟨(R u43 Z2212 43),(R Z6889 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z177,Z3337,(R Z7789 u94 94),Z177⟩,⟨Z999,Z4788,Z999,Z999⟩,⟨Z1583,Z6102,Z1583,Z1583⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z7047,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z335,Z3569,Z335,Z335⟩,⟨Z1148,(R (R Z5061 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6454 u88 88) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2645 56),(R Z7258 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z489,Z3773,Z489,Z489⟩,⟨Z1287,(R (R Z5158 u14 14) u78 78),Z1287,Z1287⟩,⟨(R Z1939 u102 102),(R Z6722 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 (R Z2863 u54 54) 56),(R (R Z7503 u88 88) u94 94),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u62 Z3171 62),(R Z7699 u94 94),(R u1 Z40 1)⟩,⟨Z905,(R (R Z4185 u14 14) u78 78),Z905,Z905⟩,⟨Z1431,Z5611,Z1431,Z1431⟩,⟨(R u107 Z2238 107),Z6952,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z193,Z3386,Z7826,Z193⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4904 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1601,Z6190,Z1601,Z1601⟩,⟨(R u113 Z2509 113),(R Z7112 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z354,Z3602,Z354,Z354⟩,⟨Z1167,(R (R Z5082 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1784,Z6522,Z1784,Z1784⟩,⟨(R Z2680 u120 120),(R Z7414 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u43 Z532 43),Z3860,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1315,Z5210,Z1315,Z1315⟩,⟨Z2032,(R Z6781 u88 88),Z2032,Z2032⟩,⟨(R u62 Z2963 62),(R Z7557 u54 54),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨Z87,Z3255,(R Z7743 u92 92),Z87⟩,⟨Z936,Z4515,Z936,Z936⟩,⟨Z1504,Z5716,Z1504,Z1504⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z6997 u54 54) u92 92),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z244,Z3472,Z244,Z244⟩,⟨Z1072,Z4938,Z1072,Z1072⟩,⟨Z1617,(R Z6314 u94 94),Z1617,Z1617⟩,⟨(R u49 Z2530 49),(R Z7143 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3652,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1197 u88 88),(R (R Z5105 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1850,(R Z6578 u94 94),Z1850,Z1850⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7442,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z584 16),Z3882,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1343,Z5316,Z1343,Z1343⟩,⟨(R u38 Z2062 38),(R (R Z6820 u88 88) u94 94),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2999,(R Z7619 u54 54),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,(R u56 Z3282 56),(R Z7770 u94 94),Z141⟩,⟨Z982,(R (R Z4752 u14 14) u78 78),Z982,Z982⟩,⟨Z1530,Z6006,Z1530,Z1530⟩,⟨(R u109 Z2322 109),Z7020,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z310,Z3519,Z310,Z310⟩,⟨Z1101,Z4999,Z1101,Z1101⟩,⟨(R u16 Z1637 16),(R Z6386 u54 54),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2587 49),Z7201,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3710,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1218,(R (R Z5129 u14 14) u78 78),Z1218,Z1218⟩,⟨Z1879,Z6634,Z1879,Z1879⟩,⟨(R Z2834 u120 120),Z7462,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4050 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1384,Z5360,Z1384,Z1384⟩,⟨Z2155,(R Z6847 u92 92),Z2155,Z2155⟩,⟨Z3065,(R (R Z7651 u88 88) u92 92),Z3065,Z3065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u62 (R u45 Z3108 45) 62),(R Z7676 u88 88),(R u65 Z26 65)⟩,⟨(R (R u16 Z802 16) u48 48),(R (R Z4150 u14 14) u78 78),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1419,Z5496,Z1419,Z1419⟩,⟨(R u43 Z2217 43),Z6900,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z181,Z3355,(R (R Z7793 u54 54) u94 94),Z181⟩,⟨Z1003,Z4814,Z1003,Z1003⟩,⟨Z1587,(R Z6122 u88 88),Z1587,Z1587⟩,⟨(R u49 Z2492 49),Z7079,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z342,Z3578,Z342,Z342⟩,⟨Z1152,(R (R Z5066 u14 14) u78 78),Z1152,Z1152⟩,⟨(R u38 Z1743 38),(R Z6470 u88 88),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨Z2652,(R Z7264 u94 94),Z2652,Z2652⟩⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨Z1302,(R (R Z5172 u14 14) u78 78),Z1302,Z1302⟩,⟨(R (R u38 Z1965 38) u46 46),Z6730,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,⟨Z2893,(R Z7511 u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u62 (R (R Z3183 u46 46) u54 54) 62),Z7721,(R u1 Z44 1)⟩,⟨Z920,Z4244,Z920,Z920⟩,⟨Z1435,Z5637,Z1435,Z1435⟩,⟨(R u43 Z2244 43),(R Z6962 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3415,(R Z7833 u54 54),(R u1 Z201 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4908 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1605,Z6206,Z1605,Z1605⟩,⟨(R u113 Z2513 113),(R Z7119 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3613,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1185,(R (R Z5089 u14 14) u78 78),Z1185,Z1185⟩,⟨(R u43 Z1801 43),(R Z6542 u92 92),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2712 113),Z7420,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3864,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1319,Z5248,Z1319,Z1319⟩,⟨(R Z2043 u111 111),Z6788,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2976,(R (R Z7568 u88 88) u92 92),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3262 u111 111),(R Z7753 u92 92),(R u1 Z100 1)⟩,⟨Z958,Z4568,Z958,Z958⟩,⟨Z1510,Z5851,Z1510,Z1510⟩,⟨(R u45 Z2304 45),(R Z7001 u94 94),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3491,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1083,Z4946,Z1083,Z1083⟩,⟨Z1621,(R Z6334 u54 54),Z1621,Z1621⟩,⟨(R u113 Z2550 113),Z7161,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z383,Z3658,Z383,Z383⟩,⟨(R u56 Z1205 56),(R (R Z5112 u14 14) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1859,(R (R Z6586 u54 54) u94 94),Z1859,Z1859⟩,⟨(R u56 Z2790 56),(R Z7448 u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3886,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5328,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2082,(R Z6827 u88 88),Z2082,Z2082⟩,⟨(R u107 Z3028 107),(R (R Z7633 u88 88) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z161,(R u112 Z3309 112),(R Z7776 u94 94),Z161⟩,⟨Z986,(R (R Z4756 u14 14) u78 78),Z986,Z986⟩,⟨(R Z1540 u14 14),Z6022,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2326 109),Z7026,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z320,Z3525,Z320,Z320⟩,⟨Z1109,Z5012,Z1109,Z1109⟩,⟨Z1643,Z6406,Z1643,Z1643⟩,⟨(R u113 Z2603 113),(R (R Z7228 u88 88) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3718,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1222,(R (R Z5137 u14 14) u78 78),Z1222,Z1222⟩,⟨Z1884,(R Z6658 u54 54),Z1884,Z1884⟩,⟨(R Z2838 u120 120),Z7474,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z724,Z4088,Z724,Z724⟩,⟨Z1399,Z5370,Z1399,Z1399⟩,⟨(R Z2177 u46 46),(R (R Z6852 u54 54) u94 94),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3074,(R (R Z7655 u88 88) u94 94),Z3074,Z3074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3079,(R Z7660 u88 88),(R u1 Z8 1)⟩,⟨Z764,(R (R Z4131 u14 14) u78 78),Z764,Z764⟩,⟨(R Z1407 u92 92),Z5383,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2201,Z6863,Z2201,Z2201⟩⟩,⟨⟨Z166,Z3321,(R Z7782 u94 94),Z166⟩,⟨Z992,(R (R Z4762 u14 14) u78 78),Z992,Z992⟩,⟨Z1576,Z6058,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7032 u54 54),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z328,Z3547,Z328,Z328⟩,⟨Z1140,Z5028,Z1140,Z1140⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z6426,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2614 113),(R Z7239 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z474,Z3737,Z474,Z474⟩,⟨Z1276,(R (R Z5145 u14 14) u78 78),Z1276,Z1276⟩,⟨Z1889,Z6682,Z1889,Z1889⟩,⟨(R u56 Z2850 56),(R Z7479 u54 54),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3143 109),(R (R Z7684 u54 54) u88 88),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4155 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1424,Z5525,Z1424,Z1424⟩,⟨(R u107 Z2226 107),(R Z6937 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z186,Z3373,(R Z7804 u54 54),Z186⟩,⟨Z1008,Z4838,Z1008,Z1008⟩,⟨Z1592,Z6150,Z1592,Z1592⟩,⟨(R u49 Z2497 49),(R Z7095 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z347,Z3585,Z347,Z347⟩,⟨Z1157,(R (R Z5074 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1772,(R Z6490 u88 88),Z1772,Z1772⟩,⟨Z2669,(R Z7401 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z509,Z3830,Z509,Z509⟩,⟨Z1308,(R (R Z5191 u14 14) u78 78),Z1308,Z1308⟩,⟨Z2012,(R Z6752 u88 88),Z2012,Z2012⟩,⟨(R u113 Z2937 113),(R (R Z7527 u54 54) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3235,(R (R Z7735 u92 92) u94 94),(R u65 Z65 65)⟩,⟨Z926,Z4384,Z926,Z926⟩,⟨Z1467,Z5671,Z1467,Z1467⟩,⟨(R u43 Z2252 43),(R Z6975 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3460,(R Z7844 u54 54),(R u65 Z226 65)⟩,⟨Z1063,(R (R Z4914 u14 14) u78 78),Z1063,Z1063⟩,⟨Z1610,Z6226,Z1610,Z1610⟩,⟨(R u113 Z2518 113),(R Z7130 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z363,Z3620,Z363,Z363⟩,⟨Z1190,(R (R Z5095 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u107 Z1819 107),(R Z6558 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),(R Z7429 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3875,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1324,Z5268,Z1324,Z1324⟩,⟨Z2049,Z6800,Z2049,Z2049⟩,⟨Z2992,(R Z7575 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u62 Z3268 62),(R (R Z7759 u54 54) u92 92),(R u65 Z118 65)⟩,⟨Z968,Z4620,Z968,Z968⟩,⟨(R Z1517 u94 94),Z5974,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7008 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z296 u102 102),Z3500,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1093,Z4969,Z1093,Z1093⟩,⟨Z1626,Z6358,Z1626,Z1626⟩,⟨(R u113 Z2555 113),Z7172,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3680,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u56 Z1210 56),(R (R Z5118 u14 14) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1867,Z6606,Z1867,Z1867⟩,⟨(R u56 Z2797 56),(R Z7454 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3996,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1361,Z5343,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6840 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),(R (R Z7644 u88 88) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3099,(R Z7668 u88 88),(R u65 Z19 65)⟩,⟨(R (R Z775 u80 80) u111 111),(R (R Z4138 u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1411 u92 92),Z5418,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2205,Z6872,Z2205,Z2205⟩⟩,⟨⟨Z174,Z3325,(R Z7786 u94 94),Z174⟩,⟨Z996,Z4781,Z996,Z996⟩,⟨Z1580,Z6082,Z1580,Z1580⟩,⟨(R u112 (R Z2482 u111 111) 112),Z7036,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z332,Z3557,Z332,Z332⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5058 u14 14) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6442,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2628,(R (R Z7253 u54 54) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R Z484 u14 14),Z3765,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1283,(R (R Z5151 u14 14) u78 78),Z1283,Z1283⟩,⟨(R u45 (R u38 Z1899 38) 45),Z6713,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u56 Z2860 56),Z7488,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3151 109),(R Z7695 u92 92),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4168 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1428,Z5585,Z1428,Z1428⟩,⟨(R u107 Z2232 107),(R Z6949 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z190,Z3380,Z7818,Z190⟩,⟨Z1019,Z4865,Z1019,Z1019⟩,⟨Z1597,Z6178,Z1597,Z1597⟩,⟨(R u113 Z2506 113),(R (R Z7109 u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z351,Z3598,Z351,Z351⟩,⟨Z1161,(R (R Z5078 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z1780 u102 102),Z6510,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2676 u120 120),Z7408,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3854,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1312,Z5199,Z1312,Z1312⟩,⟨Z2021,(R Z6760 u54 54),Z2021,Z2021⟩,⟨(R u62 Z2958 62),(R Z7534 u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3241,(R (R Z7739 u92 92) u94 94),(R u65 Z69 65)⟩,⟨Z932,Z4420,Z932,Z932⟩,⟨Z1489,Z5710,Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R Z6980 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R Z7851 u54 54),(R u65 Z233 65)⟩,⟨Z1068,Z4921,Z1068,Z1068⟩,⟨Z1614,(R Z6302 u88 88),Z1614,Z1614⟩,⟨Z2522,(R Z7139 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u16 Z367 16),Z3637,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1194,(R (R Z5102 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1837,(R Z6570 u94 94),Z1837,Z1837⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7434 u92 92),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z577 16),Z3879,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1330,Z5282,Z1330,Z1330⟩,⟨Z2056,(R Z6809 u94 94),Z2056,Z2056⟩,⟨Z2996,(R (R Z7601 u54 54) u94 94),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u62 (R u56 Z3275 56) 62),(R (R Z7764 u54 54) u92 92),(R u65 Z128 65)⟩,⟨Z979,Z4735,Z979,Z979⟩,⟨(R u62 Z1523 62),(R Z5990 u92 92),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2315 109),Z7015,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z300,Z3506,Z300,Z300⟩,⟨Z1097,Z4981,Z1097,Z1097⟩,⟨(R u16 Z1631 16),Z6374,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2575,(R Z7192 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z406,Z3686,Z406,Z406⟩,⟨Z1215,(R (R Z5126 u14 14) u78 78),Z1215,Z1215⟩,⟨Z1874,Z6618,Z1874,Z1874⟩,⟨Z2830,(R Z7458 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u45 Z638 45),Z4040,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1381,Z5351,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6844 u54 54) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3047,(R (R (R Z7648 u54 54) u88 88) u92 92),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3103 u92 92),(R Z7673 u88 88),(R u65 Z23 65)⟩,⟨(R u16 Z785 16),(R (R Z4146 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1416,Z5457,Z1416,Z1416⟩,⟨(R u43 Z2213 43),(R Z6892 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z178,Z3351,(R Z7790 u94 94),Z178⟩,⟨Z1000,Z4789,Z1000,Z1000⟩,⟨Z1584,Z6110,Z1584,Z1584⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z7051,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z336,Z3572,Z336,Z336⟩,⟨Z1149,(R (R Z5062 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6457 u88 88) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2646 56),(R Z7259 u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z495,Z3774,Z495,Z495⟩,⟨Z1292,(R (R Z5159 u14 14) u78 78),Z1292,Z1292⟩,⟨(R u38 Z1950 38),Z6725,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u56 (R Z2864 u54 54) 56),(R Z7506 u88 88),(R u56 (R Z2864 u54 54) 56),(R u56 (R Z2864 u54 54) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u62 (R (R Z3179 u46 46) u54 54) 62),(R (R Z7701 u54 54) u94 94),(R u1 Z41 1)⟩,⟨Z906,(R (R Z4186 u14 14) u78 78),Z906,Z906⟩,⟨Z1432,Z5614,Z1432,Z1432⟩,⟨(R u107 Z2239 107),Z6953,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z194,Z3388,(R Z7827 u54 54),Z194⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4905 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1602,(R Z6194 u92 92),Z1602,Z1602⟩,⟨(R u113 Z2510 113),(R (R Z7114 u54 54) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3603,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1170,(R (R Z5085 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u43 Z1789 43),Z6526,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,Z7417,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z542 107),Z3861,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1316,Z5225,Z1316,Z1316⟩,⟨Z2035,(R Z6783 u92 92),Z2035,Z2035⟩,⟨(R u62 Z2965 62),(R Z7561 u54 54),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨Z88,(R Z3258 u111 111),(R (R Z7744 u54 54) u92 92),Z88⟩,⟨Z941,Z4516,Z941,Z941⟩,⟨Z1506,Z5755,Z1506,Z1506⟩,⟨(R u107 Z2276 107),(R Z6998 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z247,Z3473,Z247,Z247⟩,⟨Z1076,Z4940,Z1076,Z1076⟩,⟨Z1618,Z6318,Z1618,Z1618⟩,⟨(R u49 Z2531 49),Z7149,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z372,Z3653,Z372,Z372⟩,⟨(R Z1198 u88 88),(R (R Z5106 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1853,(R Z6581 u94 94),Z1853,Z1853⟩,⟨(R (R Z2785 u102 102) u126 126),Z7443,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z589,Z3883,Z589,Z589⟩,⟨Z1353,Z5317,Z1353,Z1353⟩,⟨(R u56 (R u38 Z2065 38) 56),(R Z6823 u88 88),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨(R u43 Z3005 43),(R Z7627 u54 54),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z158,(R u112 Z3296 112),(R (R Z7772 u54 54) u94 94),Z158⟩,⟨Z983,(R (R Z4753 u14 14) u78 78),Z983,Z983⟩,⟨(R u62 Z1532 62),Z6010,(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u109 Z2323 109),Z7021,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z314,Z3521,Z314,Z314⟩,⟨Z1103,Z5001,Z1103,Z1103⟩,⟨(R u16 Z1639 16),Z6390,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2588 49),(R Z7215 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3712,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1219 56),(R (R Z5131 u14 14) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1880,(R Z6638 u54 54),Z1880,Z1880⟩,⟨(R Z2835 u120 120),Z7465,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4051 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1385,Z5362,Z1385,Z1385⟩,⟨Z2169,(R Z6849 u94 94),Z2169,Z2169⟩,⟨Z3067,(R (R Z7652 u88 88) u94 94),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u62 (R u45 Z3111 45) 62),(R (R Z7678 u54 54) u88 88),(R u65 Z27 65)⟩,⟨(R (R u16 (R Z803 u14 14) 16) u48 48),(R (R Z4151 u14 14) u78 78),(R (R u16 (R Z803 u14 14) 16) u48 48),(R (R u16 (R Z803 u14 14) 16) u48 48)⟩,⟨Z1420,Z5509,Z1420,Z1420⟩,⟨(R u43 Z2222 43),(R Z6908 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z182,Z3357,(R Z7796 u94 94),Z182⟩,⟨Z1004,Z4815,Z1004,Z1004⟩,⟨Z1588,Z6126,Z1588,Z1588⟩,⟨(R u49 Z2493 49),(R Z7083 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z343,Z3579,Z343,Z343⟩,⟨Z1153,(R (R Z5067 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u38 Z1748 38),(R Z6474 u88 88),(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨Z2662,Z7281,Z2662,Z2662⟩⟩,⟨⟨Z505,Z3826,Z505,Z505⟩,⟨Z1304,(R (R Z5175 u14 14) u78 78),Z1304,Z1304⟩,⟨(R (R (R u38 Z1967 38) u46 46) u54 54),(R Z6736 u88 88),(R (R (R u38 Z1967 38) u46 46) u54 54),(R (R (R u38 Z1967 38) u46 46) u54 54)⟩,⟨(R u49 Z2902 49),(R Z7512 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 (R (R Z3184 u46 46) u54 54) 62),Z7725,(R u1 Z45 1)⟩,⟨Z921,Z4258,Z921,Z921⟩,⟨Z1436,Z5651,Z1436,Z1436⟩,⟨(R u43 Z2245 43),(R Z6967 u54 54),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3417,Z7836,(R u1 Z206 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4909 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1606,Z6210,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z7120,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z359,Z3614,Z359,Z359⟩,⟨Z1186,(R (R Z5090 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u43 Z1802 43),(R Z6546 u92 92),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2713 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3866,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1320,Z5255,Z1320,Z1320⟩,⟨(R Z2044 u111 111),Z6792,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2982,(R (R Z7569 u88 88) u94 94),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3263 u111 111),(R (R Z7755 u54 54) u92 92),(R u1 Z104 1)⟩,⟨Z959,Z4580,Z959,Z959⟩,⟨(R Z1513 u94 94),(R Z5907 u88 88),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2306 45),(R Z7002 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z276,Z3493,Z276,Z276⟩,⟨Z1088,Z4949,Z1088,Z1088⟩,⟨Z1622,Z6338,Z1622,Z1622⟩,⟨(R u113 Z2551 113),(R Z7163 u54 54),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z386,Z3671,Z386,Z386⟩,⟨Z1206,(R (R Z5114 u14 14) u78 78),Z1206,Z1206⟩,⟨Z1861,(R Z6590 u94 94),Z1861,Z1861⟩,⟨(R u56 Z2793 56),(R (R Z7449 u54 54) u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z3977 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1357 u92 92),Z5329,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u112 Z2084 112),(R Z6828 u88 88),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u107 Z3031 107),(R (R Z7634 u88 88) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z3312 u120 120) u126 126),(R Z7777 u94 94),Z162⟩,⟨Z988,(R (R Z4757 u14 14) u78 78),Z988,Z988⟩,⟨Z1572,Z6034,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z7027 u54 54),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z321,Z3536,Z321,Z321⟩,⟨Z1112,Z5014,Z1112,Z1112⟩,⟨(R u16 Z1645 16),(R Z6410 u92 92),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2604 113),(R (R Z7229 u88 88) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3719,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1254,(R (R Z5138 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1885,Z6662,Z1885,Z1885⟩,⟨Z2839,(R Z7475 u54 54),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4122 u14 14) u78 78),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1400,Z5373,Z1400,Z1400⟩,⟨(R Z2178 u46 46),(R Z6853 u94 94),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3075,(R (R (R Z7656 u54 54) u88 88) u94 94),Z3075,Z3075⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3083,(R Z7661 u88 88),(R u1 Z9 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z4132 u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1408 u92 92),Z5389,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2202,Z6869,Z2202,Z2202⟩⟩,⟨⟨Z167,Z3322,(R (R Z7783 u54 54) u94 94),Z167⟩,⟨Z993,(R (R Z4765 u14 14) u78 78),Z993,Z993⟩,⟨Z1577,(R Z6062 u92 92),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7033 u54 54),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z329,Z3550,Z329,Z329⟩,⟨(R (R Z1142 u88 88) u94 94),Z5041,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),Z6430,(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2616 113),Z7246,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z475,Z3739,Z475,Z475⟩,⟨Z1278,(R (R Z5147 u14 14) u78 78),Z1278,Z1278⟩,⟨Z1890,(R Z6690 u54 54),Z1890,Z1890⟩,⟨(R u56 Z2857 56),Z7482,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3145 109),(R (R Z7688 u92 92) u94 94),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4156 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1425,Z5531,Z1425,Z1425⟩,⟨(R u107 Z2228 107),Z6940,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z187,Z3375,Z7806,Z187⟩,⟨Z1009,Z4846,Z1009,Z1009⟩,⟨Z1593,(R Z6154 u54 54),Z1593,Z1593⟩,⟨(R u49 Z2499 49),(R Z7098 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z348,Z3589,Z348,Z348⟩,⟨Z1158,(R (R Z5075 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1773,(R Z6494 u92 92),Z1773,Z1773⟩,⟨Z2670,(R Z7402 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z510 u78 78),Z3831,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1309,Z5194,Z1309,Z1309⟩,⟨Z2017,(R Z6754 u92 92),Z2017,Z2017⟩,⟨Z2942,(R Z7528 u92 92),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3236,(R (R Z7736 u92 92) u94 94),(R u65 Z66 65)⟩,⟨Z927,Z4386,Z927,Z927⟩,⟨Z1468,Z5673,Z1468,Z1468⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6976 u88 88),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3462,(R Z7845 u54 54),(R u65 Z227 65)⟩,⟨Z1064,(R (R Z4915 u14 14) u78 78),Z1064,Z1064⟩,⟨Z1611,Z6230,Z1611,Z1611⟩,⟨(R u113 Z2519 113),(R Z7132 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3632,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1191,(R (R Z5096 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u107 Z1827 107),(R Z6562 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2725 113),(R (R Z7430 u54 54) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z559,Z3876,Z559,Z559⟩,⟨Z1325,Z5270,Z1325,Z1325⟩,⟨(R u38 Z2050 38),Z6801,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R Z2993 u126 126),(R Z7591 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u56 Z3269 56),(R Z7761 u92 92),(R u65 Z125 65)⟩,⟨Z969,Z4684,Z969,Z969⟩,⟨Z1518,Z5978,Z1518,Z1518⟩,⟨(R u45 Z2311 45),Z7009,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3501,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1094,Z4972,Z1094,Z1094⟩,⟨Z1627,(R Z6362 u92 92),Z1627,Z1627⟩,⟨(R u113 Z2556 113),Z7189,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3682,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u56 Z1211 56),(R (R Z5120 u14 14) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1869,Z6609,Z1869,Z1869⟩,⟨Z2807,(R Z7455 u94 94),Z2807,Z2807⟩⟩,⟨⟨Z618,Z4008,Z618,Z618⟩,⟨Z1362,Z5345,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6841 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3042 107),(R (R Z7645 u88 88) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3100 u92 92),(R (R Z7669 u54 54) u88 88),(R u65 Z20 65)⟩,⟨(R Z776 u111 111),(R (R Z4140 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1412,Z5433,Z1412,Z1412⟩,⟨Z2206,Z6873,Z2206,Z2206⟩⟩,⟨⟨Z175,Z3327,(R (R Z7787 u54 54) u94 94),Z175⟩,⟨Z997,Z4785,Z997,Z997⟩,⟨Z1581,(R Z6086 u54 54),Z1581,Z1581⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R Z7041 u88 88),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z333,Z3559,Z333,Z333⟩,⟨(R Z1146 u94 94),(R (R Z5059 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6446,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u56 Z2639 56),(R Z7255 u92 92),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R Z485 u14 14),Z3769,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1284,(R (R Z5154 u14 14) u78 78),Z1284,Z1284⟩,⟨(R u109 Z1930 109),(R Z6719 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 (R Z2861 u54 54) 56),(R Z7492 u94 94),(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3153 u126 126),(R Z7696 u92 92),(R u1 Z38 1)⟩,⟨Z883,(R (R Z4178 u14 14) u78 78),Z883,Z883⟩,⟨Z1429,Z5608,Z1429,Z1429⟩,⟨(R u107 Z2233 107),(R Z6950 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z191,Z3382,(R Z7819 u54 54),Z191⟩,⟨Z1025,Z4869,Z1025,Z1025⟩,⟨Z1599,Z6182,Z1599,Z1599⟩,⟨(R u113 Z2507 113),(R Z7110 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z352,Z3599,Z352,Z352⟩,⟨Z1163,(R (R Z5079 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1781,Z6514,Z1781,Z1781⟩,⟨(R Z2677 u120 120),Z7410,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3858,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1313,Z5205,Z1313,Z1313⟩,⟨Z2028,Z6779,Z2028,Z2028⟩,⟨(R u62 Z2959 62),(R (R Z7535 u54 54) u94 94),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3242,(R (R Z7740 u92 92) u94 94),(R u65 Z70 65)⟩,⟨Z933,Z4480,Z933,Z933⟩,⟨Z1490,Z5711,Z1490,Z1490⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6993 u92 92),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3469,Z7852,(R u65 Z237 65)⟩,⟨Z1070,Z4927,Z1070,Z1070⟩,⟨Z1615,Z6306,Z1615,Z1615⟩,⟨(R u49 Z2524 49),(R (R Z7141 u54 54) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3641,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1195 u88 88),(R (R Z5103 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1843,(R Z6574 u94 94),Z1843,Z1843⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7435 u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨(R u56 Z2059 56),Z6812,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2997 u126 126),(R Z7602 u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u62 Z3277 62),(R Z7767 u92 92),(R u65 Z130 65)⟩,⟨Z980,Z4741,Z980,Z980⟩,⟨(R u62 Z1526 62),(R Z5994 u94 94),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u109 Z2316 109),Z7016,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z308,Z3512,Z308,Z308⟩,⟨Z1098,Z4991,Z1098,Z1098⟩,⟨(R u16 Z1633 16),Z6378,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2579 49),(R Z7193 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3707,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1216 56),(R (R Z5127 u14 14) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1875,Z6622,Z1875,Z1875⟩,⟨Z2831,(R Z7459 u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u109 Z657 109),Z4048,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1382,Z5352,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6845 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3052,(R (R Z7649 u88 88) u92 92),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3104 u92 92),(R (R Z7674 u54 54) u88 88),(R u65 Z24 65)⟩,⟨(R u16 Z794 16),(R (R Z4148 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1417,Z5463,Z1417,Z1417⟩,⟨(R u43 Z2214 43),Z6895,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z179,Z3352,(R (R Z7791 u54 54) u94 94),Z179⟩,⟨Z1001,Z4798,Z1001,Z1001⟩,⟨Z1585,Z6114,Z1585,Z1585⟩,⟨(R u49 Z2490 49),Z7068,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z340,Z3574,Z340,Z340⟩,⟨Z1150,(R (R Z5063 u14 14) u78 78),Z1150,Z1150⟩,⟨Z1731,(R (R Z6458 u88 88) u94 94),Z1731,Z1731⟩,⟨(R u56 Z2647 56),(R (R Z7261 u54 54) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z499,Z3795,Z499,Z499⟩,⟨Z1293,(R (R Z5162 u14 14) u78 78),Z1293,Z1293⟩,⟨(R u38 Z1956 38),(R Z6727 u54 54),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2865 56),(R Z7507 u88 88),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u62 (R Z3181 u46 46) 62),(R Z7703 u94 94),(R u1 Z42 1)⟩,⟨Z907,(R (R Z4187 u14 14) u78 78),Z907,Z907⟩,⟨Z1433,Z5624,Z1433,Z1433⟩,⟨(R u107 Z2240 107),Z6958,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3412,(R Z7828 u54 54),(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),(R (R Z4906 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1603,(R Z6198 u94 94),Z1603,Z1603⟩,⟨(R u113 Z2511 113),(R Z7115 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z356,Z3606,Z356,Z356⟩,⟨Z1172,(R (R Z5087 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u43 Z1792 43),(R (R Z6534 u92 92) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2694 49),Z7418,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3862,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1317,Z5232,Z1317,Z1317⟩,⟨Z2038,(R Z6784 u94 94),Z2038,Z2038⟩,⟨Z2970,(R Z7563 u54 54),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3260 u111 111),(R Z7746 u92 92),(R u1 Z89 1)⟩,⟨Z953,Z4552,Z953,Z953⟩,⟨Z1507,Z5776,Z1507,Z1507⟩,⟨(R u107 Z2277 107),(R Z6999 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u38 Z257 38),Z3488,(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1077,Z4941,Z1077,Z1077⟩,⟨Z1619,Z6326,Z1619,Z1619⟩,⟨(R u49 Z2532 49),Z7152,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3654,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1199 u88 88),(R (R Z5108 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1856,(R Z6582 u94 94),Z1856,Z1856⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7444 u92 92) u94 94),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z593,Z3884,Z593,Z593⟩,⟨(R (R Z1354 u92 92) u94 94),Z5321,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u56 Z2068 56),(R Z6824 u88 88),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u43 Z3009 43),(R Z7628 u54 54),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z159,Z3297,(R Z7774 u94 94),Z159⟩,⟨Z984,(R (R Z4754 u14 14) u78 78),Z984,Z984⟩,⟨(R u62 Z1534 62),(R Z6014 u54 54),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2324 109),(R Z7023 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z315,Z3522,Z315,Z315⟩,⟨Z1106,Z5002,Z1106,Z1106⟩,⟨(R u16 Z1641 16),Z6394,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2591 49),(R Z7218 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3713,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1220 56),(R (R Z5132 u14 14) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1882,Z6646,Z1882,Z1882⟩,⟨(R Z2836 u120 120),Z7468,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4052 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1397,Z5363,Z1397,Z1397⟩,⟨Z2175,(R Z6850 u94 94),Z2175,Z2175⟩,⟨Z3070,(R (R Z7653 u88 88) u94 94),Z3070,Z3070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u62 (R u45 Z3113 45) 62),(R Z7681 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4152 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1421,Z5510,Z1421,Z1421⟩,⟨(R u43 Z2223 43),(R Z6913 u54 54),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z183,Z3359,Z7797,Z183⟩,⟨Z1005,Z4816,Z1005,Z1005⟩,⟨Z1589,(R Z6130 u92 92),Z1589,Z1589⟩,⟨(R u49 Z2494 49),(R Z7086 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z344,Z3581,Z344,Z344⟩,⟨Z1154,(R (R Z5070 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u38 Z1749 38),(R (R Z6478 u54 54) u88 88),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨Z2663,Z7285,Z2663,Z2663⟩⟩,⟨⟨(R Z506 u78 78),Z3827,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1305,(R (R Z5177 u14 14) u78 78),Z1305,Z1305⟩,⟨(R (R (R u38 Z1969 38) u46 46) u54 54),(R Z6738 u92 92),(R (R (R u38 Z1969 38) u46 46) u54 54),(R (R (R u38 Z1969 38) u46 46) u54 54)⟩,⟨(R u113 Z2921 113),(R (R Z7522 u92 92) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3211,Z7732,(R u65 Z62 65)⟩,⟨Z922,Z4260,Z922,Z922⟩,⟨Z1438,Z5653,Z1438,Z1438⟩,⟨(R u43 Z2246 43),(R Z6971 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z218,Z3432,(R Z7837 u54 54),Z218⟩,⟨Z1042,(R (R Z4910 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1607,Z6214,Z1607,Z1607⟩,⟨(R u113 Z2515 113),Z7122,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z360,Z3615,Z360,Z360⟩,⟨Z1187,(R (R Z5091 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1807,(R Z6550 u92 92),Z1807,Z1807⟩,⟨(R u113 Z2714 113),(R (R Z7425 u88 88) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3868,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1321,Z5257,Z1321,Z1321⟩,⟨(R Z2046 u111 111),(R Z6794 u88 88),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2986,(R Z7572 u88 88),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3264,(R Z7756 u92 92),(R u65 Z115 65)⟩,⟨Z960,Z4588,Z960,Z960⟩,⟨(R Z1514 u94 94),Z5954,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2307 45),(R Z7003 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z285,Z3495,Z285,Z285⟩,⟨Z1089,Z4952,Z1089,Z1089⟩,⟨Z1623,Z6346,Z1623,Z1623⟩,⟨(R u113 Z2552 113),(R Z7167 u54 54),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3672,Z392,Z392⟩,⟨Z1207,(R (R Z5115 u14 14) u78 78),Z1207,Z1207⟩,⟨Z1862,(R Z6594 u94 94),Z1862,Z1862⟩,⟨(R u56 Z2794 56),(R Z7450 u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z3978 u14 14) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1358 u94 94),Z5330,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u112 Z2093 112),(R Z6829 u92 92),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u107 Z3033 107),(R Z7637 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z163,Z3317,(R (R Z7778 u54 54) u94 94),Z163⟩,⟨Z989,(R (R Z4758 u14 14) u78 78),Z989,Z989⟩,⟨Z1573,Z6046,Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u111 111),Z7029,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z323,Z3540,Z323,Z323⟩,⟨Z1127,Z5018,Z1127,Z1127⟩,⟨Z1647,(R Z6414 u94 94),Z1647,Z1647⟩,⟨(R u113 Z2605 113),(R Z7232 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3722,Z455,Z455⟩,⟨Z1255,(R (R Z5139 u14 14) u78 78),Z1255,Z1255⟩,⟨Z1886,Z6666,Z1886,Z1886⟩,⟨(R u56 Z2846 56),Z7476,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z727 16),(R (R Z4124 u14 14) u78 78),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1401,Z5376,Z1401,Z1401⟩,⟨Z2197,Z6856,Z2197,Z2197⟩,⟨Z3076,(R (R Z7657 u88 88) u94 94),Z3076,Z3076⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40536 ok40536)
