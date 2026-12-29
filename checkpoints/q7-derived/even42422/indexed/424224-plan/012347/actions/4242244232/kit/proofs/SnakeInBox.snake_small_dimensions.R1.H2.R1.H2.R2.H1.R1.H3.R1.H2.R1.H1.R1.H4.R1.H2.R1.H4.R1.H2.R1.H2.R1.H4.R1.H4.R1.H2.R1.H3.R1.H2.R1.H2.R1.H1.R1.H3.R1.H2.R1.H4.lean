import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31787 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 212253) (lf 3589) (lf 3589)) (node (lf 21650814607) (lf 17070935568468) (lf 21650814607) (lf 21650814607)) (node (lf 33333799080) (lf 17477865603116) (lf 33333799080) (lf 33333799080)) (node (lf 54885) (lf 13490531108884) (lf 54885) (lf 54885))) (node (node (lf 9808650761) (lf 214345) (lf 9808650761) (lf 9808650761)) (node (lf 14105727525) (lf 8953892301238288) (lf 14105727525) (lf 14105727525)) (node (lf 5840188786643076100) (lf 8953897938382906) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61198025) (lf 16791216646192) (lf 61198025) (lf 61198025))) (node (node (lf 9505142734590982) (lf 201607) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 31855037069) (lf 17477328719900) (lf 31855037069) (lf 31855037069)) (node (lf 5984585725245949964) (lf 5780425768183816) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62509232) (lf 8389845784776742) (lf 62509232) (lf 62509232))) (node (node (lf 28635902613) (lf 13770109259806) (lf 28635902613) (lf 28635902613)) (node (lf 25146780339) (lf 7190414955148318) (lf 25146780339) (lf 25146780339)) (node (lf 111255) (lf 11703822603276) (lf 111255) (lf 111255)) (lf 17488499299514))) (node (node (node (lf 71303) (lf 208165) (lf 71303) (lf 71303)) (node (lf 22051) (lf 17061789054992) (lf 22051) (lf 22051)) (node (lf 25416259227) (lf 7190417907938356) (lf 25416259227) (lf 25416259227)) (node (lf 118467) (lf 13494289205268) (lf 118467) (lf 118467))) (node (node (lf 7048438653193348) (lf 211285) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 44386953) (lf 8737289582694424) (lf 44386953) (lf 44386953)) (node (lf 54366919) (lf 8950876160432200) (lf 54366919) (lf 54366919)) (node (lf 62773995) (lf 16243339876414) (lf 62773995) (lf 62773995))) (node (node (lf 6581132809) (lf 26210238480) (lf 6581132809) (lf 6581132809)) (node (lf 62750385) (lf 17066889341980) (lf 62750385) (lf 62750385)) (node (lf 10892381711) (lf 16789062871048) (lf 10892381711) (lf 10892381711)) (node (lf 16271059509) (lf 16380514589744) (lf 16271059509) (lf 16271059509))) (node (node (lf 48049811) (lf 14042975213620) (lf 48049811) (lf 48049811)) (node (lf 7126927893) (lf 8951420279105566) (lf 7126927893) (lf 7126927893)) (node (lf 56994505) (lf 6697144131543052) (lf 56994505) (lf 56994505)) (lf 65145))) (node (node (node (lf 9705989) (lf 201009) (lf 9705989) (lf 9705989)) (node (lf 23264053893) (lf 11839094151184) (lf 23264053893) (lf 23264053893)) (node (lf 97855) (lf 12806267106358) (lf 97855) (lf 97855)) (node (lf 30722629) (lf 13491071125540) (lf 30722629) (lf 30722629))) (node (node (lf 7118946179815563) (lf 220075) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 61692587) (lf 14039194304536) (lf 61692587) (lf 61692587)) (node (lf 5911824443228325896) (lf 21511579148) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31871310509) (lf 6696460157996068) (lf 31871310509) (lf 31871310509))) (node (node (lf 21647137417) (lf 17068642594840) (lf 21647137417) (lf 21647137417)) (node (lf 16380783053966) (lf 14183076237340) (lf 16380783053966) (lf 16380783053966)) (node (lf 43603) (lf 12112902512648) (lf 43603) (lf 43603)) (node (lf 17075373451444) (lf 15968469307454) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 40185481) (lf 14044994508858) (lf 40185481) (lf 40185481)) (node (lf 47532693) (lf 14591099699240) (lf 47532693) (lf 47532693)) (node (lf 6237280849675981850) (lf 11015017736206) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 209815))) (node (node (node (lf 3936775) (lf 219451) (lf 3936775) (lf 3936775)) (node (lf 5299825683971458054) (lf 8949631693648912) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 66944699) (lf 8739904949361718) (lf 66944699) (lf 66944699)) (node (lf 29150759) (lf 12117486886954) (lf 29150759) (lf 29150759))) (node (node (lf 23257750155) (lf 201071) (lf 23257750155) (lf 23257750155)) (node (lf 10562739784402956) (lf 12390725860380) (lf 10562739784402956) (lf 10562739784402956)) (node (lf 54368971) (lf 31730792556) (lf 54368971) (lf 54368971)) (node (lf 62770895) (lf 8598065532402724) (lf 62770895) (lf 62770895))) (node (node (lf 76309) (lf 27423184924) (lf 76309) (lf 76309)) (node (lf 90793) (lf 8737565265909790) (lf 90793) (lf 90793)) (node (lf 8600134121530516) (lf 16373517950984) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13237654830239832) (lf 8598481338927166) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 49102491) (lf 34134096960) (lf 49102491) (lf 49102491)) (node (lf 50163367) (lf 8949223134881836) (lf 50163367) (lf 50163367)) (node (lf 47693) (lf 8385307078052878) (lf 47693) (lf 47693)) (lf 208143)))) (node (node (node (node (lf 5639) (lf 220445) (lf 5639) (lf 5639)) (node (lf 25677872783) (lf 10464695169040) (lf 25677872783) (lf 25677872783)) (node (lf 33333268632) (lf 8950872402335788) (lf 33333268632) (lf 33333268632)) (node (lf 54887) (lf 16789066016788) (lf 54887) (lf 54887))) (node (node (lf 20573393543) (lf 212301) (lf 20573393543) (lf 20573393543)) (node (lf 23800925861) (lf 13764315330584) (lf 23800925861) (lf 23800925861)) (node (lf 30789702341) (lf 17069305270336) (lf 30789702341) (lf 30789702341)) (node (lf 61197001) (lf 16379168218162) (lf 61197001) (lf 61197001))) (node (node (lf 41755279) (lf 215421) (lf 41755279) (lf 41755279)) (node (lf 8315629705185420) (lf 23102248988) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 27567950477) (lf 8595175556261896) (lf 27567950477) (lf 27567950477)) (node (lf 64875251) (lf 13494294972458) (lf 64875251) (lf 64875251))) (node (node (lf 14592728181394) (lf 17068644167710) (lf 14592728181394) (lf 14592728181394)) (node (lf 32664021683) (lf 8949633572697118) (lf 32664021683) (lf 32664021683)) (node (lf 126663) (lf 13490529011724) (lf 126663) (lf 126663)) (lf 33355375))) (node (node (node (lf 75403) (lf 204071) (lf 75403) (lf 75403)) (node (lf 87715) (lf 6555170228419600) (lf 87715) (lf 87715)) (node (lf 8809175004832938) (lf 14180391878708) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 120483) (lf 16380507249684) (lf 120483) (lf 120483))) (node (node (lf 71179) (lf 218453) (lf 71179) (lf 71179)) (node (lf 61170345) (lf 8737564460603416) (lf 61170345) (lf 61170345)) (node (lf 54365831) (lf 8739907902151756) (lf 54365831) (lf 54365831)) (node (lf 65920747) (lf 16381584137284) (lf 65920747) (lf 65920747))) (node (node (lf 10876099081) (lf 17480957361168) (lf 10876099081) (lf 10876099081)) (node (lf 62740135) (lf 14043757704220) (lf 62740135) (lf 62740135)) (node (lf 6020685853485732878) (lf 6696318960945160) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33484564181) (lf 8598067143015472) (lf 33484564181) (lf 33484564181))) (node (node (lf 6414433838244998) (lf 17480966798388) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 21181182010388) (lf 8948672842192936) (lf 21181182010388) (lf 21181182010388)) (node (lf 127705) (lf 12943189107724) (lf 127705) (lf 127705)) (lf 51572699200))) (node (node (node (lf 18106885) (lf 197939) (lf 18106885) (lf 18106885)) (node (lf 24338844293) (lf 6415944567515152) (lf 24338844293) (lf 24338844293)) (node (lf 8740695583) (lf 8949636793922614) (lf 8740695583) (lf 8740695583)) (node (lf 64344805) (lf 16789606033444) (lf 64344805) (lf 64344805))) (node (node (lf 10342373899) (lf 207203) (lf 10342373899) (lf 10342373899)) (node (lf 8245948021818506) (lf 17475181248536) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 27030030985) (lf 28363014180) (lf 27030030985) (lf 27030030985)) (node (lf 31869737645) (lf 12942926962724) (lf 31869737645) (lf 31869737645))) (node (node (lf 6203464102779016) (lf 22591328284) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 8737020433) (lf 17069842143260) (lf 8737020433) (lf 8737020433)) (node (lf 108179) (lf 13081969196040) (lf 108179) (lf 108179)) (node (lf 65400563) (lf 26355998788) (lf 65400563) (lf 65400563))) (node (node (lf 56963733) (lf 26886312000) (lf 56963733) (lf 56963733)) (node (lf 32932981413) (lf 7472853348814888) (lf 32932981413) (lf 32932981413)) (node (lf 113307) (lf 11703823127566) (lf 113307) (lf 113307)) (lf 200969))) (node (node (node (lf 37556871) (lf 211265) (lf 37556871) (lf 37556871)) (node (lf 60641959) (lf 14587878473744) (lf 60641959) (lf 60641959)) (node (lf 34275683999) (lf 8953897401511990) (lf 34275683999) (lf 34275683999)) (node (lf 61197991) (lf 13491876431914) (lf 61197991) (lf 61197991))) (node (node (lf 27560057477) (lf 218023) (lf 27560057477) (lf 27560057477)) (node (lf 23264578189) (lf 13765120637980) (lf 23264578189) (lf 23264578189)) (node (lf 54367883) (lf 11013942417416) (lf 54367883) (lf 54367883)) (node (lf 122575) (lf 8174891259944998) (lf 122575) (lf 122575))) (node (node (lf 3898878469) (lf 28496930844) (lf 3898878469) (lf 3898878469)) (node (lf 46488209) (lf 12390729017374) (lf 46488209) (lf 46488209)) (node (lf 48729) (lf 6202226456402956) (lf 48729) (lf 48729)) (lf 65399513)) (node (node (lf 19520230533132) (lf 17069324955720) (lf 19520230533132) (lf 19520230533132)) (node (lf 8668436843023510) (lf 7190141956287532) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 113357) (lf 12943189632014) (lf 113357) (lf 113357)) (lf 216337)))) (node (node (node (node (lf 34315) (lf 217375) (lf 34315) (lf 34315)) (node (lf 13078217174158) (lf 8947295231422480) (lf 13078217174158) (lf 13078217174158)) (node (lf 11056284949042202) (lf 8953896059334700) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 6381115388755739682) (lf 11427318352916) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 22720877189) (lf 210255) (lf 22720877189) (lf 22720877189)) (node (lf 23800925833) (lf 17062862796824) (lf 23800925833) (lf 23800925833)) (node (lf 8036632798268098) (lf 17069842143296) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61182633) (lf 49365072) (lf 61182633) (lf 61182633))) (node (node (lf 41754247) (lf 219519) (lf 41754247) (lf 41754247)) (node (lf 46487207) (lf 24175994908) (lf 46487207) (lf 46487207)) (node (lf 31863442061) (lf 12116138418184) (lf 31863442061) (lf 31863442061)) (node (lf 64874163) (lf 16380513016874) (lf 64874163) (lf 64874163))) (node (node (lf 8139287) (lf 17480963652648) (lf 8139287) (lf 8139287)) (node (lf 32662972051) (lf 14589757521950) (lf 32662972051) (lf 32662972051)) (node (lf 111193) (lf 16376747056140) (lf 111193) (lf 111193)) (lf 6885977045520137278))) (node (node (node (lf 99987) (lf 197931) (lf 99987) (lf 99987)) (node (lf 13569905189) (lf 6063276210278416) (lf 13569905189) (lf 13569905189)) (node (lf 8809174868251802) (lf 7191379980619828) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 117349) (lf 15962810130452) (lf 117349) (lf 117349))) (node (node (lf 19682827) (lf 214359) (lf 19682827) (lf 19682827)) (node (lf 14376786475) (lf 6556820569615384) (lf 14376786475) (lf 14376786475)) (node (lf 9816541705) (lf 8740320487450702) (lf 9816541705) (lf 9816541705)) (node (lf 61707947) (lf 32791128144) (lf 61707947) (lf 61707947))) (node (node (lf 9575653213215756) (lf 13425302336536) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 50155151) (lf 17479744648220) (lf 50155151) (lf 50155151)) (node (lf 31998186638) (lf 12941577440264) (lf 31998186638) (lf 31998186638)) (node (lf 33484556981) (lf 13081980206130) (lf 33484556981) (lf 33484556981))) (node (node (lf 19253271211028) (lf 13770115551286) (lf 19253271211028) (lf 19253271211028)) (node (lf 47539861) (lf 8949222598010920) (lf 47539861) (lf 47539861)) (node (lf 65385113) (lf 15968188289036) (lf 65385113) (lf 65385113)) (lf 201607))) (node (node (node (lf 51712645) (lf 207155) (lf 51712645) (lf 51712645)) (node (lf 8034429471640226) (lf 7260369503938576) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 17062196791) (lf 14592978747446) (lf 17062196791) (lf 17062196791)) (node (lf 62245573) (lf 25276530726) (lf 62245573) (lf 62245573))) (node (node (lf 10346570253) (lf 202089) (lf 10346570253) (lf 10346570253)) (node (lf 14642600491) (lf 8739763483875352) (lf 14642600491) (lf 14642600491)) (node (lf 31329718921) (lf 31730778220) (lf 31329718921) (lf 31329718921)) (node (lf 17074802255) (lf 13081976536100) (lf 17074802255) (lf 17074802255))) (node (node (lf 12116140824712) (lf 25007256604) (lf 12116140824712) (lf 12116140824712)) (node (lf 20897309151248) (lf 17070915889180) (lf 20897309151248) (lf 20897309151248)) (node (lf 6128138514200037396) (lf 16243065149448) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973427) (lf 31187849296) (lf 66973427) (lf 66973427))) (node (node (lf 56963721) (lf 27691621440) (lf 56963721) (lf 56963721)) (node (lf 93751) (lf 8740315387177000) (lf 93751) (lf 93751)) (node (lf 128715) (lf 13490529536014) (lf 128715) (lf 128715)) (lf 198925))) (node (node (node (lf 39657095) (lf 198981) (lf 39657095) (lf 39657095)) (node (lf 86569) (lf 7472850127589392) (lf 86569) (lf 86569)) (node (lf 42966744112) (lf 14593515618362) (lf 42966744112) (lf 42966744112)) (node (lf 60657319) (lf 16790411339818) (lf 60657319) (lf 60657319))) (node (node (lf 14041896524426) (lf 203659) (lf 14041896524426) (lf 14041896524426)) (node (lf 31855040141) (lf 17063668104220) (lf 31855040141) (lf 31855040141)) (node (lf 10354461197) (lf 9639001331720) (lf 10354461197) (lf 10354461197)) (node (lf 62773993) (lf 25276489766) (lf 62773993) (lf 62773993))) (node (node (lf 11422413333) (lf 34134096924) (lf 11422413333) (lf 11422413333)) (node (lf 15449483827) (lf 8738115021727774) (lf 15449483827) (lf 15449483827)) (node (lf 61011) (lf 5780426305054732) (lf 61011) (lf 61011)) (lf 65147)) (node (node (lf 9998687764228108) (lf 17069842143267) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 48059033) (lf 12804924929068) (lf 48059033) (lf 48059033)) (node (lf 48671) (lf 16792822540302) (lf 48671) (lf 48671)) (lf 206101)))) (node (node (node (node (lf 71301) (lf 199973) (lf 71301) (lf 71301)) (node (lf 42283665) (lf 12801165244432) (lf 42283665) (lf 42283665)) (node (lf 33738816187) (lf 7260511774731316) (lf 33738816187) (lf 33738816187)) (node (lf 117443) (lf 12114513125396) (lf 117443) (lf 117443))) (node (node (lf 27022140041) (lf 221519) (lf 27022140041) (lf 27022140041)) (node (lf 31317118601) (lf 8736602387921944) (lf 31317118601) (lf 31317118601)) (node (lf 8036632797480068) (lf 17482429013056) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29153899) (lf 32798490740) (lf 29153899) (lf 29153899))) (node (node (lf 74257) (lf 13421542128656) (lf 74257) (lf 74257)) (node (lf 50160295) (lf 17478939338780) (lf 50160295) (lf 50160295)) (node (lf 16245364197516) (lf 21510529032) (lf 16245364197516) (lf 16245364197516)) (node (lf 30729813) (lf 13494296545328) (lf 30729813) (lf 30729813))) (node (node (lf 41759383) (lf 14041901471788) (lf 41759383) (lf 41759383)) (node (lf 8527149196461202) (lf 8739764289181726) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 31765065) (lf 12941578488844) (lf 31765065) (lf 31765065)) (lf 34291182782))) (node (node (node (lf 5509637) (lf 207147) (lf 5509637) (lf 5509637)) (node (lf 5263725831013024772) (lf 7470651104317456) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 49640628) (lf 8950873476077620) (lf 49640628) (lf 49640628)) (node (lf 27576869) (lf 12116681580580) (lf 27576869) (lf 27576869))) (node (node (lf 53287563) (lf 215387) (lf 53287563) (lf 53287563)) (node (lf 5372024290913567754) (lf 12802240574488) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 10890807817) (lf 9639002118152) (lf 10890807817) (lf 10890807817)) (node (lf 28613165) (lf 16799538145390) (lf 28613165) (lf 28613165))) (node (node (lf 21647138445) (lf 13770107686936) (lf 21647138445) (lf 21647138445)) (node (lf 13080367549582) (lf 28476211228) (lf 13080367549582) (lf 13080367549582)) (node (lf 10892384785) (lf 12942114313224) (lf 10892384785) (lf 10892384785)) (node (lf 17075377129652) (lf 16380515114034) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 21649239701) (lf 17068650459190) (lf 21649239701) (lf 21649239701)) (node (lf 32930883221) (lf 8949634914874408) (lf 32930883221) (lf 32930883221)) (node (lf 42571) (lf 8598062311177228) (lf 42571) (lf 42571)) (lf 205711))) (node (node (node (lf 43330181) (lf 210231) (lf 43330181) (lf 43330181)) (node (lf 85543) (lf 8738250581634064) (lf 85543) (lf 85543)) (node (lf 50165431) (lf 8950598866604086) (lf 50165431) (lf 50165431)) (node (lf 60132005) (lf 15965240741926) (lf 60132005) (lf 60132005))) (node (node (lf 4830535838627795972) (lf 203117) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 6588484109) (lf 8740313239693336) (lf 6588484109) (lf 6588484109)) (node (lf 15971962424456) (lf 25279112752) (lf 15971962424456) (lf 15971962424456)) (node (lf 66969323) (lf 16243072489508) (lf 66969323) (lf 66969323))) (node (node (lf 47000211) (lf 17596444) (lf 47000211) (lf 47000211)) (node (lf 46488233) (lf 11566095290398) (lf 46488233) (lf 46488233)) (node (lf 29718055573) (lf 13487292057608) (lf 29718055573) (lf 29718055573)) (node (lf 64868023) (lf 16248984361064) (lf 64868023) (lf 64868023))) (node (node (lf 15481371) (lf 28476212800) (lf 15481371) (lf 15481371)) (node (lf 50163379) (lf 6556685815015468) (lf 50163379) (lf 50163379)) (node (lf 113245) (lf 5851894829828110) (lf 113245) (lf 113245)) (lf 208141))) (node (node (node (lf 52252295) (lf 206149) (lf 52252295) (lf 52252295)) (node (lf 6587436553) (lf 8950868644239376) (lf 6587436553) (lf 6587436553)) (node (lf 104131) (lf 8739768047278138) (lf 104131) (lf 104131)) (node (lf 12674634408839240) (lf 13492681738288) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 10607664651) (lf 215971) (lf 10607664651) (lf 10607664651)) (node (lf 25413638797) (lf 14041341775900) (lf 25413638797) (lf 25413638797)) (node (lf 14651005453) (lf 6202225919532040) (lf 14651005453) (lf 14651005453)) (node (lf 62511336) (lf 16792828831782) (lf 62511336) (lf 62511336))) (node (node (lf 4974933053048890372) (lf 12803741611038) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5516420955310679586) (lf 8738252460682270) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6165082517612825622) (lf 6906326220285964) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66975467)) (node (node (lf 10069198377858070) (lf 14596229081166) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 65366697) (lf 14041878659116) (lf 65366697) (lf 65366697)) (node (lf 57782432) (lf 12116141563924) (lf 57782432) (lf 57782432)) (lf 217369))))) (node (node (node (node (node (lf 5637) (lf 215325) (lf 5637) (lf 5637)) (node (lf 25677872795) (lf 17483244043348) (lf 25677872795) (lf 25677872795)) (node (lf 33333799064) (lf 8739491290320940) (lf 33333799064) (lf 33333799064)) (node (lf 58981) (lf 21513674772) (lf 58981) (lf 58981))) (node (node (lf 9808654857) (lf 216393) (lf 9808654857) (lf 9808654857)) (node (lf 14103628297) (lf 11565283686424) (lf 14103628297) (lf 14103628297)) (node (lf 5840189336398889988) (lf 14045636759616) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61197993) (lf 25279676466) (lf 61197993) (lf 61197993))) (node (node (lf 21378702987) (lf 211325) (lf 21378702987) (lf 21378702987)) (node (lf 31859235469) (lf 12392604915740) (lf 31859235469) (lf 31859235469)) (node (lf 5984586550283113484) (lf 6273006981097480) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 61984944) (lf 8601364335746086) (lf 61984944) (lf 61984944))) (node (node (lf 28635900549) (lf 14044987168798) (lf 28635900549) (lf 28635900549)) (node (lf 24609384083) (lf 7260783699850270) (lf 24609384083) (lf 24609384083)) (node (lf 108231) (lf 12116139466764) (lf 108231) (lf 108231)) (lf 60013))) (node (node (node (lf 75399) (lf 197927) (lf 75399) (lf 75399)) (node (lf 26147) (lf 17474107488272) (lf 26147) (lf 26147)) (node (lf 33738290859) (lf 8738530291381300) (lf 33738290859) (lf 33738290859)) (node (lf 118435) (lf 25271771156) (lf 118435) (lf 118435))) (node (node (lf 7048439726935172) (lf 212309) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 61166245) (lf 8948395816800280) (lf 61166245) (lf 61166245)) (node (lf 60658375) (lf 8740319682144328) (lf 60658375) (lf 60658375)) (node (lf 65919723) (lf 16793095694398) (lf 65919723) (lf 65919723))) (node (node (lf 10876100105) (lf 13770105589776) (lf 10876100105) (lf 10876100105)) (node (lf 62743183) (lf 17479207775260) (lf 62743183) (lf 62743183)) (node (lf 14919441935) (lf 5851894024521736) (lf 14919441935) (lf 14919441935)) (node (lf 30722645) (lf 16792831453232) (lf 30722645) (lf 30722645))) (node (node (lf 41758343) (lf 14182431890484) (lf 41758343) (lf 41758343)) (node (lf 15717393957) (lf 8953894180286494) (lf 15717393957) (lf 15717393957)) (node (lf 65385173) (lf 12113439383564) (lf 65385173) (lf 65385173)) (lf 65089))) (node (node (node (lf 18094597) (lf 203057) (lf 18094597) (lf 18094597)) (node (lf 30781297317) (lf 7189451003418640) (lf 30781297317) (lf 30781297317)) (node (lf 8740697655) (lf 7049680686969910) (lf 8740697655) (lf 8740697655)) (node (lf 30722597) (lf 22053691428) (lf 30722597) (lf 30722597))) (node (node (lf 72205) (lf 197987) (lf 72205) (lf 72205)) (node (lf 31590275755) (lf 14176633782296) (lf 31590275755) (lf 31590275755)) (node (lf 5912387943877872648) (lf 28361959444) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62245581) (lf 8174203796737060) (lf 62245581) (lf 62245581))) (node (node (lf 23794621065) (lf 17480959458328) (lf 23794621065) (lf 23794621065)) (node (lf 16380781481102) (lf 17069305270300) (lf 16380781481102) (lf 16380781481102)) (node (lf 109267) (lf 8174887233413128) (lf 109267) (lf 109267)) (node (lf 126583) (lf 16243347216446) (lf 126583) (lf 126583))) (node (node (lf 21649238665) (lf 14182433463354) (lf 21649238665) (lf 21649238665)) (node (lf 64318117) (lf 17065010298920) (lf 64318117) (lf 64318117)) (node (lf 113363) (lf 5850795318192142) (lf 113363) (lf 113363)) (lf 222127))) (node (node (node (lf 10228231) (lf 197951) (lf 10228231) (lf 10228231)) (node (lf 10351222038742022) (lf 13763241607184) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 34275686047) (lf 8951011183467574) (lf 34275686047) (lf 34275686047)) (node (lf 62771943) (lf 12254925841450) (lf 62771943) (lf 62771943))) (node (node (lf 27560057483) (lf 203119) (lf 27560057483) (lf 27560057483)) (node (lf 23801976461) (lf 12528165338140) (lf 23801976461) (lf 23801976461)) (node (lf 61709003) (lf 25523167294) (lf 61709003) (lf 61709003)) (node (lf 122599) (lf 6274522836128806) (lf 122599) (lf 122599))) (node (node (lf 3898878483) (lf 27431573532) (lf 3898878483) (lf 3898878483)) (node (lf 90769) (lf 8948671500015646) (lf 90769) (lf 90769)) (node (lf 8599858840176788) (lf 16785836384264) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65400565) (lf 16793084141630) (lf 65400565) (lf 65400565))) (node (node (lf 49100435) (lf 34142485568) (lf 49100435) (lf 49100435)) (node (lf 64847543) (lf 6556823253969964) (lf 64847543) (lf 64847543)) (node (lf 24418845) (lf 12942115886094) (lf 24418845) (lf 24418845)) (lf 211217)))) (node (node (node (node (lf 9735) (lf 210207) (lf 9735) (lf 9735)) (node (lf 11016497343630) (lf 10464704606224) (lf 11016497343630) (lf 11016497343630)) (node (lf 95803) (lf 8951009841290284) (lf 95803) (lf 95803)) (node (lf 58983) (lf 12941312149524) (lf 58983) (lf 58983))) (node (node (lf 22720877191) (lf 215373) (lf 22720877191) (lf 22720877191)) (node (lf 44388005) (lf 14039194286104) (lf 44388005) (lf 44388005)) (node (lf 27567426181) (lf 17481623703616) (lf 27567426181) (lf 27567426181)) (node (lf 61196969) (lf 16791485081650) (lf 61196969) (lf 61196969))) (node (node (lf 27824824975) (lf 219517) (lf 27824824975) (lf 27824824975)) (node (lf 8316454742348940) (lf 17065547159580) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 31863445133) (lf 11291504691208) (lf 31863445133) (lf 31863445133)) (node (lf 65923827) (lf 25277538346) (lf 65923827) (lf 65923827))) (node (node (lf 14592727393412) (lf 17480961031198) (lf 14592727393412) (lf 14592727393412)) (node (lf 32662447763) (lf 13765120655390) (lf 32662447763) (lf 32662447763)) (node (lf 102039) (lf 21511577612) (lf 102039) (lf 102039)) (lf 33353327))) (node (node (node (lf 83595) (lf 207143) (lf 83595) (lf 83595)) (node (lf 91811) (lf 10877021469712) (lf 91811) (lf 91811)) (node (lf 8809175004832922) (lf 14592710311988) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 124611) (lf 16792824113172) (lf 124611) (lf 124611))) (node (node (lf 3938827) (lf 221525) (lf 3938827) (lf 3938827)) (node (lf 61166217) (lf 8948670694709272) (lf 61166217) (lf 61166217)) (node (lf 8106588688450694) (lf 8740320219015244) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772939) (lf 16793901000772) (lf 62772939) (lf 62772939))) (node (node (lf 10884489741) (lf 21917349912) (lf 10884489741) (lf 10884489741)) (node (lf 50157199) (lf 14181197181980) (lf 50157199) (lf 50157199)) (node (lf 6020685853485730830) (lf 11288268785672) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33484564149) (lf 8598479459878960) (lf 33484564149) (lf 33484564149))) (node (node (lf 78361) (lf 12806293058614) (lf 78361) (lf 78361)) (node (lf 21181182003220) (lf 12392071194664) (lf 21181182003220) (lf 21181182003220)) (node (lf 111257) (lf 13081970244620) (lf 111257) (lf 111257)) (lf 197891))) (node (node (node (lf 37032581) (lf 199987) (lf 37032581) (lf 37032581)) (node (lf 30783396517) (lf 6556682056919056) (lf 30783396517) (lf 30783396517)) (node (lf 17062723127) (lf 13768341880886) (lf 17062723127) (lf 17062723127)) (node (lf 61196997) (lf 11704633152550) (lf 61196997) (lf 61196997))) (node (node (lf 10346568203) (lf 209251) (lf 10346568203) (lf 10346568203)) (node (lf 88621) (lf 7472851201331224) (lf 88621) (lf 88621)) (node (lf 31325523593) (lf 28364587050) (lf 31325523593) (lf 31325523593)) (node (lf 16317982808236) (lf 6697147352768548) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 12114126772360) (lf 24201947164) (lf 12114126772360) (lf 12114126772360)) (node (lf 8737018385) (lf 17482160576540) (lf 8737018385) (lf 8737018385)) (node (lf 109141) (lf 13494286059528) (lf 109141) (lf 109141)) (node (lf 66974455) (lf 15969274613828) (lf 66974455) (lf 66974455))) (node (node (lf 42283657) (lf 26894700608) (lf 42283657) (lf 42283657)) (node (lf 32932981397) (lf 8739490753450024) (lf 32932981397) (lf 32932981397)) (node (lf 108235) (lf 12116139991054) (lf 108235) (lf 108235)) (lf 201993))) (node (node (node (lf 39654023) (lf 213313) (lf 39654023) (lf 39654023)) (node (lf 48057991) (lf 17061789073424) (lf 48057991) (lf 48057991)) (node (lf 66944671) (lf 13768878751802) (lf 66944671) (lf 66944671)) (node (lf 64872167) (lf 15965777612842) (lf 64872167) (lf 64872167))) (node (node (lf 11839114384516) (lf 199029) (lf 11839114384516) (lf 11839114384516)) (node (lf 31855040165) (lf 14039999593500) (lf 31855040165) (lf 31855040165)) (node (lf 105037) (lf 6202088480577544) (lf 105037) (lf 105037)) (node (lf 66969323) (lf 12943195923494) (lf 66969323) (lf 66969323))) (node (node (lf 7121154581) (lf 28505319452) (lf 7121154581) (lf 7121154581)) (node (lf 46486161) (lf 7049265148880926) (lf 46486161) (lf 46486161)) (node (lf 45639) (lf 12938357251084) (lf 45639) (lf 45639)) (lf 65393369)) (node (node (lf 9998687764228108) (lf 17481641819208) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 48065193) (lf 7260510700989484) (lf 48065193) (lf 48065193)) (node (lf 58043085) (lf 13081970768910) (lf 58043085) (lf 58043085)) (lf 220433)))) (node (node (node (node (lf 34323) (lf 218399) (lf 34323) (lf 34323)) (node (lf 13078081645710) (lf 10877012555792) (lf 13078081645710) (lf 13078081645710)) (node (lf 25685227187) (lf 6556824327711796) (lf 25685227187) (lf 25685227187)) (node (lf 118501) (lf 8174201649253396) (lf 118501) (lf 118501))) (node (node (lf 27017941637) (lf 213327) (lf 27017941637) (lf 27017941637)) (node (lf 31319216807) (lf 17475181230104) (lf 31319216807) (lf 31319216807)) (node (lf 7473132551373956) (lf 17482160576576) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 33481396905) (lf 31187877992) (lf 33481396905) (lf 33481396905))) (node (node (lf 54337159) (lf 205185) (lf 54337159) (lf 54337159)) (node (lf 50160299) (lf 14042952394780) (lf 50160299) (lf 50160299)) (node (lf 31867640461) (lf 25274945544) (lf 31867640461) (lf 31867640461)) (node (lf 65922739) (lf 16792829880362) (lf 65922739) (lf 65922739))) (node (node (lf 14430743) (lf 23128211500) (lf 14430743) (lf 14430743)) (node (lf 32664020627) (lf 17063668121630) (lf 32664020627) (lf 32664020627)) (node (lf 23374409) (lf 16789063919628) (lf 23374409) (lf 23374409)) (lf 34291445439))) (node (node (node (lf 6836920372497540) (lf 199979) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 13566757381) (lf 6344751189086224) (lf 13566757381) (lf 13566757381)) (node (lf 25416264365) (lf 7472854959427636) (lf 25416264365) (lf 25416264365)) (node (lf 28627557) (lf 16787446997012) (lf 28627557) (lf 28627557))) (node (node (lf 37558923) (lf 217431) (lf 37558923) (lf 37558923)) (node (lf 10488934528992266) (lf 12527362665496) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 14112034313) (lf 8951426721556558) (lf 14112034313) (lf 14112034313)) (node (lf 8812479994762410) (lf 16248977021032) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9575653213215752) (lf 20417889816) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 62750375) (lf 26862452764) (lf 62750375) (lf 62750375)) (node (lf 31998184590) (lf 6696456399899656) (lf 31998184590) (lf 31998184590)) (node (lf 33484548789) (lf 25279635506) (lf 33484548789) (lf 33484548789))) (node (node (lf 9857674860046344) (lf 14044993460278) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 64318131) (lf 12529510149160) (lf 64318131) (lf 64318131)) (node (lf 48733) (lf 16243066198028) (lf 48733) (lf 48733)) (lf 201987))) (node (node (node (lf 39131781) (lf 214325) (lf 39131781) (lf 39131781)) (node (lf 8033879178167428) (lf 8738113142679568) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17062196767) (lf 17066889347126) (lf 17062196767) (lf 17062196767)) (node (lf 62245541) (lf 13079022697510) (lf 62245541) (lf 62245541))) (node (node (lf 10346576397) (lf 207209) (lf 10346576397) (lf 10346576397)) (node (lf 6051088909) (lf 8950869717981208) (lf 6051088909) (lf 6051088909)) (node (lf 15971962424516) (lf 32804520052) (lf 15971962424516) (lf 15971962424516)) (node (lf 25168269071462) (lf 13494293399588) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 75283) (lf 26221245468) (lf 75283) (lf 75283)) (node (lf 20899323729936) (lf 17483234322460) (lf 20899323729936) (lf 20899323729936)) (node (lf 6128983214411523092) (lf 16380504103944) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64874167) (lf 31724722256) (lf 64874167) (lf 64874167))) (node (node (lf 7610840062175368) (lf 27700010048) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8470160935) (lf 8951421621282856) (lf 8470160935) (lf 8470160935)) (node (lf 104091) (lf 21512101902) (lf 104091) (lf 104091)) (lf 199949))) (node (node (node (lf 43851399) (lf 200005) (lf 43851399) (lf 43851399)) (node (lf 6587436581) (lf 8739487532224528) (lf 6587436581) (lf 6587436581)) (node (lf 35395) (lf 17067426218042) (lf 35395) (lf 35395)) (node (lf 8671741968485542) (lf 12255731147824) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14041895736452) (lf 211321) (lf 14041895736452) (lf 14041895736452)) (node (lf 25413638821) (lf 17475986537500) (lf 25413638821) (lf 25413638821)) (node (lf 14649955853) (lf 8594625800443912) (lf 14649955853) (lf 14649955853)) (node (lf 62773937) (lf 15968195104806) (lf 62773937) (lf 62773937))) (node (node (lf 11416119813) (lf 34142485532) (lf 11416119813) (lf 11416119813)) (node (lf 7932765715) (lf 8949221255833630) (lf 7932765715) (lf 7932765715)) (node (lf 42519) (lf 5850795049756684) (lf 42519) (lf 42519)) (lf 63035)) (node (node (lf 19528687036428) (lf 17069842143299) (lf 19528687036428) (lf 19528687036428)) (node (lf 65367721) (lf 8738529217639468) (lf 65367721) (lf 65367721)) (node (lf 58045089) (lf 11291507836948) (lf 58045089) (lf 58045089)) (lf 211225)))) (node (node (node (node (lf 75397) (lf 202021) (lf 75397) (lf 75397)) (node (lf 21650550928) (lf 19344144400) (lf 21650550928) (lf 21650550928)) (node (lf 25416263339) (lf 8738255413472308) (lf 25416263339) (lf 25416263339)) (node (lf 117411) (lf 8174888844025876) (lf 117411) (lf 117411))) (node (node (lf 27022144137) (lf 201041) (lf 27022144137) (lf 27022144137)) (node (lf 46486181) (lf 8947708622027800) (lf 46486181) (lf 46486181)) (node (lf 101959) (lf 17070915889216) (lf 101959) (lf 101959)) (node (lf 28628523) (lf 13494560786494) (lf 28628523) (lf 28628523))) (node (node (lf 2285640201) (lf 12391421077520) (lf 2285640201) (lf 2285640201)) (node (lf 46485135) (lf 12806265531420) (lf 46485135) (lf 46485135)) (node (lf 16247378252940) (lf 15964429144072) (lf 16247378252940) (lf 16247378252940)) (node (lf 31779429) (lf 25279111216) (lf 31779429) (lf 31779429))) (node (node (lf 40185479) (lf 14041878660652) (lf 40185479) (lf 40185479)) (node (lf 8527424074368146) (lf 8950870523287582) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 23368217) (lf 12942115361804) (lf 23368217) (lf 23368217)) (lf 34291178686))) (node (node (node (lf 9703941) (lf 208171) (lf 9703941) (lf 9703941)) (node (lf 5263726380768838660) (lf 8737288508952592) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 49640620) (lf 8739904680926260) (lf 49640620) (lf 49640620)) (node (lf 30726757) (lf 12254120535076) (lf 30726757) (lf 30726757))) (node (node (lf 44899979) (lf 218459) (lf 44899979) (lf 44899979)) (node (lf 10492234942923786) (lf 8738526533284888) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14112033289) (lf 14519709476872) (lf 14112033289) (lf 14112033289)) (node (lf 12814616116631596) (lf 5992772710976548) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 23794622093) (lf 14044985595928) (lf 23794622093) (lf 23794622093)) (node (lf 16380783056038) (lf 33317486620) (lf 16380783056038) (lf 16380783056038)) (node (lf 10892382737) (lf 11700585649160) (lf 10892382737) (lf 10892382737)) (node (lf 17075377121460) (lf 16792831977522) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 40185493) (lf 17480967322678) (lf 40185493) (lf 40185493)) (node (lf 49638053) (lf 13766462832680) (lf 49638053) (lf 49638053)) (node (lf 42523) (lf 13487828928524) (lf 42523) (lf 42523)) (lf 206083))) (node (node (node (lf 51718789) (lf 214327) (lf 51718789) (lf 51718789)) (node (lf 10347921624810502) (lf 8949356815739920) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 25684700831) (lf 8739767510407222) (lf 25684700831) (lf 25684700831)) (node (lf 118375) (lf 16240118650918) (lf 118375) (lf 118375))) (node (node (lf 4830535840239196682) (lf 207213) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 14642600485) (lf 8951419473799192) (lf 14642600485) (lf 14642600485)) (node (lf 15971962423432) (lf 28369313840) (lf 15971962423432) (lf 15971962423432)) (node (lf 62772943) (lf 16380511444004) (lf 62772943) (lf 62772943))) (node (node (lf 47001235) (lf 51150876) (lf 47001235) (lf 47001235)) (node (lf 46488209) (lf 7048440515153950) (lf 46488209) (lf 46488209)) (node (lf 32939281045) (lf 8176261622958088) (lf 32939281045) (lf 32939281045)) (node (lf 8953906156129462) (lf 16798740179048) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 15482395) (lf 28505319488) (lf 15482395) (lf 15482395)) (node (lf 48064167) (lf 12392608065580) (lf 48064167) (lf 48064167)) (node (lf 24422989) (lf 12941310576654) (lf 24422989) (lf 24422989)) (lf 197903))) (node (node (node (lf 70153) (lf 209221) (lf 70153) (lf 70153)) (node (lf 14105727527) (lf 8739899849088016) (lf 14105727527) (lf 14105727527)) (node (lf 100933) (lf 8950874281383994) (lf 100933) (lf 100933)) (node (lf 12674634408839208) (lf 23664304176) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10607664647) (lf 217465) (lf 10607664647) (lf 10607664647)) (node (lf 31859237549) (lf 14178781253660) (lf 31859237549) (lf 31859237549)) (node (lf 14649952781) (lf 12938356202504) (lf 14649952781) (lf 14649952781)) (node (lf 32005804208) (lf 8175853332626470) (lf 32005804208) (lf 32005804208))) (node (node (lf 24333593235) (lf 13425303909406) (lf 24333593235) (lf 24333593235)) (node (lf 5516420680164066322) (lf 8949358694788126) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 111315) (lf 10189294020620) (lf 111315) (lf 111315)) (lf 66975419)) (node (node (lf 10069198377858062) (lf 17070130262094) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 65366681) (lf 14179318136876) (lf 65366681) (lf 65366681)) (node (lf 112800) (lf 12253580518420) (lf 112800) (lf 112800)) (lf 218393))))) (node (node (node (node (node (lf 9733) (lf 217373) (lf 9733) (lf 9733)) (node (lf 21650812559) (lf 17483252431956) (lf 21650812559) (lf 21650812559)) (node (lf 17066905129112) (lf 8950597524426796) (lf 17066905129112) (lf 17066905129112)) (node (lf 51779) (lf 16239310198804) (lf 51779) (lf 51779))) (node (node (lf 4758337232222555140) (lf 221513) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14105727497) (lf 12802238986264) (lf 14105727497) (lf 14105727497)) (node (lf 5840189336935760900) (lf 14183076237376) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 33481412297) (lf 15966851354674) (lf 33481412297) (lf 33481412297))) (node (node (lf 38084235) (lf 212349) (lf 38084235) (lf 38084235)) (node (lf 6626779844921484) (lf 12530044393500) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 5984586550283110412) (lf 12939161511944) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 124531) (lf 12942928535594) (lf 124531) (lf 124531))) (node (node (lf 12389946041476) (lf 14182426123294) (lf 12389946041476) (lf 12389946041476)) (node (lf 32662973107) (lf 7471889933956126) (lf 32662973107) (lf 32662973107)) (node (lf 126675) (lf 25274947596) (lf 126675) (lf 126675)) (lf 26129806186588))) (node (node (node (lf 83591) (lf 200999) (lf 83591) (lf 83591)) (node (lf 84643) (lf 6062589015505936) (lf 84643) (lf 84643)) (node (lf 25684698795) (lf 13768073445428) (lf 25684698795) (lf 25684698795)) (node (lf 124651) (lf 15968190386196) (lf 124651) (lf 124651))) (node (node (lf 7048439728771718) (lf 214357) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31317117577) (lf 6415395885439000) (lf 31317117577) (lf 31317117577)) (node (lf 52792967) (lf 8951425916250184) (lf 52792967) (lf 52792967)) (node (lf 62248651) (lf 26348658756) (lf 62248651) (lf 62248651))) (node (node (lf 10884489743) (lf 14044983498768) (lf 10884489743) (lf 10884489743)) (node (lf 50157223) (lf 24981304348) (lf 50157223) (lf 50157223)) (node (lf 6020685853485732934) (lf 6203737748031496) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 30714421) (lf 13080343903280) (lf 30714421) (lf 30714421))) (node (node (lf 48053911) (lf 14594748753972) (lf 48053911) (lf 48053911)) (node (lf 15717393941) (lf 11842315376680) (lf 15717393941) (lf 15717393941)) (node (lf 56994457) (lf 8385994004389900) (lf 56994457) (lf 56994457)) (lf 33354305))) (node (node (node (lf 9710085) (lf 204081) (lf 9710085) (lf 9710085)) (node (lf 24337795717) (lf 8737563386861584) (lf 24337795717) (lf 24337795717)) (node (lf 8740697631) (lf 7471893155181622) (lf 8740697631) (lf 8740697631)) (node (lf 26511909) (lf 16239850215460) (lf 26511909) (lf 26511909))) (node (node (lf 10339228171) (lf 200035) (lf 10339228171) (lf 10339228171)) (node (lf 49108619) (lf 14588952215576) (lf 49108619) (lf 49108619)) (node (lf 5912387943877871624) (lf 28369299476) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62245549) (lf 8385310030842916) (lf 62245549) (lf 62245549))) (node (node (lf 23798817421) (lf 21918923804) (lf 23798817421) (lf 23798817421)) (node (lf 90673) (lf 17481623703580) (lf 90673) (lf 90673)) (node (lf 108227) (lf 12943188059144) (lf 108227) (lf 108227)) (node (lf 31780407) (lf 16380786170942) (lf 31780407) (lf 31780407))) (node (node (lf 42283669) (lf 17068651507770) (lf 42283669) (lf 42283669)) (node (lf 64318101) (lf 17477328732200) (lf 64318101) (lf 64318101)) (node (lf 113355) (lf 12939163084814) (lf 113355) (lf 113355)) (lf 216327))) (node (node (node (lf 10231303) (lf 208191) (lf 10231303) (lf 10231303)) (node (lf 48059047) (lf 14038120562704) (lf 48059047) (lf 48059047)) (node (lf 50163359) (lf 8740317266225206) (lf 50163359) (lf 50163359)) (node (lf 64869095) (lf 25277579306) (lf 64869095) (lf 64869095))) (node (node (lf 23257750149) (lf 205711) (lf 23257750149) (lf 23257750149)) (node (lf 31856089771) (lf 12803044293660) (lf 31856089771) (lf 31856089771)) (node (lf 53843595) (lf 5005819820644360) (lf 53843595) (lf 53843595)) (node (lf 66969295) (lf 12942927487014) (lf 66969295) (lf 66969295))) (node (node (lf 11415071251) (lf 27691621404) (lf 11415071251) (lf 11415071251)) (node (lf 23801975441) (lf 6415946446563358) (lf 23801975441) (lf 23801975441)) (node (lf 8600133718083732) (lf 5217064030575628) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65400553) (lf 16793889448004) (lf 65400553) (lf 65400553))) (node (node (lf 49100427) (lf 14045667956808) (lf 49100427) (lf 49100427)) (node (lf 48058007) (lf 12530047020076) (lf 48058007) (lf 48058007)) (node (lf 47645) (lf 12942921195534) (lf 47645) (lf 47645)) (lf 213265)))) (node (node (node (node (lf 34311) (lf 213279) (lf 34311) (lf 34311)) (node (lf 13078217176214) (lf 7469551592681488) (lf 13078217176214) (lf 13078217176214)) (node (lf 8471209515) (lf 8740315924047916) (lf 8471209515) (lf 8471209515)) (node (lf 58987) (lf 6907426805663764) (lf 58987) (lf 58987))) (node (node (lf 27017941639) (lf 216397) (lf 27017941639) (lf 27017941639)) (node (lf 22726658697) (lf 14176633763864) (lf 22726658697) (lf 22726658697)) (node (lf 30791801541) (lf 14183613110336) (lf 30791801541) (lf 30791801541)) (node (lf 65393353) (lf 25550733374) (lf 65393353) (lf 65393353))) (node (node (lf 54338191) (lf 210303) (lf 54338191) (lf 54338191)) (node (lf 8316454338906252) (lf 17477865592860) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 31867640517) (lf 11428943645704) (lf 31867640517) (lf 31867640517)) (node (lf 64349875) (lf 15968196153386) (lf 64349875) (lf 64349875))) (node (node (lf 14592728181380) (lf 26216529960) (lf 14592728181380) (lf 14592728181380)) (node (lf 25146779283) (lf 14039999610910) (lf 25146779283) (lf 25146779283)) (node (lf 126615) (lf 15964430192652) (lf 126615) (lf 126615)) (lf 33353279))) (node (node (node (lf 99979) (lf 208167) (lf 99979) (lf 99979)) (node (lf 84517) (lf 8736601314180112) (lf 84517) (lf 84517)) (node (lf 8809175004828826) (lf 17066620911668) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 124579) (lf 13076585806868) (lf 124579) (lf 124579))) (node (node (lf 11278859) (lf 210263) (lf 11278859) (lf 11278859)) (node (lf 8174891678910600) (lf 12389923711000) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 102985) (lf 8951426453121100) (lf 102985) (lf 102985)) (node (lf 62772907) (lf 31717382224) (lf 62772907) (lf 62772907))) (node (node (lf 10884489737) (lf 26212317208) (lf 10884489737) (lf 10884489737)) (node (lf 62750379) (lf 14593515615260) (lf 62750379) (lf 62750379)) (node (lf 31998186694) (lf 8174062599686152) (lf 31998186694) (lf 31998186694)) (node (lf 32947153589) (lf 16378886660144) (lf 32947153589) (lf 32947153589))) (node (node (lf 19244814706696) (lf 13425310200886) (lf 19244814706696) (lf 19244814706696)) (node (lf 49638067) (lf 7190003980462120) (lf 49638067) (lf 49638067)) (node (lf 65385161) (lf 13494287108108) (lf 65385161) (lf 65385161)) (lf 199555))) (node (node (node (lf 39129733) (lf 202035) (lf 39129733) (lf 39129733)) (node (lf 30783392389) (lf 12388849969168) (lf 30783392389) (lf 30783392389)) (node (lf 17062723103) (lf 14043220836406) (lf 17062723103) (lf 17062723103)) (node (lf 61196965) (lf 12116950016038) (lf 61196965) (lf 61196965))) (node (node (lf 6047408653) (lf 199017) (lf 6047408653) (lf 6047408653)) (node (lf 6588487205) (lf 8739488605966360) (lf 6588487205) (lf 6588487205)) (node (lf 31329718981) (lf 28366159920) (lf 31329718981) (lf 31329718981)) (node (lf 122479) (lf 8174890991509540) (lf 122479) (lf 122479))) (node (node (lf 12116140825740) (lf 24470383644) (lf 12116140825740) (lf 12116140825740)) (node (lf 10700453749739536) (lf 17070110579740) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 15725791765) (lf 25268625416) (lf 15725791765) (lf 15725791765)) (node (lf 65400551) (lf 16244152522820) (lf 65400551) (lf 65400551))) (node (node (lf 29167530633) (lf 27423184960) (lf 29167530633) (lf 29167530633)) (node (lf 32930876053) (lf 8950596987555880) (lf 32930876053) (lf 32930876053)) (node (lf 128723) (lf 12253578945550) (lf 128723) (lf 128723)) (lf 206089))) (node (node (node (lf 43848327) (lf 215361) (lf 43848327) (lf 43848327)) (node (lf 60649127) (lf 17474107506704) (lf 60649127) (lf 60649127)) (node (lf 17480431529118) (lf 14043757707322) (lf 17480431529118) (lf 17480431529118)) (node (lf 62770855) (lf 16240655521834) (lf 62770855) (lf 62770855))) (node (node (lf 14038137640068) (lf 205173) (lf 14038137640068) (lf 14038137640068)) (node (lf 25412589197) (lf 14177439071260) (lf 25412589197) (lf 25412589197)) (node (lf 10891859525) (lf 12938087766024) (lf 10891859525) (lf 10891859525)) (node (lf 66969319) (lf 13081977060390) (lf 66969319) (lf 66969319))) (node (node (lf 11416121877) (lf 33328787484) (lf 11416121877) (lf 11416121877)) (node (lf 91699) (lf 7190002638284830) (lf 91699) (lf 91699)) (node (lf 45591) (lf 9776977157132) (lf 45591) (lf 45591)) (lf 17144231350488)) (node (node (lf 19528687039508) (lf 14595952257100) (lf 19528687039508) (lf 19528687039508)) (node (lf 48065177) (lf 8738254339730476) (lf 48065177) (lf 48065177)) (node (lf 48719) (lf 25270198286) (lf 48719) (lf 48719)) (lf 198933)))) (node (node (node (node (lf 4650039322884967428) (lf 220447) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 42286745) (lf 11564209944592) (lf 42286745) (lf 42286745)) (node (lf 25685227179) (lf 12531120761908) (lf 25685227179) (lf 25685227179)) (node (lf 120549) (lf 12942117458964) (lf 120549) (lf 120549))) (node (node (lf 22722978441) (lf 215375) (lf 22722978441) (lf 22722978441)) (node (lf 44387977) (lf 6555171302161432) (lf 44387977) (lf 44387977)) (node (lf 8036082504795268) (lf 14596199980096) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8741766846058664) (lf 31724748908) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 54345359) (lf 13420736819216) (lf 54345359) (lf 54345359)) (node (lf 46487183) (lf 14180391872540) (lf 46487183) (lf 46487183)) (node (lf 16247378252996) (lf 13078211099656) (lf 16247378252996) (lf 16247378252996)) (node (lf 8813030826419378) (lf 12943198544944) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14433815) (lf 26217578540) (lf 14433815) (lf 14433815)) (node (lf 6556824359486610) (lf 17475986554910) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 31765077) (lf 12941310052364) (lf 31765077) (lf 31765077)) (lf 34290392767))) (node (node (node (lf 68101) (lf 203051) (lf 68101) (lf 68101)) (node (lf 5262036981152760836) (lf 11564216242192) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25416001708) (lf 8950598598168628) (lf 25416001708) (lf 25416001708)) (node (lf 30724709) (lf 11429486808100) (lf 30724709) (lf 30724709))) (node (node (lf 40704651) (lf 210267) (lf 40704651) (lf 40704651)) (node (lf 10492234943190562) (lf 8738251655375896) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 11966648901) (lf 8953900622737486) (lf 11966648901) (lf 11966648901)) (node (lf 121453) (lf 16386952846444) (lf 121453) (lf 121453))) (node (node (lf 9575653213214728) (lf 20418691096) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 62738063) (lf 27400372252) (lf 62738063) (lf 62738063)) (node (lf 16383071587470) (lf 11425707740168) (lf 16383071587470) (lf 16383071587470)) (node (lf 32943483573) (lf 15968198250546) (lf 32943483573) (lf 32943483573))) (node (node (lf 19253271211016) (lf 14182432414774) (lf 19253271211016) (lf 19253271211016)) (node (lf 25414690469) (lf 8949360036965416) (lf 25414690469) (lf 25414690469)) (node (lf 47691) (lf 16380505152524) (lf 47691) (lf 47691)) (lf 203659))) (node (node (node (lf 43326085) (lf 219445) (lf 43326085) (lf 43326085)) (node (lf 8034428933981316) (lf 8949219376785424) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 17062194719) (lf 17479207780406) (lf 17062194719) (lf 17062194719)) (node (lf 64342725) (lf 13491339560998) (lf 64342725) (lf 64342725))) (node (node (lf 4829408839209325572) (lf 209257) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14641550885) (lf 8739900922829848) (lf 14641550885) (lf 14641550885)) (node (lf 14870436743304) (lf 28369307684) (lf 14870436743304) (lf 14870436743304)) (node (lf 25166254492750) (lf 25275965476) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 13380115) (lf 16795164) (lf 13380115) (lf 13380115)) (node (lf 20899323727888) (lf 17488066179100) (lf 20899323727888) (lf 20899323727888)) (node (lf 6128982939130169364) (lf 16792820967432) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 66973415) (lf 31993158736) (lf 66973415) (lf 66973415))) (node (node (lf 8141339) (lf 28476211235) (lf 8141339) (lf 8141339)) (node (lf 10915272581735446) (lf 8953895522463784) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 128667) (lf 16239308625934) (lf 128667) (lf 128667)) (lf 203021))) (node (node (node (lf 52240007) (lf 202053) (lf 52240007) (lf 52240007)) (node (lf 5513169417) (lf 8950593766330384) (lf 5513169417) (lf 5513169417)) (node (lf 101059) (lf 17479744651322) (lf 101059) (lf 101059)) (node (lf 119401) (lf 25279152176) (lf 119401) (lf 119401))) (node (node (lf 14041896524420) (lf 213369) (lf 14041896524420) (lf 14041896524420)) (node (lf 23801973389) (lf 22565376028) (lf 23801973389) (lf 23801973389)) (node (lf 14651005509) (lf 5217063493704712) (lf 14651005509) (lf 14651005509)) (node (lf 62771889) (lf 16243073013798) (lf 62771889) (lf 62771889))) (node (node (lf 11422415381) (lf 12528863702046) (lf 11422415381) (lf 11422415381)) (node (lf 15450533427) (lf 6556821374921758) (lf 15450533427) (lf 15450533427)) (node (lf 36375) (lf 6202638773266444) (lf 36375) (lf 36375)) (lf 33355323)) (node (node (lf 81439) (lf 17069861826636) (lf 81439) (lf 81439)) (node (lf 65367705) (lf 8949635451745324) (lf 65367705) (lf 65367705)) (node (lf 112856) (lf 11428946791444) (lf 112856) (lf 112856)) (lf 213273)))) (node (node (node (node (lf 83589) (lf 204069) (lf 83589) (lf 83589)) (node (lf 18979) (lf 13763241588752) (lf 18979) (lf 18979)) (node (lf 25416263323) (lf 8949361647578164) (lf 25416263323) (lf 25416263323)) (node (lf 120551) (lf 12943191204884) (lf 120551) (lf 120551))) (node (node (lf 5921439234722948) (lf 203089) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 23800924809) (lf 11565289984024) (lf 23800924809) (lf 23800924809)) (node (lf 20746823) (lf 17483234322496) (lf 20746823) (lf 20746823)) (node (lf 29152811) (lf 25543352382) (lf 29152811) (lf 29152811))) (node (node (lf 6581132813) (lf 13424763366416) (lf 6581132813) (lf 6581132813)) (node (lf 62743207) (lf 24444431388) (lf 62743207) (lf 62743207)) (node (lf 16247378249868) (lf 16239307053064) (lf 16247378249868) (lf 16247378249868)) (node (lf 31779413) (lf 15968197726256) (lf 31779413) (lf 31779413))) (node (node (lf 48050839) (lf 24201953332) (lf 48050839) (lf 48050839)) (node (lf 8527424342803602) (lf 8739901728136222) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 31765017) (lf 6274931663331340) (lf 31765017) (lf 31765017)) (lf 34290130110))) (node (node (node (lf 18092549) (lf 212269) (lf 18092549) (lf 18092549)) (node (lf 5263726381305709572) (lf 8948394743058448) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25416001708) (lf 8951423231895604) (lf 25416001708) (lf 25416001708)) (node (lf 28625477) (lf 25276006436) (lf 28625477) (lf 28625477))) (node (node (lf 44906123) (lf 221531) (lf 44906123) (lf 44906123)) (node (lf 49109675) (lf 8949632767390744) (lf 49109675) (lf 49109675)) (node (lf 14114132489) (lf 25268626952) (lf 14114132489) (lf 14114132489)) (node (lf 62248653) (lf 6203878945082404) (lf 62248653) (lf 62248653))) (node (node (lf 21647138441) (lf 14182424550424) (lf 21647138441) (lf 21647138441)) (node (lf 16378902432910) (lf 34124365852) (lf 16378902432910) (lf 16378902432910)) (node (lf 10891858449) (lf 12942919622664) (lf 10891858449) (lf 10891858449)) (node (lf 8742593090398388) (lf 13494568126526) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 21649239689) (lf 25007259706) (lf 21649239689) (lf 21649239689)) (node (lf 49638037) (lf 14041341788200) (lf 49638037) (lf 49638037)) (node (lf 38427) (lf 15961736388620) (lf 38427) (lf 38427)) (lf 207763))) (node (node (node (lf 51726981) (lf 210235) (lf 51726981) (lf 51726981)) (node (lf 10351222039006754) (lf 12801166832656) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 34275686071) (lf 8950873744513078) (lf 34275686071) (lf 34275686071)) (node (lf 29151847) (lf 16377557605414) (lf 29151847) (lf 29151847))) (node (node (lf 4830535840238408708) (lf 209261) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 14642600461) (lf 8953893374980120) (lf 14642600461) (lf 14642600461)) (node (lf 104011) (lf 16378886661680) (lf 104011) (lf 104011)) (node (lf 122603) (lf 16792828307492) (lf 122603) (lf 122603))) (node (node (lf 47003283) (lf 26886311964) (lf 47003283) (lf 47003283)) (node (lf 90797) (lf 8948396622106654) (lf 90797) (lf 90797)) (node (lf 8600134121530564) (lf 15961199517704) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 127609) (lf 16386960186476) (lf 127609) (lf 127609))) (node (node (lf 41760403) (lf 33328787520) (lf 41760403) (lf 41760403)) (node (lf 48064151) (lf 7190004517333036) (lf 48064151) (lf 48064151)) (node (lf 47701) (lf 12941579013134) (lf 47701) (lf 47701)) (lf 200975))) (node (node (node (lf 5509489161) (lf 211273) (lf 5509489161) (lf 5509489161)) (node (lf 14103629321) (lf 8740312165951504) (lf 14103629321) (lf 14103629321)) (node (lf 11428729413) (lf 8740317803096122) (lf 11428729413) (lf 11428729413)) (node (lf 12673603213496360) (lf 15966582919216) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10611335695) (lf 221561) (lf 10611335695) (lf 10611335695)) (node (lf 25412586125) (lf 14591099686940) (lf 25412586125) (lf 25412586125)) (node (lf 5984586550283113540) (lf 9776440286216) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32005804208) (lf 8176265649489958) (lf 32005804208) (lf 32005804208))) (node (node (lf 28635900563) (lf 21918941214) (lf 28635900563) (lf 28635900563)) (node (lf 5516420955041973266) (lf 12803045880862) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 111303) (lf 11291505739788) (lf 111303) (lf 111303)) (lf 65922747)) (node (node (lf 10069198377856014) (lf 17482447125582) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 65360537) (lf 14591636570156) (lf 65360537) (lf 65360537)) (node (lf 110752) (lf 25274951700) (lf 110752) (lf 110752)) (lf 220441))))) (node (node (node (node (node (lf 34309) (lf 218397) (lf 34309) (lf 34309)) (node (lf 25677872791) (lf 17488084270200) (lf 25677872791) (lf 25677872791)) (node (lf 33333792920) (lf 8739766168229932) (lf 33333792920) (lf 33333792920)) (node (lf 51747) (lf 16376749153300) (lf 51747) (lf 51747))) (node (node (lf 4758337233296296964) (lf 211277) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 10421727417093128) (lf 20417886232) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 28642218693) (lf 14595394670656) (lf 28642218693) (lf 28642218693)) (node (lf 65393381) (lf 16241729263666) (lf 65393381) (lf 65393381))) (node (node (lf 38084231) (lf 213919) (lf 38084231) (lf 38084231)) (node (lf 8316454742348964) (lf 12804923349020) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 31863445189) (lf 10188757149704) (lf 31863445189) (lf 31863445189)) (node (lf 30729779) (lf 13081978108970) (lf 30729779) (lf 30729779))) (node (node (lf 14588969297028) (lf 14594742986782) (lf 14588969297028) (lf 14588969297028)) (node (lf 25146254995) (lf 8738527338591262) (lf 25146254995) (lf 25146254995)) (node (lf 108183) (lf 13078212148236) (lf 108183) (lf 108183)) (lf 130687))) (node (node (node (lf 99975) (lf 202023) (lf 99975) (lf 99975)) (node (lf 85667) (lf 6344063994313744) (lf 85667) (lf 85667)) (node (lf 6697975103968410) (lf 14042952400948) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 120515) (lf 16243068295188) (lf 120515) (lf 120515))) (node (node (lf 7048439728771716) (lf 217429) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 46486153) (lf 11840167893016) (lf 46486153) (lf 46486153)) (node (lf 60661447) (lf 8953899817431112) (lf 60661447) (lf 60661447)) (node (lf 62248619) (lf 16244145182788) (lf 62248619) (lf 62248619))) (node (node (lf 6581131785) (lf 17068640497680) (lf 6581131785) (lf 6581131785)) (node (lf 44912271) (lf 13768878748700) (lf 44912271) (lf 44912271)) (node (lf 6020121941324106766) (lf 12941309003784) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6705586425683814452) (lf 8175854674803760) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 48049799) (lf 17068649934900) (lf 48049799) (lf 48049799)) (node (lf 15717386773) (lf 8737566608087080) (lf 15717386773) (lf 15717386773)) (node (lf 111305) (lf 8597100238495756) (lf 111305) (lf 111305)) (lf 62017))) (node (node (node (lf 18098693) (lf 207153) (lf 18098693) (lf 18098693)) (node (lf 30780246661) (lf 8948669620967440) (lf 30780246661) (lf 30780246661)) (node (lf 17062723131) (lf 8738530559816758) (lf 17062723131) (lf 17062723131)) (node (lf 62247653) (lf 16377289169956) (lf 62247653) (lf 62247653))) (node (node (lf 6047406603) (lf 202083) (lf 6047406603) (lf 6047406603)) (node (lf 61699755) (lf 17062862815256) (lf 61699755) (lf 61699755)) (node (lf 31325523653) (lf 14526155098132) (lf 31325523653) (lf 31325523653)) (node (lf 62233261) (lf 12942121653284) (lf 62233261) (lf 62233261))) (node (node (lf 23798817417) (lf 26213891100) (lf 23798817417) (lf 23798817417)) (node (lf 8737020457) (lf 14595931543580) (lf 8737020457) (lf 8737020457)) (node (lf 124627) (lf 12250341467144) (lf 124627) (lf 124627)) (node (lf 33353271) (lf 16793103034430) (lf 33353271) (lf 33353271))) (node (node (lf 40184457) (lf 17480968371258) (lf 40184457) (lf 40184457)) (node (lf 25414683285) (lf 7261747114709032) (lf 25414683285) (lf 25414683285)) (node (lf 128733) (lf 11291506264078) (lf 128733) (lf 128733)) (lf 198921))) (node (node (node (lf 4722237929827078151) (lf 209815) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 44387975) (lf 14175560040464) (lf 44387975) (lf 44387975)) (node (lf 66944695) (lf 8951423500331062) (lf 66944695) (lf 66944695)) (node (lf 61198023) (lf 13079559568426) (lf 61198023) (lf 61198023))) (node (node (lf 27560059533) (lf 209263) (lf 27560059533) (lf 27560059533)) (node (lf 25412589221) (lf 21223193628) (lf 25412589221) (lf 25412589221)) (node (lf 61710027) (lf 5216926054750216) (lf 61710027) (lf 61710027)) (node (lf 130799) (lf 6697147621204006) (lf 130799) (lf 130799))) (node (node (lf 11416119827) (lf 27700010012) (lf 11416119827) (lf 11416119827)) (node (lf 46488233) (lf 6556683935967262) (lf 46488233) (lf 46488233)) (node (lf 45651) (lf 11014211902476) (lf 45651) (lf 45651)) (lf 65399529)) (node (node (lf 12803069781130) (lf 14595423774792) (lf 12803069781130) (lf 12803069781130)) (node (lf 64843431) (lf 7049404466883628) (lf 64843431) (lf 64843431)) (node (lf 113365) (lf 12113707819022) (lf 113365) (lf 113365)) (lf 215313)))) (node (node (node (node (lf 9739) (lf 215327) (lf 9739) (lf 9739)) (node (lf 13078217176206) (lf 8736188997316624) (lf 13078217176206) (lf 13078217176206)) (node (lf 11056284949046298) (lf 8951422158153772) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 54851) (lf 12941580586004) (lf 54851) (lf 54851))) (node (node (lf 20573393541) (lf 218445) (lf 20573393541) (lf 20573393541)) (node (lf 46486183) (lf 14588952197144) (lf 46486183) (lf 46486183)) (node (lf 30789700229) (lf 14595931543616) (lf 30789700229) (lf 30789700229)) (node (lf 65393321) (lf 26356039748) (lf 65393321) (lf 65393321))) (node (node (lf 41754251) (lf 211867) (lf 41754251) (lf 41754251)) (node (lf 8316454742345868) (lf 12805997094940) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 29715958413) (lf 11703821554696) (lf 29715958413) (lf 29715958413)) (node (lf 65924851) (lf 16243074062378) (lf 65924851) (lf 65924851))) (node (node (lf 77335) (lf 14044989790248) (lf 77335) (lf 77335)) (node (lf 32664022707) (lf 14177439088670) (lf 32664022707) (lf 32664022707)) (node (lf 16934037458070) (lf 16239308101644) (lf 16934037458070) (lf 16934037458070)) (lf 33349183))) (node (node (node (lf 83603) (lf 216361) (lf 83603) (lf 83603)) (node (lf 7125357093) (lf 8947707548285968) (lf 7125357093) (lf 7125357093)) (node (lf 8809037429298330) (lf 17478939344948) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 8530729332999330) (lf 13488902670356) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 11279883) (lf 213335) (lf 11279883) (lf 11279883)) (node (lf 87595) (lf 8949220450527256) (lf 87595) (lf 87595)) (node (lf 14112034373) (lf 8953900354302028) (lf 14112034373) (lf 14112034373)) (node (lf 65918635) (lf 31985818704) (lf 65918635) (lf 65918635))) (node (node (lf 9575649051678728) (lf 13421544225816) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 62740111) (lf 17067426214940) (lf 62740111) (lf 62740111)) (node (lf 27836124302) (lf 6203875186985992) (lf 27836124302) (lf 27836124302)) (node (lf 33484557013) (lf 16791205093424) (lf 33484557013) (lf 33484557013))) (node (node (lf 9857674860046344) (lf 26220199990) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 47539877) (lf 7471478959269928) (lf 47539877) (lf 47539877)) (node (lf 56988313) (lf 25269673996) (lf 56988313) (lf 56988313)) (lf 199939))) (node (node (node (lf 43324037) (lf 205107) (lf 43324037) (lf 43324037)) (node (lf 6345029317903492) (lf 7190000759236624) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 8471211551) (lf 14180660314166) (lf 8471211551) (lf 8471211551)) (node (lf 64346853) (lf 12254388970534) (lf 64346853) (lf 64346853))) (node (node (lf 10342375949) (lf 201065) (lf 10342375949) (lf 10342375949)) (node (lf 6588487181) (lf 8950594840072216) (lf 6588487181) (lf 6588487181)) (node (lf 31325522569) (lf 28366684210) (lf 31325522569) (lf 31325522569)) (node (lf 17074804303) (lf 12943195399204) (lf 17074804303) (lf 17074804303))) (node (node (lf 12116140825736) (lf 26220194844) (lf 12116140825736) (lf 12116140825736)) (node (lf 20899323729960) (lf 17482429013020) (lf 20899323729960) (lf 20899323729960)) (node (lf 6128983214411523140) (lf 15968187240456) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65400503) (lf 16793908340804) (lf 65400503) (lf 65400503))) (node (node (lf 56967833) (lf 27431573568) (lf 56967833) (lf 56967833)) (node (lf 8597930391455892) (lf 8950871865464872) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 108187) (lf 25274948622) (lf 108187) (lf 108187)) (lf 208137))) (node (node (node (lf 52236935) (lf 222127) (lf 52236935) (lf 52236935)) (node (lf 8104935117636742) (lf 7191375148781584) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17071665) (lf 14181197185082) (lf 17071665) (lf 17071665)) (node (lf 64868007) (lf 16378094476330) (lf 64868007) (lf 64868007))) (node (node (lf 7189451020506244) (lf 207221) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 31859235499) (lf 14589757504540) (lf 31859235499) (lf 31859235499)) (node (lf 10891859469) (lf 6905775927597064) (lf 10891859469) (lf 10891859469)) (node (lf 66969295) (lf 13494293923878) (lf 66969295) (lf 66969295))) (node (node (lf 11415071237) (lf 33337176092) (lf 11415071237) (lf 11415071237)) (node (lf 7933291059) (lf 7260371382986782) (lf 7933291059) (lf 7933291059)) (node (lf 42567) (lf 11015017211916) (lf 42567) (lf 42567)) (lf 128635)) (node (node (lf 19528687039500) (lf 14595960645708) (lf 19528687039500) (lf 19528687039500)) (node (lf 65367733) (lf 8949360573836332) (lf 65367733) (lf 65367733)) (node (lf 65119) (lf 16243066722318) (lf 65119) (lf 65119)) (lf 205077)))) (node (node (node (node (lf 69253) (lf 198949) (lf 69253) (lf 69253)) (node (lf 42286737) (lf 12388846811152) (lf 42286737) (lf 42286737)) (node (lf 25685227163) (lf 7190143030029364) (lf 25685227163) (lf 25685227163)) (node (lf 124645) (lf 12942922768404) (lf 124645) (lf 124645))) (node (node (lf 27017945737) (lf 216399) (lf 27017945737) (lf 27017945737)) (node (lf 61166247) (lf 10878095211544) (lf 61166247) (lf 61166247)) (node (lf 8036632260609156) (lf 17070110579776) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120427) (lf 31993184366) (lf 120427) (lf 120427))) (node (node (lf 7258857692533894) (lf 26210220048) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 62743211) (lf 17066620905500) (lf 62743211) (lf 62743211)) (node (lf 15145852569740) (lf 13490527963144) (lf 15145852569740) (lf 15145852569740)) (node (lf 125557) (lf 13081979681840) (lf 125557) (lf 125557))) (node (node (lf 40185491) (lf 14041878648867) (lf 40185491) (lf 40185491)) (node (lf 8527424343074466) (lf 8950595645378590) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 23374361) (lf 6907425731921932) (lf 23374361) (lf 23374361)) (lf 34291182830))) (node (node (node (lf 3412485) (lf 204075) (lf 3412485) (lf 3412485)) (node (lf 5263726381306497570) (lf 7048438636105744) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25416001708) (lf 8739767241971764) (lf 25416001708) (lf 25416001708)) (node (lf 27576901) (lf 11704364717092) (lf 27576901) (lf 27576901))) (node (node (lf 44898955) (lf 212315) (lf 44898955) (lf 44898955)) (node (lf 10492233063875594) (lf 8949357889481752) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 14114132549) (lf 8953901428043860) (lf 14114132549) (lf 14114132549)) (node (lf 14657821229) (lf 16799269709932) (lf 14657821229) (lf 14657821229))) (node (node (lf 19499129481) (lf 26212335640) (lf 19499129481) (lf 19499129481)) (node (lf 62750351) (lf 27669331996) (lf 62750351) (lf 62750351)) (node (lf 10892384841) (lf 8174200038640648) (lf 10892384841) (lf 10892384841)) (node (lf 17075377129684) (lf 16243076159538) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 19253271209992) (lf 14594749278262) (lf 19253271209992) (lf 19253271209992)) (node (lf 32930883237) (lf 12804388058152) (lf 32930883237) (lf 32930883237)) (node (lf 47643) (lf 16792822016012) (lf 47643) (lf 47643)) (lf 204035))) (node (node (node (lf 51714693) (lf 220469) (lf 51714693) (lf 51714693)) (node (lf 8034429470852228) (lf 12526288923664) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 11197297584796726) (lf 8739492632498230) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 64342693) (lf 22322126886) (lf 64342693) (lf 64342693))) (node (node (lf 4830534739116168196) (lf 199021) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 14641550861) (lf 8951007156935704) (lf 14641550861) (lf 14641550861)) (node (lf 15969948371080) (lf 25276491302) (lf 15969948371080) (lf 15969948371080)) (node (lf 25168269071438) (lf 15968194580516) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 40708755) (lf 42762268) (lf 40708755) (lf 40708755)) (node (lf 10700453749739536) (lf 6344753068134430) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 6128983214008076308) (lf 13074975194120) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 66973367) (lf 32798468176) (lf 66973367) (lf 66973367))) (node (node (lf 7616019) (lf 28496930880) (lf 7616019) (lf 7616019)) (node (lf 10915272581729302) (lf 6415948325611564) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 17209452237978) (lf 16789064443918) (lf 17209452237978) (lf 17209452237978)) (lf 206093))) (node (node (node (lf 43855495) (lf 204101) (lf 43855495) (lf 43855495)) (node (lf 14103629349) (lf 8739762410133520) (lf 14103629349) (lf 14103629349)) (node (lf 102083) (lf 8739493169369146) (lf 102083) (lf 102083)) (node (lf 16267907625) (lf 13080364874800) (lf 16267907625) (lf 16267907625))) (node (node (lf 73231) (lf 214393) (lf 73231) (lf 73231)) (node (lf 31856089765) (lf 13766462820380) (lf 31856089765) (lf 31856089765)) (node (lf 10891856397) (lf 11014210853896) (lf 10891856397) (lf 10891856397)) (node (lf 62247601) (lf 16380511968294) (lf 62247601) (lf 62247601))) (node (node (lf 4974933052512019460) (lf 13424767036446) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5514450355327091730) (lf 12528167971870) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 60951) (lf 12939162560524) (lf 60951) (lf 60951)) (lf 66975475)) (node (node (lf 10069194215795726) (lf 17482178690124) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 47534745) (lf 13766999703596) (lf 47534745) (lf 47534745)) (node (lf 57782432) (lf 11703824700436) (lf 57782432) (lf 57782432)) (lf 214297)))) (node (node (node (node (lf 99973) (lf 207141) (lf 99973) (lf 99973)) (node (lf 20003) (lf 14038120544272) (lf 20003) (lf 20003)) (node (lf 33738290867) (lf 12805998670900) (lf 33738290867) (lf 33738290867)) (node (lf 124647) (lf 13081972341780) (lf 124647) (lf 124647))) (node (node (lf 7047339141565572) (lf 209233) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31319216805) (lf 7470652178059288) (lf 31319216805) (lf 31319216805)) (node (lf 20745735) (lf 17488066179136) (lf 20745735) (lf 20745735)) (node (lf 28087851) (lf 15968461967422) (lf 28087851) (lf 28087851))) (node (node (lf 10876100109) (lf 13425300239376) (lf 10876100109) (lf 10876100109)) (node (lf 50160271) (lf 13768341875740) (lf 50160271) (lf 50160271)) (node (lf 106063) (lf 16376746007560) (lf 106063) (lf 106063)) (node (lf 31779381) (lf 16243075635248) (lf 31779381) (lf 31779381))) (node (node (lf 41758355) (lf 26219675700) (lf 41758355) (lf 41758355)) (node (lf 92725) (lf 8740314044999710) (lf 92725) (lf 92725)) (node (lf 111317) (lf 12942920671244) (lf 111317) (lf 111317)) (lf 17557085609150))) (node (node (node (lf 5511685) (lf 198961) (lf 5511685) (lf 5511685)) (node (lf 24338846373) (lf 6345026066995216) (lf 24338846373) (lf 24338846373)) (node (lf 49637548) (lf 8953897133076532) (lf 49637548) (lf 49637548)) (node (lf 28625445) (lf 13078754262052) (lf 28625445) (lf 28625445))) (node (node (lf 53302923) (lf 207763) (lf 53302923) (lf 53302923)) (node (lf 45438603) (lf 13764315349016) (lf 45438603) (lf 45438603)) (node (lf 5912387943877872708) (lf 28355633160) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62248621) (lf 12941584780324) (lf 62248621) (lf 62248621))) (node (node (lf 23794622089) (lf 14594741413912) (lf 23794622089) (lf 23794622089)) (node (lf 16380783056014) (lf 14045636759580) (lf 16380783056014) (lf 16380783056014)) (node (lf 23100635779088) (lf 6697143594672136) (lf 23100635779088) (lf 23100635779088)) (node (lf 16868812368052) (lf 25550692414) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 42283671) (lf 26221248570) (lf 42283671) (lf 42283671)) (node (lf 64322229) (lf 14178781265960) (lf 64322229) (lf 64322229)) (node (lf 63003) (lf 16786373255180) (lf 63003) (lf 63003)) (lf 208131))) (node (node (node (lf 69127) (lf 212283) (lf 69127) (lf 69127)) (node (lf 10351220159693830) (lf 8738525459543056) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 50165407) (lf 7473267544726582) (lf 50165407) (lf 50165407)) (node (lf 27577895) (lf 16789874468902) (lf 27577895) (lf 27577895))) (node (node (lf 4830535840239196676) (lf 197999) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 14641547789) (lf 11566088993820) (lf 14641547789) (lf 14641547789)) (node (lf 20748875) (lf 49325648) (lf 20748875) (lf 20748875)) (node (lf 66969319) (lf 8175853064191012) (lf 66969319) (lf 66969319))) (node (node (lf 7400970914441363) (lf 26894700572) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 46486161) (lf 11840973199390) (lf 46486161) (lf 46486161)) (node (lf 7755433910044820) (lf 16236078473224) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 31779433) (lf 16799277049964) (lf 31779433) (lf 31779433))) (node (node (lf 41760395) (lf 33337176128) (lf 41760395) (lf 41760395)) (node (lf 64843443) (lf 8738116900775980) (lf 64843443) (lf 64843443)) (node (lf 24422941) (lf 8174200843947022) (lf 24422941) (lf 24422941)) (lf 206095))) (node (node (node (lf 9804456457) (lf 213321) (lf 9804456457) (lf 9804456457)) (node (lf 6587435529) (lf 8951418400057360) (lf 6587435529) (lf 6587435529)) (node (lf 13578312261) (lf 8951424037201978) (lf 13578312261) (lf 13578312261)) (node (lf 65393383) (lf 16241460828208) (lf 65393383) (lf 65393383))) (node (node (lf 9501844199707654) (lf 199555) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 31859235493) (lf 17065010286620) (lf 31859235493) (lf 31859235493)) (node (lf 5984022775292528652) (lf 11015016163336) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62511280) (lf 8387371883595814) (lf 62511280) (lf 62511280))) (node (node (lf 28628560517) (lf 26213908510) (lf 28628560517) (lf 28628560517)) (node (lf 5516420955310408722) (lf 7049677465744414) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 126681) (lf 11428944694284) (lf 126681) (lf 126681)) (lf 65918651)) (node (node (lf 5155429569463331854) (lf 17070927179860) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 24474898584) (lf 17065547169836) (lf 24474898584) (lf 24474898584)) (node (lf 52837) (lf 13078214245396) (lf 52837) (lf 52837)) (lf 211229))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123cece3814487123848617585467e38e05121c48e35b85466ae851669a8cbe1219a8e1389a767f69fd61b890663d8904a12f801a3589abe3199fd1358dfde123cd6e1519aba1459a6a32f84866a384e21cf9f8e6a0844a800803200d806a02a80ba12380b26789ab268388e631b874a6a69ac63589a767f39fa67de86e241a89d627d8f6a6af918e3088d2e3654d630aa9ab231b88e632f8d623538592365882a2759aae1e984ba411904a3d68f62438919a425890a33d86fe2a58eba3828e79358dab26789abe28c89f6358600335b85466ae851669a8cbe1219a8e138873e7e39a8211284ae30a8c623298cb232b9abe6ac9ac62398e0e6a69fd269d933605b8592075882a08c9aae1a887a642184ba7ffcf6a413533711284ae32c9ab23299abe7e39a826788a3227d93365215fd37fc8d3641d91973088f824654d6f1cf9f8e6a0844a1658d6e7f49a7535bcd6e1519f8e3804d6f1cf85961459a6a1219a8e138844a197865a67e9aae03287a612d90464128f5a3d890e24668f5e425918a35b84ae01a80aa02e80b26789ab2683815623982aa00a4d6f1519aba1459a6a32f84866a384e23188ca632c8cae6af9ab26b188e63838cf630886fe3908d6e00289097fbcd7627589f63559ab17f8c38a68c44871cf844a1219a0e02c9fee12b8c2e7f89ed57fec5a27fddf8669d5fe30ac873e7f85ff334d85697fbc48668384e21cf844a7f99a7614585467f69a6a6ae87a27f58cbe7b590623868f5a6b1919a31a8cf63ae9a320e28805352cd463528bad7f5c5967e39fd66a05fdb69d85961389f8e7f69a817fad04647f907d7f8c7e20c244871219a767f89fe71739a997f8c73e1129fe230a8c2e6a688361cd80521645fe31cf844a12b803200d9f861cd8c4a1645fb302a99e200c9f8e6a0844a16e9a9a6af9f7320d9fb1121c73e7e39a8211284867dc9fd316785a26789abe02a8ca612b5f731cf9fd21e884861519aba7e3851669a84e26a0844a7f88c2e3298cb21239f721cc9abe6ac89d60148d3627d856a67890620778f5a08c907e1a85fe31cf9fe26b18c6a32f844a12b803601a80aa02e87326789ab231288e67de89d627d8d966af5fe31128cae38684ae00d8731121c4e21cf859612185161519a6a6ae8cbe7f79abe34d8c6615a90623d6919a33d8eba38f9ac63868e717f7c5fe6a65fd31389f8e6a09fd21659fdb145854669a9aba32f84ba4128f624199fd77e9856a6788d361809abd7f4c73e7f3c4e27e39a8211285161519a6a6ae8cbe12e904a3d890667e999e202a84ae3299abe34d85a215a5fa7056859e1595f8f7e99f8d7f2d04a7f1d20241951d7393909247f91d57f0c2aa1bb5fbf056857634e8d366b08f733799abd209cf72427476b112876a2095fbb23a80ba32c89297edc8ea02e8cb224b5fb335385913f8cf7a3f85faf47f90617eac4ba1bc8a3b41292024254a3328e8b8a28c5fa71799a997e8d1b67e7d17e3eb5f9b47890e97e4ce1a1cd5f8f14d844a7e29ab27e39f927e5df761285f9302c9a0e02a99e201a8036239844a30b8c623268ca632b849a6ae9abe6b189f62a6890a4388f5a41190624619f9269d844234d815a16b8572205887b21e9a997e4c62e18a86226b099fa69a8d3232e80ca10f8c221318e0e1e887326a35f8f14d844a7dd849d7e2c44a02e8cb21295f8347890354cccc7e0228479358d7ba4cc87426959f8212b84a26a08546145932e6ae417f358817e1645f837e09a0e14d84a21278c2a32b80326b185921d29a8e7e1c8366a65f8302c853612753371a28cea4cc84ae329865e37e532f69a8cea1a284f67dd97ba32f932e4cc933600d806a02a80ba02c99e25219ab26838c6e7de9a767dfc65e3805f7b0568fa23d6904641884ba15987a21b788161ca9a8d3e8cfa243881ba0ba89097ddc7766a65f733188ca66af8d3615a9f6f35d906247f91ad209c8261ca872e00d8c2e12b5487678868a67e829608e94857dacbce2cf8bed7d9c44203284bd7d8cfc67d7d21e4055f5b2bc901e47c91617d5c7661ec88057d4d4a639294f97d3c0c632f84bd7d2cf2e2e88a597d1caea0d951074749105696c4f61399a597d0cb522fc5d7710f843a1109d75171c16e17181d57cfc99a2638b1d387cb1e2eb8e1e3178ef23ad5f3b2179f373bf8efa3175f337b984267cbc3be01949b732f84c126bc9b62be89ad355c8ea2ad8caa24c4d533558d522eb5f2b48391457c9cbbe2a89f230f59f1f45291f24015f1b26f89fd7c5dc8214d9cf17c4dafa14d9b057c3cb4e7bf9f0b2e28be97c1c9c22975f032508a657bfc9422975efb3bd8f357bdcbd22fa5ef32708a29488d0164878fe5409d02646092217bbc3b22074843210817a164485325c890229f90e64809135213c8522ea884d7baccba34e8da97b9c33e0ee84257b8cbe20ea8b657b7c3c21065edb1b787512d9c89205c4ad32a08ad22d98aa505cc32a0fc416b05a81722eb5ed70ac87317b4c43a11c5ecf02981d9) (ReplayFast.packedGroup 6 0x784be28e86f943ad33669da02605690e951fc4ae19b80aa51f4fa7110904641884be004856d3dad2023e9401b5ec8f6a6a3801a01480324cd9a6a69d844212184e211285461d79aba12b8cbe30b84ba1e887315eccf6a6a3801a05480324cd9a761108fda112904a3d8906615b8d366af8ca61d784ad3dac01a05480324cd9a761108fda1128f6a4128f62419856e34d9a9a6af8ca67ec4f6b0549f7a00680324cd9a6a69d84423f6848613881ba11284ba12f9f661e887a600599fa6ab821e19b9ac234e856e419906a3d88f6a470909a3698f0e23688161bea02a38384ae32b9ac5006da6a12197b24cd9f8e054801a6a3a02641a8f6a42690663d891c241290623d6919a41f9a6a69d84423f6848613881ba6a084ba12f9f661e887a600599fa6ab821e151866e6ae9ac234e8da61a78f0e23688161be8c063d28cf5809d33669d84423f6856e7f9cd366a685fe6af5fd341a9ffe7d9401b0069a997deda6a5ec8485006c48605480524cd9a761108fda17f9abe34d856e4198f62412801a1e89f79006c5fe6af848611f933669a9a763f684e2112872a1cc88163828e1a6b18c765ec844212f801a7f45f7734e9ac15ecccbe1519ab93d5cf5600a549708e869951fd9e23f681ba7e39a8267e829608e947d4cddfe65ec8d5a7dd949620584861519aba3f6844a164803205b93355ecdf765ec5fef3d780295ecc4861519f8e525881611297b237e8ca635384ae00c85915ecc5d6809549712185467e38e027fb9a8e1d78fda06e865e5259f865ec549767e81ba7e39a82174857a678829608e9495809df8e121854637e5ffb1049a317fbdffa80a84861459a6a7fb87a66ab9fe6809602b121851669a843e06e87861e09ac66838e0e0aa86f9809cfda06e97b220a9a997fbdffa12185466ae851669a8cbe10f8fda13881ba11286f27f086ee3018c1a3839a0e0059ac602c879a1308cae12b904617585d23d69abe67891ae7fb5ffb12184e21459a6a1519aba32f90963d8904a7eac43e12e84be1e980ca6ab865667e4fdb12184e206e9f8e6a0844a1658fda30a8c9a3298cae6ae9abe6b185ba16899e269d9a9a05b85922059ffa20a9a8e6ab8446383851669a8cbe1e99fa93f6cfda6a6602332e8cf53f6c5961128fda01a9fb13f6c5967e39a821128fda6af85ba8084fdb165844a3f6a02367880aa7ec601f23a89332888931806c8e63208a9a2424fdb165a0166838fda6b1879221f601711280b21e384ad3f6c5967e39a821679a761128d4e3f69fb31dd84ad7e5ca1a2838bad3f6df8e6a0859e69d859606e844a00c80ba7ec85926ac9a8e20588e63208a9a1118e0e0aa86fa4248f5a3f690e20bc81a6242448711284861659f961219f8e6a08ca66af85ba6789a9a804c7767f244871219a99803d1fe4244ffb0da8f873e18ff9802d09a4789069801cca638160037f888117f7c66267e5fdb03a8b1d5eec8ea24c532f03c8b1d476d0ee47291d9121c7761219ac606e8d6e6ac8c824cb8ca66af9fca6788a3227d97ba173948669d5fcb11280aa17e849d521cd361109fc94cbc4866b18d6e6ac8c82239844a12884aa17385fa17f806a02c9a766789abe68384420568d3627d8a9a15b890a41891fe43844871128cae1219a9a1e485ce1284f7b3e98d6348090811b8ccae11286e1121ccae11284861b8c786128448732b9f8e1129fde121861602a878612a448769d9fde6af8d36110879217e8d6e6789ab205689f631e932d06ec48635885961b89ac67f781b91b8c73e121844a3de84aa02c9a0e02a99e201a8d621658d6e6ac88e65218c826a685ce17f9a766af86e205689f615b9fae3e84f7b35890ea35885961218ca63de9a766af86e2318873e35b9ab25219fcb05689f64cbcd7646b8f5a418856d358c4861cf9f8e6a0844a128849e32980aa6af932e35844876a6873e7f294861219fd720588697f2c4e25218486205873e11285967f99a767f29a8e145854669a9aba32f9a9a17e85fe6789abe0568d363199f7a15b87a2418872e3d68e1a4669ac638f8cf57f2dfe669d859652184861b79a9a17e85fe6789abe0568d367de5fa7256892d7deda7613885161519a6a6ae8cbe12e9fca15b4f833e091b97dbd1fe411548710f9a6a145844269d873e11294863de8ca617584a1521c4466a3844269d844a1659fb21274f7b7f98d61121c73e7e39a8211284863de8596128849e32980aa6af932f16e99e13dec73e121844a3de8ca67f784a13dec48606e9ac63589fe669d86e26af8c761cf8d6e6ac8f7a43ad9e217e9a993dec15a27d9f6e15c4d6f11280ba32c84a9358dabe1cf9f8e6a0844a7e284a21279ab232680aa6ae99e228c89f6521932e19a8df91b8dabe1cf9f8e6a0844a34c8d366b09a767f99f8a1279ab202a99e228c865e27d948506edabe1cf844a32b84a212a806a02a80ba02c99e26ac9a0e06e8d361b841bb6af8c7a27d88e635d91b246d8f6a3de90ea3eb890a0ba81ba05686e37f99a75)) (q (ReplayFast.packedGroup 6 0x7f887fd7f9c0227f985f26a65fe70069a567f9808a6839a9a1d8887d7f9dfe6809c73e21f9a997f9c01a69582ba7ec9ac6321947e10e847a7fd902e47f90627e19abe0069a5651f881610e9ff17f5dfae40b5fb3115876638687317e1c0226a6875a7dc50f345f90f120fdf6e40b448730b8c4a36542bb51f801a695997e01480360ae84861659a9a20d883e69d85a616a99e26af81e6289ca162898bad121da9a0069a560ac9a0e022947e1c38816008843a65f8fda20d9a76159874e6b19f726af9ff241a91e240d847213888023b38ed26ae848613b9a697dcc5f621f45670069a5610e847a40b91fe418856a1598d3a0579ac219199f951fdfb221c9a99336c0a60c24ab337a8dee6b09abe3308d3221ecf1e369483b16588790e4ccca31740f32528065008c4560069a5610e997e6a0802213884e61409a6a6ae87b633484de010804603c80ee0e4872a1ce873e1d8876630b8c4a3889a0e6b19fce2c7808a321847a3b5903e34a917e2569f3e43c9ab2202c8e62a689050e4da820069a5600884e669a84e21ed84561409aba33484de03b80f2011997e7dc8c2e38887122c78ed62028b5e34a40236a084560069a5610e883a1ed947e2059f8669d859a0e48cda1379a9a14b875a3f6883e6ae9fd63158e0a1c98e1a6b18ab240b91fe41891867de80220579ac219a99f92acc01a695843a65f846e11c874e01a80920209a0e0199ab2678816a2ac83157f5c01a695859a115843a7b59fe66839ac2022866a11c99fa40b815e47f90621594cdb0069a5630f8cda3349ac26ae8c727f94393205997e00b804603c80ee0399fd667e8e2238687122c783926b15f877e1947d7f9c4560069a5610e859a34e856a41a91e240d846e11c873e0229ed66835fd71ed84560119f737ec87315ecc15e7de43930069a56321843a166815e159906a478903611b874e68383920c2547f20e87b61159f725ec804651f5f7320e87b61158c3e7ec872d5ecda8220e87b6115801a695843a137852e6ae8c725ec9a761669a9a1d6872e1ca8e0a38682ba0ad82b26b19a0e022874e11a902e40c91fe480906246190820089ac2199866a6ab842667e815e7de869e5b2c88a22196c9008cd3a32e80215ecc83a5ec87b61949a9a115875a1cb8c4a16485de37e57b31ed8456014947f7ec872920eda6a6a084560069a5610e997e51f91fe40b9a9a1d697b23f6847201a8002001809202280826ac9a0e67888ea0ac830a0c583920dd838a2ac9f7230b8e26388816a2c7806625280ea24a8a122eb883a0f3872a1ec84217dcc2b2115801a695843a7b587361e8881620d84b669d904a7f185653f6c75a0069a563219ac63868fd95ecc4560069a5616585b216685b66789a766af816e7dc4fdb0069a563188c723f69ab924ccc9e0069a5601a809202280826ac9a0e67888ea2ad893151fda6a6a0947e5ec9fb31d69a9951fd062411801a695843a1e8947e12d8c1233080120329ac267e9fd615b9fb17f5c01a695859a7ecc65e69d57b369a9a82115801a69597b21ca9fb20069a56205843a7fd9f8f418904615a8566304801212f57b34189a6a6a0845601482b268397b27e3872e3128e1a6b19fce7f585926a685de7f95ffb2758d757f5c01a695843a1d390624119a763e9856a15b8cc2004815a0579ac212d99e267e9fd66a686067f9cf066af5fd719b9aae22197b57f3c01a6958596166859269d5f8f0069a567e39fb31669ff57e3c8160069a5610e856a7fd57b30069a56418904669a9a8210e8c1212e84be00480ca67e97b22059ff67dec43a16685655ecc2b268380526a084561cb8e263888e1a6b197b26af801a695874e0069a5610e8d2e7de9a7634e859a6b0856619b9aae22188a23cc985d7dec5921779a995eccd3634c9a761979ac151fc01a695843a1e887b669a84e612e533737b9ab943ac7b62004fdb3b38e713d8cd7e3174f5b2ad8e811dac3ca6ac45fb03c84dd121c7b61138e1a3b1873201182b61378ce22c743cb0069a561d087466839ac602d8d55006c4861458019008c56e0088c2106ec3ca0f18065006da9a12184e23f6933669d9a6a7e385466ae8cbe3d88fa63d6907e6a081ba006869d06ec4861388fda4cd9a7669a85466ae8cbe3d88fa63d691ae46685fe17e9abe6788c665218cfa35d9ab225689d67ee401b00681ba1ec876906ec01a1d793367e38fda06e9a7611084866ab867643a9fd67f350eb2258dce5f04f63006875e7e38fda06e9a823d8947e6ab88de5ed4f634cd9fe669d401b69a84861519aba32f933669d84421389a8e43a90663d8904a12e9f661e999fa6ab801a34e866e6b0401b6a39a6a12184e24cd9a761109f8e1519aba32f90ea4198f6241284ba1e99aae7d999fa12f80be47090623d6907e0068fda6a0866e6b086a236a823228f9ffa08b50eb69a84861519aba32f933669d8fda13881ba43a97b22059a9a1dd886d51fd33669d844a34d8d3a6af9ac2329947d5ecc44215a85663068012) (ReplayFast.packedGroup 6 0x1bc909e472905241b85f267e86466b08d3a330801117cc15e03285f215d45270089a8e07a9ac6383801a69587460039aae10e862a188862e67e9a6a6b087a60328cc21bc8a3a13141eb0069a5614981ea31f8c72172d3366af44633018bfe10e904e42684ba11886f1149cc121499ac217d8f71149c0226a3800e6ab82ae69a87a63048c1e34b801a695843a34e8d3269d9abe114862a172893267e80ca131904a4808f5e14988161649a9a054802a0aa9a0e1e5886d149c01a695843a0ab9a6a30480226a3800e6ab87a634e9a7618a99fa03284c641292024258d326af85ca306a0261bc42af188863a7dd9a7507ac00e6ab80226a3801a695843a07a82ae1e887a669a862218e86361479a766b099fa2068cba0579aba15d906a37b91e26af903616a882d0abc2ae6b0863a69a8cbe37a9ab90abcc160039aae0089a8e0069a5610e8cc232e9a6a6ae862218d852669d99fa206815e15d906a478909a1bf86f20aa873e6838ece80041eb0ab9abe17d81ea6b045f70039aae0089a8e0069a5610e862e18e864669d9a6a67e876a1e980ca41a9ffe13141eb0ab9abe0039aae0089a8e0069a5610e85f648090661da9a7618a862267e9a6a03287a607a84c51dac43a20685aa7fc45f7003876a6ab42af0039aae0089a8e0069a5610e8dee6ae82ae69d881a17d9a6a18e86366b099fa057857641992021dad1c221e45f70039aae0089a8e37b9aba24c9a9a17d82ae69d881a0069a5610e87a613b84ba411904a47f920240b906611d9fbe15d874267881520579a0e67e80a6119c27607542af0039aae0089a8e0069a5610e862a188862e67e9a6a6b080ca1e984ee26d81eb4138f1e47891c63694013131801215d400f0069a560ab81ea69d800e16685aa6a09abe18c9a6a13b933507ac2ae0069a56189864a6a084e669a400f0ab801a695843a00391e241a81ea6a084e669a86661989fe1003c2ae13880226a3801a695843a40d904e46384661da863218f864269a99fa6b084ee0328d3a3309aba13187a20039ac63b3882e2009abe1cf893211e400f10e8746383800e11e482f0069a5610e8ece20b476b11990360ab84e20069a566a084e61409a6a6ae86661da8dfd20bc8021cf878a4cc9a0d1dac0226a3801a695843a1da9ac61d1847a022808268399e26a6877a181887d1dac7c20069a5610e8ece24c847a1cf8801119d09a3d982ae13880226a3801a695843a3018c8631c84626b19aba1199a0e0aa86f61e89a9a3b3877e20044670069a563219ac631f9abe3229ab20ab84663028c0210e80b62ad8d562758a22678815a15b907245f8fae06c876a6a0863218f9a6a67e80ca00a878a0a983151dac2ae0069a56139823a7f79a690abc0226a3801a695843a0ab9a6a18c864a19986626a09a766b099fa1668d3a7e1906a41d91e2433903646e846a1cf87421d19a0e6b1865a3188c8a31c866f6ac9aba2ad8ece3a0465b0089a8e0069a5611a87466b18742683843a11c806a02489326ac9abe7fe8d550abc0226a3801a695843a1969a761da9abe31f8d3616a866e1cf87421d19a0e6b182ae1b78376478906a15b8006004847220f84b50ddc43a40d904e11c800212d42af0069a5616a8c7e10e997e7fc9f8e41a91fe478902e413847201a8002024808212f84b66ac99e232d8cbe1e888ea32a8ab63558a1e6ae892e0c68a120c58ece266898e0dd805e0ab8e1d1dada9a1969a760069a5610e876a205882e1669a8218f864267e9ac20578d3a3309fd215d482f6a6876a20c882e205865a69d80226a3801a695843a19b9f8e1d0874647f9a0e6b1902e7e5893211c476b1da866e3e9c73e21c466f1969a760069a5611a9f7240b99fa47f866e3e99ac11dac59621d400f0038c21196c0226a3801a6958452189865a6a09ac23309faa41191fe46b902e1da85b216d99e26a69abe20aa0291dadac20089a8e0069a5610e846a1cf9a9a20a886e6af8c7e34c8d7611c89d6024876921bc5de21b446b0069a5610e846a11b806a024808a0208c7e3219ab268399e26af9ac62888d5580acd4e05b85e21644d6335890317fdcc9e3655f970069a5665f9f9505ec17a2eb41eb1909f760069a5610e863e15b815e67e41e3078803207a5f973228c7e6ac9abe02d9f963555fe732a8e713e9cd3a3e95fe36b099fa7e1cd3a3f65f73032843a7dc84be2ff8c1211b9fd63f65f7310e904641291fe480902e419846e3008fd97d2c0e22c7547f2be8afe7d24fdb057856d3e9ccc23e94ab32f38ac1008c0226a648373048d7517ccc1213142bb23989f624240230ae87b61ec947e1c088160088fda20d9a767e19f726af8ab267885f221f4ab30069a5610e9aae69a9ff24199202470906a4789036020847213b8ab26ae5f870ae947e1c08567165887d0aed47e0069a567e19abe0ae85aa7fd42bb7e19abe0069a560ae9fb26b18c8651f8816008843a7f999e20209a9a1d6883669d8d360568572159906a1d391e2683903611c84e2))) (q (q (ReplayFast.packedGroup 6 0x65f859a69d9a9a1148d4e21085b2678a02a2118a263238d95003c0a6079400b07a80126a080226a3801a695843a1188232002801669a83766ae850231c846a40b91fe4189092461800e1be802600782aa7de9a0e69d86521939ac267e8cba08e8c226788d3205b80a66af9a9a17781d5003c00a0049a820069a560dd9aba140846a40d91e246c9032480908240b91fe46f9092418801669a81ea0039aae0089a8e10e8c1a305856a69d86526b08da61a788967f09a0e002801669a846208c81ea0049a820069a5610e856a69d864e67e823a67880a605b81d607685e22759abe31f8d750ddc3766a645db1608c5d12ed1823fd437700281ea0089a8e0069a5610e83766b18c8638384ba1de9a0e02282aa20b44bb0dd9ac6002801669a8cd211381ea0049a820039aae008997e12e8eca237983e5ed933e3c18d0e6af9f3635f8e2a31744bb0089a8e0dd9ac6383801a6958c86002801669a852e07a880214b8cd20089a8e0069a5610e997e1e887ca1f386f219b909e6ac91ca02486990ddc00a0059a6a14b8cd207a80126a080226a3801a695843a65f877e3b388021e887ca1f3866e6ac8c8a024847a1b9902e00782aa47f9a0e41884ba7de8dfe1949a75002c0226a3801a695873e1d19ac60dd9a6a00287a2176852e3b38801176c01a6959a9a118823207a80126a0800e6ab843a6ae850231c83ca421907e47891fe40d906211c806a00180827de99e269d85da149c16e075400b0dd9a6a0089a8e0069a561d19ac61d09a0e1cf80126a0800e6ab843a002893212e9aba1408c7211c903248090820f244bb327893207a80126a0800e6ab801a6958cd214b8ece34a865a3a08de22569ab22a588de6b088e63228f1e24188ae43d90ce432400b0dd9a6a0089a8e0069a561d19ac6002852e3b3852668c400b0069a566af8c7e0089a8e1d19ac61d09a0e07a80126a0843a6ae850212e91e240d909a468847201a800a02486fe6ac8c1623a8caa2ad9fa633e44bb0049a826ae801a69585020039aae42183cb237869d0ddc0226a3801a69587466b181ea0049a820039aae10e87a6139883a6ae8c7232f837612e91e2411904a46c91fe480902e4258472002809224c86fe6ac9abe3069ffa0f2483b0039aae0049a8223780226a3801a69587466b18ece13987a61d09a0e1cf865a6ac8c8a0dd91e2421869d118c0126a0800e6ab88de11846ef15e887d005c0126a0801a69584e60089a8e0039aae1e981ea10e846a40b91fe411909212d80161bb48332c589a920bc47a1bea00e40b46e733480226a3801a695843a65f87a21f287ce1bb866e4279ab24728c8a1a6d03a11e45270089a8e0069a561cf8742204838a683446307a80126a0800e6ab80226a3801a695843a14999fa1189a6a19a864e6b09a7634e856a419920242086a5118c7a6139869a42191e21188375149c0126a0800e6ab80226a3801a695843a1499a6a1e984e6032869a7fa84b5196ccaa3d6452707a80126a0800e6ab80226a3801a695865a1cf8742683852641f908a47f91ca41890c648997b269d86526b08f1e22b87a268c838a2018eba3d4465b07a80126a0800e6ab80226a3801a695865a6b0865269d815e7de90664809082149465b10e8f1e1a9908641f91e247f903642691be17d847a00286fa3068c1636945f72ff8c02369452700486a66a041eb0039aae0089a8e2069a7607a864e00485260a59a820069a5667885b267e823a17d84e21409aba334865a6af8c7e0209a9a205843a1b986a642191e240d8fa611e46e70039aae00488de6a0466f3259f3e34a465b6ab80226a3881a69d84526a6881635385de210859201084de1f28426512888a52045f70049a820039aae0089a8e2069a7607a864e67e8526678823a0069a5602085b20a59a9a10e85f611c8c7e31c9abe6ae85de14b946117dc0126a0800e6ab80226a3881a69d81ea19399fa14999e208e801a69585f316c85cb40c920242086a1149c00e6ab80226a3881a69d9a9a20585da21d41eb0039aae0089a8e2069a761149a9a20580126a0801a695843a69a87a613981ea67e865e6b08cc212e904647f91ae40b8526678a02a0ab9abe34b8c7e16d8659149c01a69584e60089a8e10e85b2020846a11c873e1d087463188c8a31c9a0e19b9ac507ac0126a0801a6959a6a13980226a3800e6ab87a66a6881a69d881610e81ee032868212d8d5a411904a47f920240b8f5e07a846a1b982ae6788082055847230280290abc45205b85da16441eb114801a69585b27f3816e67840130039aae0089a8e0069a5610e81ea6b187463218e0e00488162069a766a6862a188862e67e9a6a6b080ca1e98cc2131904641291fe480902e42586f600282aa11e9a0e1de8839004c0226a381ea6b18e0e0069a56321874610e852669d801269a863a18d82ae6b099fa057857641a91e240d909a46386fa002802611e8c2216a8cba17240131499a760089a8e07a9ac6383801a69587460039aae10e87a6) (ReplayFast.packedGroup 6 0x3a5933d81ed0be40660733a58fad4cac9962c750170c987a505cc3220ea9a0e0d897b63f987de48797ca4058171463caee4ca8aa32d697fa3469ef6470a0262e1a07255397f22d68bca2a8831e0c883265af97ca10b8e9e1f794820788b1e21f819e25097f6451ca726d74aa30b68b2e2d68a821e9918e38b8fea3b6920e2c4914626988f62a860734708b8e2d69ef65fca0262f287ea10a84325f296be52083aa06781726a0d016487974905ccbe27e9817260088826a060272d68bf94cacaee2d49329414cbca414532b5fe97ee307932a55382da2f2a02623e9ef65fc60270418b262a08aa27c0d1464838fea0d65b7b39286f1447d216460911d4cad7ee2bb97fa2c98a822fe842a10c96be52083aa7bd97f223e819e7c982ea4ca484724e9f1a2608846444533f3bda0254cac7f65ed509321b897d2bbcc1e5ff9092553932a2bb8b3e5fe4aef2bb8b4e5fb4aef0418cee2bb532b424954e81c97fe4ca80225f883b24cf91c22f393365fe533f30797fe424954e5fb810633b8aee3d697f92bbcb3a0b6932648991462bb920e3fa83654cad09220352272ce8e3a4c992263b053272ce8bca4cf50932d5a0725ff93264ca8c1e2fa8b8e2f38bd25fc909221d8bfa10c9482078819e6d79b7a29c9f025fd50935ff8c1e81c8bea2f397fa38e8b2a2f497f22e28bfa10a84325af948207883aa06786f25ed9b7a42497f629c9b7e1d9877e23094496ded7f25fe932a5fb8cee23e8a7a6de9b7632589211bccbca1bc60772c589b181cd7fe3d0980181bd0460d6606b10a8ab5118c42a11860672f883220fc60632ef82da41450b711290b5440d1f2440605f2a082da4149f1e2a85fe37f888e1404d0de404605b041a0572ef82da0d690364146053374a035813c4f21eb5ac32359ac1812d0063fb8359811cd1a37c604310b8bf57f7c1027f75f0337289423cb8f367c08a5a273863e4718d12380603f33b810223e8989007c8d2007603b44890f980dc22a7c060332a08aa180bc19e0f7504f2cd904d809c8c23cc600339087a57fecbbe7fcc2da1e95fe319690d57f7df3e099910247c8fcd5d4cbc65d446f30ba86f17f4c2ea0f64f7700a917e3dd5fcf3238c5d7f0c3220d85fbf06182957eac0fa0da5fa72f888aa05c509325090913f2c65a3f25abf2f19abd454d1824544fd74378fd57e5cfee3f3512348791210dbc096075435b0db8ada0d65f8f10a8bf17deceda41f869d436cfee4365f772a08b2a0ba8e422ef8aa5243ca862435f730678a720985f3f33b8b32040893a29d89856b0cdce3cd5abf06783e56abce9a33f8ed96a3cb1e3b68d1a2555a833a58f3169dda7e77384ea7655a6b2cb918d695c2da0f64ac32a18ac1683cbca0b590c640d83614cfca820b6933d67ec3060be806565fc34a5ecc3c2109575306783d55d3c9c22eb574b3ff83dd518cbbe0b683221e9544b2e38b92215533f38e8aa54cdcbca2ce8e3a3874cb72e48cb5489df2a47a50bf48390bd486ca8223e8a9d42cd21e42c4bf32d58bf1375cdd6471520b24e915b487915a2bc51c73a88eaa31751c32d38be944bd1d244b51bb0b68e3a1e951a303f8369463c2da0d84c1f307974e3d39749461c6de7bb514b2319edd2b0c3022b04c037cd8c01432ca8e2eb4c0322c8856216871e30050c70b583d942dcc9a1284ab32a18ab140ad0de40a509f47c90b53fbd1f23fb509b39287a5425ce9a3a48c5d424cdca296508b3bc8eee317507f2a38eee38a4abb2a18ac1243c90e2ae50672a18ab9418c2b21ca50530ec83d9413c362411c3da40dc65a3fa446b0ea832211a83f1400d2220d84ff70c88931053c3462528b1d052c14a00b814d3ebcdce2358f391a7cd0e1a74fa73a58f733738f2d3d6cbce2fa4c1f30797522d48e963d68f2e3d7cb8e2fa4f5b3078dce5d44f533958e623174e1f0b686f32a086f136fc7022134d571b79e61338cdb2337cdbe3174cb70d28419307cf465d24c1b460900e0f64c130ef820610547a72cb8a821e94c0b4879219301c2360f54c031638c5d2adc8b60d29edd28ec4da1f44a133468e01008c8ba00849b70ed8ee62f8832a1b7889e20790be483901a0fc499b25089b1263d20e48249332f8888a0ed83f122bc19e03f99d121bd146211d20e43f483b47c914920bc77e21f47a72a983621bfd1464838fe91bccaa61b9d14a47c90060f6469f3a58cfe3178ef21a6cdb23cb465b483900117ed01648790d111cc3aa7b8846b0f690164878ffd118c3327b74377024847107ac10a41191fe3e340273388cde2c740233bd801f3ab8f31005dfb2386806231740131138ce217e400b0089a8e0069a5610e997e0049a8207a800a165859a16d85b269d9abe6789a9a1148d4e80a816e2108846289800e683808a1d082aa005801e11d902e47f90921be8e0e7fd9ac5007d97e0049a820069a5600285b66af859a69d9a9a1658452353884216c99e280a88462898c6236540170049a820069a5600285b66af85026ae8596)) (q (ReplayFast.packedGroup 6 0x48caa20489f6a5fe4123584954e04894822a882da85397ee03fa1525ff932683291560c9832240497ca5af90522ad61532a8a0e9853caa2852cb4e2fe614719683d5850c8d2106613f23d89fd84ec8a681957e302b89292adcab65f861373fb91d1830e0c22a961332ee82e23928aa584bc8f60b08abd45bd16e260612b281a1274469009848c2da0d6611f034813d846c8c680f611704f80460c2603f3bd8f31600d12e40857f307b825d405ca2a02b892d3d6c0a6075416b05a81dd2a8c122520954e584843680f97f2078819e83197fa0b690162a897fe3d08f5a60050175fe97f2048948255397ee03f8a7a23e99e26bd9b7602689253d6cbca2d391c23d68b8e5fe801e0b68e3a40597c9842cc5e83cc9ce36d8a5980fd61204894825538bd284497fe3d08bea47098022cf97ee5fe80fe0b6932683291560c990125f2905280f5fbf026813d5fdc0520c251ef30f8e6d262c98a21bc86e2a743430d0a0f1474d01e44a91d145bcaea0da4c130c983692bbc93a29346bf45b919d05cc0a2249412384697f21af8aee05c954e7da97fa1b591ee5fb8a6e5fda0ea5ff96124c991427d7a10a0a7829a03d812283281e60c7832230451ef1b5813234882a20a789ae02b816607941732bb86d610b96be58483aa55383228458bce5fe81727ef97fd05cd612553842e5afa1162f397fa0b68b2e2e381710d3c34e47b611b2f48bf62f4842e5af9612845e1125ff8aee1b583aa55383222fa8b3e5fe9fbf4c9a0ca7c8914203d9f5e7ef83ed844cb522fa610f2be8be97c8cbca0b69f224c9610b07b82165afa1070c883aa0fb610323ea03283fc9fa83ed11a45350932ed88fa424a03183dc33e01960f31c182bd83bccaa24a4e8323e9c5d358c9c229646bf35886be7daa0ea70197fe5fe8e3a758878a39dce8230b8e7583acb522fe4d631af9f6a5fe954e0b696111abded235886ad839c9be29360e32de8a4d837cc727b460db0cf82bd835c8821094d272f182da34960d33dd8c21833cd2226b60cb2ce82da4c9a0c31bf835d1afd61255386be5ffa0c25fea0c72f38b3e2fa5fbf07b9fbd830cbca0b68e3a1e9832210b96bd82fc0ba32c84ad82ecd0615660b726f8a49827d0662ae830624a46bf48086bd7d1c0b624a46bf827961255397fa0b68bbe2cb8aee7fb97f21af81325fb88fa80c914e45591063e19f46260609f5fe80f67fb86be5fc4d2723ea0324558f8669a46bf584954e0b68bbe2cb8aee349a03245091567d7901210b96be0ea83220fb83d607b81861af829580fc0225f84d2723d88fa34997ed7fbcb527bd5fdf0c99a697d3cfee69a4d2734989ad7c9cd6a37d5a5b3258921521cd1a4ccc942269521f02680a22af520f0378b1d2bbd6124638aee480cb463d651ff3278ca247cceda2c489a547bc34201951e327e8a4a448910d3e8c8e63e851d32f6a09d214c8e621451cf29d9fdd11acbe211a4e1f2ef8e1d472ca827c951bf2c9a03d431cbca4314017115801521eccba21e51ab16b94850ddcc8a0dd4fdb10f8fd90aecc7a0ae519313c9a59462c4fa7d3518310e9331437c42a57343f72f883f512dc43e12d46f711186f51bec4461be44bf10f84bd131c43e131456f110856d15cc44215c456b110856915dc44215d49032398901241c8e6241490b23989092aaca822aa446f10e846d11ec43a11e4a4f2f68a4d2a9ca822a94a9f2a08a9d2abca822ab43ff2f883fd0fbcbe20fb43fb2f883f93c8cbde3c84a572f68a55292cbda2924a532f68a5111dc43a11d50af43790ad459d182459500f460900d3d9d1e23d94f974788f9545bd20245b517f4809fed439d20243950334809031033d1d2033511b47491193f4d1d23f4505f474905d3e2d1f23e2517b47c91ed429d1f2429515f483915d444d20e444507b4839079458d21e45850bb48790b9433d0ce473517743391a944fd0ce44f50f743390f53efd17e3ef4f9b45f8f993f7d1ca3f74f5747f8f5545cd1fe46f4fb747f8fb5308d192308516f4628c212e0d17a2e0516b45c8b81459d1762e0516345a8b81457d16e2e04af34598af13e2d1622bc4f7f4578af1033cf8a033402b3df80293dbcf6e00a4f673d98029130c43e1304b430ca83f32f883f1243cb422f5890d82cc3321064b672f88b65418c456418601b023a0197e1c4427e15f931159f9112bc44a12b44ab11284a9248c8ea248492f23a892d38aca8e38a484311488410afca920af44a311284a1129c44a129449f112849d137c44e1374acb2a18ac92afca862af4ac72a18ac5249c8ea249492b23a8929255c8ee255459311485911cdc4561cd473b11587391ccc4561cc472b11587291cbc4561cb5ed71159ed565fc8b665f507f3a8907d80ac45280a417f114817d82bcb4e7bd603f29ea03d82ac34a2328425829c8fa26060a335a8df1827c3ee2de8a4d826c9c228d60970258139824c8d232d60030b8a001823ccca34a608b2f391c1821c9422c74c1330496bd820c4fa75f607f) (ReplayFast.packedGroup 6 0x8f0cdc636e8c5d8efd78638e97818eec456114885d2ffc0ca2ff518b10f9189871c28687163b700e81e58bbc0aa8bb63b3326a3af02a84a58eace0e1be63a70eda0658e8cc9a152a37b02784a514cc5328de639f0428f9a40f639b20588d98e5ccd2137639303680d219e61ab15fa1a98e3c3b24cd638b5c888fa5c5634f8d397298e1c8a662063837e1906a7e0918146acc7a46a637f38382aa1bd637b334a37703684dd8dcc08211e636f1d788558dacd3235d63672919ee98d8c0c2042633f4098f2120fc83e8cf635f19487d188ac89a225888e5ba41ab88a81a98d6c8a65e2635722a88a25be63533d196018cdc0c68cd634f22798e98d2cd3a15b634732e8cf98d0c232076633f032a3358cec89e22197295dcc89a5dc633733084bd8ccc75e2174f973e590858cbc4be8caccfa8c9d1764165feb2d68b6205153df01d9ed13dec6a23de81b12ffc6a27fa84bd20dcbfe20d4b433b9889e2f283aa2d0901a19690be26383de20885ae3c253db4f793da019632338687318aac09609ba2a9370cdc22538a598c7cbd62708d862468a298c6c99e32580a224b425f29c825d8c5caa67c797518c4cb1626583a585fcb2685f630f3238c9e3b6630b6cf9d9216f9e3d8c1c0a2325899e24a5d7b17480aa0795a5f1ce879d692c0560755a47692850213d850a6915a4b692850613b9a5d692dd7a6925d0b71d9c9e13b9d098c0c38e0c462ff76a85a66d762db8bfa2da6cd85aa6ca62db16ba2d98bfdb6676c85a678762fb00b80460c362f77a19e0e16b9b558bcc38604e62ef32984a5765c4ee13d9d958bac08a02480826bc62e706782698b8ccae12862df76a9b5e16c9e358b6c5be76362d702a849d8b4d7be1b797e58b3cfea19683d18b2d15642b87558b1c5aa7025d7b13e9d7942ac53a1274c1b1d48c1a42a62c301483152dbcca612843e702983150f8cbc606983e10f4c3d22db83e58afccca3ad62bb269855626a62b76db8ebe6d862b334889998abc0ae8aac16607662a705b81d98a8c0b22b2629f02c80ba2af629b3418dc63804b73408912e4078be207e893a3e28b72293614785190198a3cb3e2f380b63869ed68a362973868c9e39c62931cb8e263888f318a3ce7232a8abd02dcaba41982b202d83098a2cb8e2e488598a1cdce3ce8f362bf8eaa2e38abe2ae8caa42249d327480658a0ca662988b162e9842589fc0a602b8abd7cbcc8e156434789a842210783467cb627b4718f39375cf323758f3589dcc2e1cb62732e88a2989bc3c21074fbb4398fb9833c132833626b0ee833e10660db0eea0d91e9c2d61e9626733e810a898cf9a469625f02581d988bc2e288b625b15e884d895c3c61cc47a72ef87a5884c32688462530b8952183dc34683d58373929835400c2da2cb83aa400624f23e819e85e624b2f69209891cdce37d62434408ebe25f623f2f48bf5489ce8a489623b2d389b12bcd1062bc5ff32ef83267fc62370eaa06588ccb3a03f8c11426c2e242661d387483fd85fcbb623ea17d88bcbba1e950030ca90022d051532a991521d4622b7e08fa9889d1527b651e7479a22a8899e0988ac59a16c9b35889c5a66cf51e776491e6763622316685b678751fb16a9e3d479c59e6ca4ad302c896732b84ad257ca8225791424559f2a4568f8647a83662598ec12aac322400a065257ca822b48aaa47983663f98f8645691fa25751e7258897645691e63b0621f2ed8aa5333ccce3328b1d886cbb6281a0fa2a943630c98361885c8fa80c62130c896f1426cbba426620f23ea179882c57a216515345490a9881c3b22f283dd880dace67b824e6e561bf86f89a587fcdce3ce61f30c8a1f246361fb411835d87dd00e430431b03e83590c4c31a00d831187cdf4e40761ef2d68d1a269509b0c9909987ac71e1c08e7d301c3220ea8b2e0b68bbe8308aa645091567d7901230183ed879d1623ff61032c9a101488dfde4889fa5878c0aa07561df05d8065876c22a29a61d73748e01874d80229561cf3488e05872cdd229861c7036a095870cce23cb61bf02897b986ec8f22eb61b73739ef9257c95e3b04267040826586cc8fa7a461af331908986ac4d601961a702a84ad868cc2243c89012a8c1fa2a88a51867c58e216425f07e825d84ec1fa0fb518f0eda139048c1222d58bfa831918d866cca224a61973a28ec1864c8fa0ba91c9863cb567bd61733cb8f32366888285c8a557e9c3aa7e9618b07b84150fcc3aa0fc61872558b1d860c1fa2bb617f2a7a0fa282617b2ed9f1a83e8a9d85dcee6458617344c902a0fd57ff39282ea71557fb3ff9f5e448948352083ed5eddf5e0fd56bf30f8e71584ccaa248518f048961246397fa10a96be0ea87fa1fb97fe5ed8b2a6de616f05981d53cfcef63cf616b2508a59859c9be45861633a48e29857c0ae249615b24ea0b5855c92e3288a35854c426087c21e0888065853ce963cb57ef1c78e295f2ccb25ee554f1b58e05520caea2934ab722783b62d04aa32de83ed)))) (q (q (q (ReplayFast.packedGroup 6 0x2308f3d5e4c5ba6ca547351c80fe5e460e302c84ad6f3cc9e39f491b259891a12b46b715e86b61855adb6b6824e6f3579751d80fe5e54e472a48a8e1cc4e3334689ad308ce323918c212bad1227d781fa0fe83f62baa0e1974cc9637e65cf0a089ad971cd12971647302aa471972cb021f465c73408c5d970cd7228161bb2a2a1b996fcd8e28d50ef3f790ed96ec6921a58c1d96dcd9a380631f2a189c2370a31d96cc1ee87265af2708dc27bc8d8635e90c996ac9c287265a7439919d2a8c1fa295caa22ba8a5593ec9c285a631f8c7a4f9244c9c2370894283c90ca36189127bc50cb3179f3643265a326f948307e9481967cd0226b659b2538b1d409d0260ff659741f8ce128ec8b228e65930b68aa5963d8e222798a1962c03a0178309278c9e24b5658732897b9960c5aa732446f31f846d95fccb224b5773222977195ec0b212743c70bd83c595dc892226964595cc32a22483f994fc6b694f656f115844e1f4644b226a44994bc70294b656b13ca335959df5e24c65631158452213655f0868dd2299655b36386d2187498324e8a6e260655719fa55303984dd162c58a1a1654f3288c9e419654b029830d951c47e1b2861d950c47e15e886618364ab2c48afe348a4a984fc9be84f5f4b03a9f4981ee07a208653f15e860994ec19e23e91c9943c3aa472470f2549f050f1c3c61c361578558a2d7e8cbc606983dd7d8df620fd516706c9fa235d4acb219a50d246c91a2b250c345990c194dc1ee0fd653306683dd94bc8b294ac86689664a723ea4a68564dcb51f8dca2e28b8e2968b123cb615b29ba159949c9be84989fd903cbd29038d61931cdce93157b75ed90d1948c32288b5fe72af9fe62ae57fb07e89be5fe83dd947c3aa0c88b3a683651b2ca8e429416517067a12a80b651323d89ad943c57a8a265070ea86f1609c88a22498258e1c8aa8e164a7929a505942c8fa94164f726fa4f5941cb2a2ed8a9d04dc1368ac580307e89be6006473174a47122eceae22e8f3d940cca224844cb1328559600c3fa600a4f593fca727c664fb7cd8bad2b9c1fa26f8bc22f883b62228ee60fd83ee4068ae645764f729c8a4d860ca7a26fa18193cc7ba2c761b7230a1b52accb3e2ac64ef2d3894226a64eb11f880d939c49618340f323b80f1938ca7a09a42633f18261937c2c28f364db2cfa27e83b61bf2508b4e86fa445935cca232389a5934cd9a29664cf3ab88ce87f64cb1b08dd237e5f637d8826151fcdca51f8be990cc4ca1b0a4310fbcbe20fb64c73ab8f2d0fbc9be07e8a7291083ee2b7a4c3457901992fcee23b998e992ecdce19e64b726f92d592cd0f224164af157860992ac13226c64a744b914d928c1060da649f02aa46d5afcc265af5d8700984dd54fcc423158eb69094c4f3158c4e23c9d85506d53e04094195f2c0ba5f2649b1e0a49702c84a90acc2b21cd60ef2cf8ab283ba3cd2dacd4e1644a0b11284521824a032808b6a282649311f86091d8c2b21d88731923cca612a648b07e8a4d921c0d204e648332b85ea8eb647f32a80ae5ee647b3ab8f394bbcbe24bb64772e2a16991cc16e077646f32b84a991ac4ea1d564673278e6d918cdd20868a61917c57a19d645b32ca1a5915c49218761ab1a0a1aa19f57f303d97f1914cd720688a05913d21e0e9644b224888a624622b88aa4065c464472d38999910c9be07e83ee6008a4d90fce2e1e7643b1cd87d1605d6c660581fa52364373418d16422643337388ce1a0642f38f8e3a615642b7a19e1e2069e6d909c8ee2a28b1d8b2c1c207280651c3c70e0cb621f8b2a21d908cc2a30e8d290cbc32e0af5ae76b999ce13c9ae9907de327918a9a70b6407222a405906c0d202581414b5ca822ed915d4a7d2d24b580654a6d29e4a68065905cb322f088fa38e886f21b897d85dcdd285a52ef0eda1754bad2ea4bb8065046c33604683a589bc8be89b5edf22f9edd107c4221078b022e48bed223c88e2219645904c34a2328421903cafa2fb640b2fb8afa2c08a5e2e98415885cbb68856407221888e5bd622f392a22d80bcbc680b50932c9909147fcc8e47f61972cea1958d5c8968d562f3026a2f18c4cafa8c451fb16691f9304cb3a30461c7148a1c575ec16e75e50ab02790a9850c34a85061332cba1310ddc43a0dd42bb02182b98f3cb3e8f34ad31e68ad146ecbca46e49d32998a6225489d1478c9be47864032a288ee2d88e962c763ff2cf8bce41963fb23a8c5630c8b4a2af90660c08e71761cf022eb5a872c98b325005a6f14e84a5691da466a1919276184fe69b62ff8bf9e158fdc45a8b65af30679af18f8ceae8f85dd323a88ee04b8b5e26a5d9b29ba1b16a1da466a19d9a13a9dd187bc8ea23ba1ed8fcc53e8ec63ef0ec8e1d8facb462af63e72d88a8a23b8e9e8f8c33a2c763df0ba8bbe11c63db4e788fa4ed63d74fb93d623e94098f4cd9a33a8df58f3cbce2af63cb219857a1258609387cb2e38763c75e296b222a9765807c0ae328a01d) (ReplayFast.packedGroup 6 0x3b094890abc5be16a9afe0bc9c9509fceca332816a72a8dee72d8cea08c827e0a19afe37a86d215ca3a216f9c69049c63e1908125063c55214b9c9905ac99e8c2415320f8475049c5f21558eca17187c605a880e0e38396200873e1dd877e1d682ae256899e049884219e8dee10e867a37b82ba0549c8a3c19c91054c08e239867a1ae9d76322818e0549d6e7439cda72d9d6a6ea8e0e0aa80ca3308d3a057a0d1054c82a322808e16a8d363de902e40f9fae43c856e240815227581dd0aedbe602482b9210c6262108dfd0aedb826fa867a6fb8dee0ae9c090abc5f205a87c63b28556200875a1df87761cf880e0e5838e1718cca9088d2a8c290f630b8c623238eb6230818e02582ae19e86ba0754f7b16a918120acf06738443b7209d4e6e89c0272a9cd202282bb16a8439063c2ba0639b250aedae20ae86260639d6e7389bae7249cbe16f84390aeda5e0ae823a6ea8f066eb45f31558eca17187c605a880e0e38396200873e1dd877e1d68cca08c812e1b1a42234aa30a19e8c62323882a0ab82bb6b89a5e0639c3a7249b2617c85b213982ba72d45f33de85f211d5c3b6c49c826e89d5272a85b233084e62ff418f6b88f067229d0e7539c0a72d9baa6c782aa032818d697dd023c19cfd692cf4e51050f70108032050484320a84522c68c8e1778d4e1648842016841647188d905ac7c63b28cca155816a3238d2a20383968524fdb175a3a13dbdc7a73a84e67284f273c99c1676e874a7674f273c99c3a1d19c553c9c74e1d09e75384c23e6c14b0b010803204e416b1f18eca155880e05a87c61718eca33285560e38b0a9088d2a30b8c9a3248eb623088021e7873a011805200d81421b1861e16486792c2c99e0e5838e05a87c61718eca15588021cf8dfe18986ba8e89ae271ea3f67329b9e7289d2a10ecc7e11e902e7eb8d363f6416b37f87c63b2855610e880e200838e1ae82860258cca8e8890a3ad88c23c9816a2c2814234a80463249a5d2c2c90a692a5c601681d505acb0a3598b8a2718169242ce12388879d171c7ce14c443b0a182f302585c5065c3a22688149063c74e2a6843a32088e6925847a063802a3db90f63f7a01a06982f1063c18e065890a0bc64972a688e640b903a40f8f563f790f20bc819280642ef0aa82ed91bce0e1bd5073321874e02284753efc15e7e182023ef90718abe2ae8aa89a9913cbaa10963eb2358dde08aa2818c2cc9634a630310c8bf1468cb364684aa33748dfd0eec3ba105426307e8aa20985f037c0a2158bac2e27c0a13143bd1227d783aa968490b43b89097b5c7b21ca47731dc9ed57ddc8c60f0a03e7be8b1a1978425781e48e185849d4d3e4024d35e030279dff32684a90bfcb4a0bfa44d77bce1a1cb43ff0ed832a22783fd762c79a9255bc331b918a24090e64125bb37dd82ea6e1d15640483d15e4e30a5e451b70408a7a006516710ba1492b0cb4a2b04d5f35785913eccbba9784e7339fa3ea39c457331e916615582ba0278c9a77e84aa1dd878277b9df10aec55631e89f6021857234c8d7646c91b67e09f9a7e782ba06c81be2a581566ec847a1cf82ea8c09b8515ccc7a27d80866f08faa3ec9f9a1cf82ba2408e4a25685727814fb33ea8fb27e08f8211e8d7634c9d8977bcc7a27d808677b91b246d9f9a7e7a01a06c81566e15def35d8d3277b5dfb1e1a46d706c7761275bc377f9bc202189f66efc15606c51677809bbe77e8d32055808627d91656cbc0ca12f4f7b71c8f7a7225ae38ba9c1a6b8808e6cb5c1b01f8086706630b97ca30a16c9b6597cc5be16d9b3d5e4ddb25e4a3093dedb8e7209afa05585ba27d8f7997bdc926f98a9a7204027009a185902ce8e1eb56bf0b584692a1ca862a38e7d085c216902842e2e28b922978b161054fa32dd83fd173c33210a842115ccece32496be34a456b34e8569062c03600b873230f84dd043c73e02e9cf223980aa6c1809e68880b26fc806a111874a0aa9d0273a8cae0629cc2056810e128859617f9cfe34d8fa27eb8f5615c80c2031881a6e59c9a1989ced043c0aa6c1873e02c9bf273a874a7408cae0629cc205680ba73c809e688806a1388546145a5ee73e9c9a3e390e225d8c6e031810e0b88905062c0b26fc82aa11180ba73c80aa6c1809e688806a17384a213885461459cfa726897631b8cbe03184be239904a41590e645f8f9a240818a04265ef02e9cf2239809e68880b26fc806a11182aa3d585160319c993e8cc7a27d8fa101bc06e31989f697ac97624065e70ba9aed978c2da11a644b3ab8dde2338f392a8d1227d78aa1099c6960994a5707e9f5e4488aea2208f3a3668a5588ae44a88a640b10ba40947fcb5a47f57ef3a997ed885cb26885641b09ba419046cb5e0465a8f6ab9a8d257cb3625763172efa3153e8c0863e84b7329d8b71262cb262624d272cb8d25864cb2686460c32cba0c1211ca6e211485301e88511dbc76e977ce1a39f65db224889a63365d72d68d1a3b6a4aa1ff4f3f)) (q (ReplayFast.packedGroup 6 0x7d783f15fec43220955972cc8e3a8834ac33998ac153fdfe20f754fb0ea819e29c97f9538d0ee3ff4e533948e5e33845fb23885fa3fd54d3084a26d51ccc963b6541b3098cc639f8ed94cadf4e40151fb2c489a947dcb5a26c51db32b9d89475cc6e97a51b30f08ef6231885946bc4be8c98cf546ac47a37c51837da838a2ac511f90093c543ac2da0419f0105ec17e353817a16450ab220a1fd41bc892222988d417c456114886140eca8e1cd4fdf39299553efce3e392973d3eedb0608d9a213e8dd9677343370cd920d3dedf5238e88293ade42e64d8e4a6164e87113845219e4e7b2ec8be9391cf4e0484db736da22247e9e0936ddd9276c85a276343bf0ef841514fc53e42d498b29e88fa2624daf36da16935dc93a29d81fa8744ccb0ea9b7a2c38ada9598ffd2c3cbbe7f449d310a8825267c52e8e5496b0e7837e2c745e717990a9210c3b28818822061a4ad20ac66e53447cb4478f091f1cee67bb466f3d18f4e53f94fa154cdce15445732f8912a44c8f8a40a8fa115ac42a2d5a0922fb4553853850f2e3a11111ec69e3bba14d0d1cb0e2a48b961098a2a28d80ae08742f32d48e963b642bb3618c5d0abcbce487a0ed09fc2e27c041df239a1a1063ce963ce416b05a947204180fa538416b5069595046cc9624b410f27a897224040ef063816a0438572143855219b827e1f180ee0468cd23b38ed61f2874e74587b610e411b03b873e04690ea71d411b1cf87c6334874e20488020ce87b67458c920ae8d2903bc636334844e210882a14ca39618c862218e802e010804601380ee200811a0d18d2a8c286c61aea1fe3188c92274880e0e98b4a0ab81de71f9a16720a5ee7218f1e25c9949077c08a07785aa732875a73141df34c8d6a11e812240b90427eb8f8235d89d607782f2901856a6e48f1e60542af7239cde68f9d727549d5e16a89720ab482b18d87b671d9b9a188863a20a48431f186363348ed6188863a10e87b671d9b9a20adcc674485aa8e0427f19b9c9e09f9ca21d68812209cb562fe42bb2d7a3122c742af31f808a0ab82b919bc55215c866e20a476b2a6880a4768e4d19bc66e1f187691f2c43a1ed9c751f1ca922a38b9a2e7999e1ed8632391873a188875a216476b3b58cd210e87b637b9d0d19bc6363348dee7229d0e6689baa02287b61f285328e5866e68e862218e804602f9d5a7539cda75a9fb225c8246322815e2919d6e0808fba202455315c9be66fd9bea1ed85521f1450f063816a04385721439be66fa876a1f1cdee702476b15487c26ff8c7e6618cd21f2862218e9bee70385aa1da90763e087c63b38f0670447c7661866e7019c0227aa369154c6366e085328e599fe188863a02f9bee70385aa70182462918fbd143c18e05a810e15c87c614388262108cd21544827143884218d8cd20aa844625a99a67249bae1f2866e0228c7e75588e675889ea2099a42030897224090e23d5815e1889ce1209c5321f08622209496b3c1850d1f2cb021f28439210cece18c86223c188272099c927519ce23de9fd61da48271d0874a724450f209850d20fdd1a2069cc9209c6360aa8c923239d6e7229baa1d38e0e18c862218e9d427369d6a34e815e206857680286f9143ccd20aa8dee722874214386366ea99a23348ece3b59d6e10e87a21f0a46e7508826188863a41b9cda75a8d3a057881a15d47c704387c620acdee72d47c7043818e05a9ca215c9c6a1d086da09f8f0672f8c921df880220487a20d5833a1f487c63de862672547c71d0808a0aa902e40ea00e3f786f60bb8e0a2a58e7909fcece09f418b06284a915ccc9a1f1857272847c71798776128457337b862232686ba1289f8a8ec877615c45f3334843915cdd1e74a9cca46a9b090bcdd427339b0e46a9d35043c16a0639bf272682f215c85f21ed810e73945f33348c9a34a84de046c11a203410f326810e334857234a895a66687a21f2866e17c89a24ca410f1cf810e12a45f373c808e0aa85f21e19d0291b8c822a6a4b242845f36889cf673c84aa12880aa6c182a209489ee52785c73638a3115cccd26668eba3b38ed6740843a1e887b61f79ce635b874a0aa8e0e73ca46e3208a9a47542f37268cd26669bf205a818e71c808a0bc8ece3b59d02321874e10e87a21ed87de73982aa91ba00e40b847a165887e73a443b00484de03b8b1d0bcdbf271c9c9a334816a063843a13782f2203443b334999a1e887ca1ed866e7399cf210e9d02154cc92143e14a34a443b32282aa1d0808a2a6a46e428a00e43c902e806890611e895a35c8d2a3239cfd0bcc11a34a8c923239a5d05ac18e2bf8b1a3b2816a1f385c60e9880d0abd03e2a6a4b105aceca2c68afe0639c9a37b9cb605a83a60ab42bb1d391810abdca2204877e09fcf0672f416b7269bea37a818e3328eca7268dee72d9cba34c8126729816a72a808e09f8c7a03d8e8633a86ba72ba3a227a8f1e71a82ae8da8c1e46b91b214391727e6905e36b890280691f629d896a) (ReplayFast.packedGroup 6 0x3b846601a9c728049b0501ac46601b806a804800e01b846601a8c7a16b8d3635a85961dd9d5612785e66c980b26749ade1e390e27db91724629afe18c863a6c3887a6c8406b00385ae03b85966be806a71a808e0aa863218e9c7e72381de27a9c85077cc7a07789010aac07a6858286078408f03b800e16b9afa01a9c6a31e89d618c863a71f9c8e077890201e808e6859be60e3a1c5077cd36438917221e406b03b806a68584fa0bb406b01a8cbe03b800e16b9afa1198cea01b8c7a34d85960a180961e49b8e07881d62758b0a077838e6f941df032815e12c88e611081de2408e0a4389f6e3d59f6613182a60aa9d0a1e8875a1cc451f85b9b8d01ac0ee00385ae6be8466165806a01e808e6859be60a181d60e38b09119c00e03b846601e851e148854e685452314d851f1689c72144c542688446700385a203b846632f853a14d80ee1198cbe147446700385a203b8512119852214edc721459c99148c53603b8512119851f1479c69144c4e21da8c7a00385ae03b85967d9853a46791a64398f9a24089d61598522030810a08c880a14481e26be480b0789afd159c4e200385a203b9c727269cb614682328d89a2114ec4e215945231489a1a1449a15148c52214e9c691dacc7a8ca446713882ee00385ae16880ee16584661da853a6be9b8e1e4c0960a1a16d1dac59671c9b066e5809e31f44671659a1668899d267b80aa119456731e8cf901bc00e16880ee71e9cea14d806d0bbccbe25d8c7a049e32a462406f35a80ee71e9cce02a800e1689cea31e8596127a3b2920873e7499d3201b9bfa023875e7418e0e049895a3af8769049cebe383808e2a68c7a0498e4e25d91de6898fe20a182ee0d58149049c08e31e878e1da90f230591a633c406f16580aa159400f73281267348c7a01b80ee71b8d6a1658776755879215085361519a1e72a9cd646b9b1e00399951e4dce21dd8c7a256849e7f284a200b803602c809e6c08c2630b8c9a6fb9a1e27d9cd62a6878e4389f6e8038c76738879213e9c9613787a21eda37e73147935d6890e5d7400f4679bee02a800d1e3c08e202412703b9c6e02e859632c879212b406f03b9c6e1e3853601b400f439800d01bc78e03b9c6e35a859601b9cd614fa3b2049406f03b9c6e165806e241c0b2159c782127406f1599a1e03b9c6e1659f8a734897635a9bee2419cce6c089f601b90e27db9c1a00d87768b884a27388c2e2a6891a31dc74a73187321e887b672580c632f84fa130491b61998622f59c0d241c0aa12787931dd9cc91e3c0ee71b8d6a1659caa6c780aa7329c1a16580ee71b8d6a72a9b1e02a9cca1e49ce231d8566687891a805878e3268cb27359cd2730800f01e897624191d62a589d60c58052003491b16580ee71b8d6a72a9b1e02a9cca1599a1e6fb91ae7349fba95f8a1e1dd891946bc59603b9c6e35a9caa6c780aa73287927388c7646b9cc343c91a66655b93326a1a5665c4e214585467259cd632f897633e51af01c859603b9c6e35a9caa6c780aa73287927388c7620289761519cd5159c0ee71b9cca150856531fc26e85b4567165809e70641271dd9ccd03bcd6a66585b631f85aa16f9cc26c0856668780960a1854e1a180ee050814a90680be03780da0e383a22c79c96754808a0499d4e13b8cbe12f91ae4128eba40c84761cf874220087be731412737a812503bc096730828616580ee0754687035838204e40ef2569cc2153828666581662c29b920e0838e0e880ee7579d4d03bcdea26580ee2c784b2049c1261a15d5f33a9d5e72584ee32f80ca8cb5d5f18e8df1756c13e751c04207559a3025907343d81d5159c59635a9d4616d85aa7569d5e754882e668874e41c902e80385661d69cc6758881621d456735a85667515d630aaa3a9757c59635a9d5e7515d5b7569d5f1de887d756c50613a80ee73544670598465755c5968b88cae8699d5614d9ca9755c5366c75ccf7339b09668dce216a9d6d665d99616a99a1754e2c66fb5d4f73585aa7595d479609d29750ccbe46b5a6f0279a6d745c0a28665d1331a8ebe33c5d0f2c48ed9537c9ee09494dd740ceda3a78e921cc5cff73285a671e5ce73128e7d737ca9a5a3d68e068882972fdcbe06681a25a45cdb14d9f89733dd2a16b9cc972fd4ee069944172ec59e7325cb772b9cc26c185a671c9cea165877621f5caf16581e11e4c7922595cab72a85ba16b9cc172adcda1679cfd6c7db066c785a26c05bff10b9bfd727c21e7cc5c8b0c08ab1436d0da2385c3b1ac8609704cb4e7c2a1696eadbaa8855c0f02ea2a1702e1422ea801d6ffc2129045003224900111acbbe0b6888a11a5bf726fa4516fcce967de5beb22f84616ebc2da80c5bab45091228565ba33a5a03d6e6c3223495b832f38b3e399a3fe51ca09d683c3220ea9a0d697cbbe9645a4381283d167fc2da2cba315097c19e43b8fc609759a722f97b1667c04207643d72ef82da0f5599b2f1819e93f59873a5a119605c0fe81543f3))) (q (q (ReplayFast.packedGroup 6 0x2f68a8211a8bba2e09fee26f92c5243c8ea00f80628f3890e8ff527b0ea90467f04b473a794e12b1cb463998ac524cd2ce4e9934649e8f463d393fa4fd932e3a58b52538831e4da8ffe7d793f24e189323eb93094fcc02284688794dacbca41483da4e183aa84693094d1d3464fe8f464e953474e993460cca4023d393f54d1c8ee2a28b568f8936a4b393a623a930a4d193f28f382c22f284714d1d3a623b8a8a2d5a3e24da92ce4c2a3de4d196161fd93f5585cf4e4e9560f2d28abd582c3c286e56078f3878a8ff554b2f3a3f9538cb52909454b1529e01523ce9e0d2a42551fcb266de532f23a82c20b6a3ce4fc532b07e8fc67dc51df069819a53c4f633628f6134cd0ce41d42ab34c82a9475cb523b6476f32b876d46bc54277e51a726f91623ffa02d3d5cbda26f91623d551971838de2691517308e99d143cddfa3b650e724e88fa26f898280e8a4d27fd11a27f4af324e8af226050b30ec8b3623e819e0b691c942bc43e330919541ce27612a506369384f275f504b3478e052dccb722ad500308aa5a93f8ce662ac4fc307b997d097ca720974f574438a05393c3327b74e4767881726dd4db32dc8f8a2dda13936ac3aa538975135dc8d291e4d670679a41355d15a450a50934dc1fa29d893a0c8a13646849678a7896533ccbbe6954c7f2f1819e0ea9a822d94c77012805608b8e85009d32e009486f2c988fa29b893a21b4c67018803e0c2a0ed307d14245590b242ba46a90247733868771305cb8e3594bd740d835d27ac09a84549b70599ecd264e24244a498b4caa061246cdb2359490f399830921ec04e01883529094277392827521acb262a942033a5818e86b8f3101bc202154806d20bc42e83a43370e583820cda026861481b23e8845202c4fe71a47cf1409d811e4c3b62aa406f0488f4601b41df10ca0e903bc326468406f586806e831981d01bc06e08080ee1e496c60ea8b527bd98126028c1e2c990ea6de81dd1e4cb527bd98126028c1e586a0c660790ea274955503bc12282b806e30780ee4598f46604961a523819e85291c210a8bce555981e0b680fa69040ef3d182025b187925f787de1fa95560c891c22f380ed1e4c2024708bce586981e8f79002077c1de1fd95551e3c3267ea476b2f5a31d18ecbca5af45e73248e6e159cc3e34a451f0408565080c51e080806e209880d147c1221478f4e585451f01b8202203839e048843210a9ef614783aa3d397da522980e7b885772f1819e6a045672ed898914ec0fa81b42875ed88e1080c122933828501bc06e04887e608082873d18285080e4ce01bc1223d1820204887fa01ba1b60a1451f3d396c1131c3aa35d44672f194f901bc20204887fa01b82873d3982101bc06e08087ee1fe812221a82868a48f4e5f9a2d22219e610a1cf4e5f6420301b82861fc8b52131820211997ae552960a5f197de0b5818e3a58d9a3cc90522e38ffe7bd947e47091225f497d685697cd119c2861fc806e04884c6080886a1199606583851e58644670a187f201b8122131820221a84665f097ea22186de798906255585230b59c3d147e292144c88635542036e897de0809555131cf46048427f03f827d0a1ce465f695520c9a0c660681223d1982258582da4009a6a5b08fea0a1865a522a0620f497e6067a11a6038afe7bd44b37f79036818446701b838f373818d0bbc3aa2aa4287831981a10b916688f9806349980d09dc2e2889a131080c32683180ed077cf465f0406f01b87ee1fe87e20488f463d398225f697be86d88d65f989b65b0406f01b87f21f981223d181de8318201077c1de5554203077981e5f0909a5f741df3a58b5234786c27bd8dce8538df6351a30e36540ef607a22e5f0408f256a502766406f0488f463d39552608a1b623597e65b0a0c6606846a585406b32597e1003c06a00385ae16880ee165806e71e9d1e7369ce901bc06e0239b127c49f89023c7768699fca32c9f1501bc06e71c9afa7209c8607780ae664808e685854e1a1820271a80da87181420e889922c787ce761420315387926e380ae1a18c6634d82024668276256907109dc0ca32f815e23a8276131904a4169fc643385768d99c8e1909c7e744881a7249c7632a8456386a3c109dccbe33c8eba15387a2200877e7449c91080db8e0328cbe0579f6e7eb91721318576080a36672342032058dce1909c7e108a3568ce408f07780ae319808e147412732e8125023c0f607b815e030824602341df31982320a182766859b8e721815e030808f0239c8e2919eea0778201023da166e3897a023863a71a408f32f84fa33ea3267d9406f01b808d0aaccc2291820236a81df4338fc101bc7760779cf29169b0501ac00e16b85a203b859601b806a02387760779b066e49cf9077c77614d853e7f29b19023cf0620b9c9101ac06e00385ae16880ee165806a256897625b808e1dd81de7f2849e02799d1077c536144408f71c9afa685808e15399a1023c28668c406b01b800e16b85a2) (ReplayFast.packedGroup 6 0x1e59261313cb523d18bee52389323939986313912d463d2a6067938144bcbd22f3925a87b92992ebcac607588ea00f805a0139fee87b81da490939e4e592b60678bae10a926e243813e03fa3da6774baf490939e06788ea7daa3da6c44ac720b81d522bc57a2308ef623c8c562a280622eb8aca22b43ff0b583fe4d441d70758ac64c4842e0dc938a2b1931253481d52b1d12e4a08ac60dc938a4b792323bd83aa23a88f22f48a2e4ef81864638ffe7d79ee29319371463c8ea0f5918d48cd40e44b92822b188ea23c83aa2f48a2e4ef8186226a0664068fb2196918f500a4de0f44ac72b1912f5fe81d52b1c9322b181d53a0ca9a7134ac74b793ea2f1928223a88ee83194022cb82da2b18a6e4f48b4e26a80f60d68fea1969f2a0f489ee6eb4ac74a0a0c650082da00f80620c38bc623a88ee2b19c064f4842e2d389aa4c480f60eaa06d2b1d28223a803e01894020c382da3a041d744b893249392824b7803e016804e0758ac64fa81da4f4813e0678a7203f99e144bd24e44b931224c92de07584664fa512f0dc9bea4e248af1cc88611e5c03e013813e23a80620169f6a0c387964af929e48b88fa03f9a2d1e5c79620a88ae4f3479723a82da7009ade23e819e49143730dc8f4e1e54ac723a803e23b804e2d38ac646343730dc89321e5912e49792824b783b200f805a77481d649393ea4c18ee610a9231497c37224c912e82294024b78bba3b98a822f683b28188ffe45889be82b93e944bc7960dc893244b925e4c053074fa924e2b993114c0cf4e4b7525f4c0a0c65fe93064c3925e3d39401497c3b211a93364fa925e4c4530f3d392814c1e0c65fe8f4e2f19a864a0940223ea05d4c0c3b22f6803e016804e07581da3d393ea49389be2f1819e80b94fa3ff8ee64c49232458842a04f928203f99714bacbc6945527326f8a6e2f19fa2069a12944bc7960dc8f4e4f445c707385c5319cd6a84a4c431b4806d1e5c37224c803e3108c3201393be1e5931a319924244b93960508d2a29d8cee0409ab944bd12e319879623a803e23b804e2d389d2463c13a26a512f4bf8c6649089324ad81d6119939d319c7960dc912e4bf97fa49b8c66203512f10b931a4ef88ea00f8c4230c804e5fe916688f9f6a49b939634a81468f68cee0419ab52aacf424f147971e592422aa97fa49b4aab1e592420dc93be24c88ea83393962aa918e4e7925e44b92fd497cbd2810518f4ef88ea3158c322758a6e44b92fe10b9f6a4eda3da39b8e3a7b2512f3af8c66831935e4ad9ff24ed4aab1e592420dc8aaa6ff935e4ef92b648993b6447c42e7da4aab1e592420dc89324bf88ea83393964ef8aaa4d78c6783192b64eda1f293393c52aad2fe0c883b624e8b3a2f688ea3a2889e2ad8aaa40782c23e28a828f393b52d9e3ce2b4a3fd2b1c8ea23b8ac51e5c2320dc893223a88ee07587962b1cb4e8ae47974ad939e0678a7208c803e01681da4ef88ea013939656593b6552a3ce8ff8c6649b813e1e580fe67641d723a803e23c805a2f49ef682b8b3e8558a2a36381d50ffc8ea0b082da2b194090f3e2da01b43730dc89320f383fe07792410ffc03e01683fe4bf833210a92b644783b23ba8b6648c939d2d9c3fe4bf8adf10a925d0ffe3e64d781fa0ff902244b901a0ed8ee67fb939e26f8a722f08add0f3c3720f38b524bf926e523890e4ad935e12c93b50f3c37224c8b660f34ff729b92e92d9cbda0ed89be49b8b66406918e81993c60e3c8820e34b673b992d624393b50fbc3220fb43cf0dc9fee4e743732d483ce3fd83722d9887a3a58f464a14b673d1a4ce4a143730f3837224ca3e62d99fee07793662b992392d9c3ce0dc89322d9832a0ed9fee87b92724f281fa84e8a764088fd21fe82664c74b673b983b62f689be4c092d64068b654c0cbc22b9930207788294c0c8ea8f38bce0b0a30211c922d4bacbc22a088fa2c992ee4b9d10e45089fa49dcf062a743cf3fd89320f3930a49d927f3d192e549dd30a10a8f46313527307790c5497cbd22fc523308c8bda27589be2f1a02e06781da3ff99824584c4f23a803e016882e7fba1ee7da92524fb81da8f5819e6c443cf20b9fee87b890e496922a49d927249f83b280b88fa402911a666437324c8ff6497806200f804e016a3e64ba8eba20588ea2a29fee87b81de4c1930248c83ce4a38bc606783b20f7900640290a6446999a23e930e8f3a3fe7da8bce0b0830238b83723139eda4d3530b0cca4013fdc9323fd83562438b52523882e7fba1ee4a6930a4f384b24d8530b4cb83264c2532f4db923a42c93654c2c3b200f8062016804e262882a4f6903780b9036468529b00f8062016804e4a6929e48b92c64af92cf0c98b2e46880fe23e8ff2492d1062604ff70d58f463fd93163a594e20c7928e243898a4c34ff724c8f463fd4adf2f6915e2b7a489431dfee4924ff72d48ff6406865a0ed835600f8062016804e24392ce4a7940a4318e964d287de21e52cf3fd902a0ed8ee6)) (q (ReplayFast.packedGroup 6 0xe788720808f4e2018e5e3bb82b214445233bb8ef22e38e2e3928f067a185222aca3fe2cfa54e96288ea337ccde89e45230c4926214895b1397e0c639d9e8e39292624bd8fbd0e7cf4e0808e5e0e792f283196a25cf92f718e95b10e7c8d6338838a33884322d58ef63d38ed20e78e5e3bb8b8e0e3973e24cc82a3729ef6658846624c439f0e7a0c639d52f323488050e7ce5e3d38ef621c839e4d28ab271596a20b595b10e7cef63978f4e3388eee2e38ed22f2839e0e2838e5fe8b56372882a7bd996253e99550e7ceee2e3839e460c42a5cf4e5f3d38ce23bd88722a58e4a39d8e5e3b482ea0e29c553b4d65e10a8b5610c8dca5789ef6510969a2b99691397ca960c49c560baa251394d05287d87c5338cb8e2fd4b4b4d19de5080c202373888291e490f2cf9fe5144cbaa0d284263ab9361106cf4e578438f2d29fe5080c8823bd88723bb8baa1cb8e5208085120e3841a201a0b2243441b0e38ef621c8eee1cb88820808512394841a10a890f3d396f1106c38e201420339488823bb8ef62e3935a1068ed27d0818e0808e5e243842a4bd92f2338490f2e388824d6841a3b482023948ef6243918281c92f1460ce5e220818e3bb8ce1080caba41982f223a8c96460a58a0804ed33948ef62ea8ed23d3970d3b4c8824d58805106d35a3b48e523bd841a572970a3928ef62e39366426952a10c945237291c27bd97065bf97022c98a7689353672e38bed106c8822ea8b8e4d9841a0cc9f42201536710aa072201535b2bf90a93b4ce522208ef621c96ea4d68f5e2cf963655882d60c4988a39288063b49c554d6cbaa4d5c33210a8419394c8923bd888a58d83aa4d5935a2208eee2e39366558936a621947e6228b4a4db9fe62ae8e52063536f3bd8b8e3d3906e0e29f414dacb8e47053672248ef622296362e39a0e2cd91c26214e7335b8cae39c439f0e7838a7f953631f4866a91e460b182935f479806d4d4cca67cb534f1838db601b534b83183114d1c50675f532f7769e2e13984f613c9da27a0854a6a4503b2a49039405c9c2405a0994c8c8be85450c33b983b243088214c2c39605245d7175806d428c4522a38a8a3539fcd369c4f64c24d3b7e790a132ecd3a8d28cba41d90ce369531f125806d124c49201b531b11f806d4c5c27a92153131519dfd4c3c0a2269530b32f9b2d4c1c0a296152ff31c84ee4bf53032568149054c74e05452ff32f8cf9491c97649152bf2e18af62fa52a7030824204242ab08f82a94a7de3e6cf85ae78252834a09925486cb26486529b2e28a594a1c97253752833d3995d49fd9363d0993949bcf46540526339296a1497cb562fa525b256a1990aac0ca05582a90e4cea60e45253248961251c524f38ea509491c07a6f048c72f088c521bcbb621b491b3bc891931ecb2e6eb42af2cf82ad043cc7a0434daf2cb9a5d273c9ce36b4197155819546bc09e46b45eb17aa3f1490c6028bb523f00f9a8d48ece8686a523329ca44148bcbc2970522b2eda101463c1ce9564a3b3ac8a3945acbce936512f226a385431c3961565047025a16d3f7d55e0b69631393cefa5fb4e3f5e48d57187806d313c54677e4baf3539ff52b1cc2a7394aab128849e30a8032164493338f8fdd231ca726fd479b256895519bd72238e9725016c6b2950404f2ef82da4119a6900fc03e016866e1e6804e831926e4ed88af38e94611e6c93200f805a19b8b565fe8f4e49084667bd939d1e5c2c63d947732ca8a822f6893a355466f01392b50dccb5610d405b0dc805a19b87723bd801d19bc03e016866e1e6879521ecb1a846479b0c78f4e49b92b646e93b62f3960a3bd8aa91e5c05a0f087722318ef65ec9efa22b865e46c88621d6887d1dcc03e0138aa919bc05a00f8eba0cc837219b8b5681a953d19bc05a0dc84c723184610dcc03e0dc8f4e4df43ff3a28326456430f419879a2af41d794a8aca1dc8abd016d2fe013cf4e00fc05a0dc803e4bd81d681f93163d192fd00fc1d62d4893200f804e0c393c63a59ba23cf94e24fc8882366a1ee0c781de4ad939613192410c3c03e0ff8bce4ed8a822ec92b60ea89322f68ee22f4939e26f916a20e81d687b830e4e581de8f68b266eb926d0ffe112075430f24c803e49081d67fb939e11992b5013c03e0dc937d00fc3720c38f4600fa4ce4e3403f3d181d60c389328f988ea00f804e00892867fba1ee1f993ee4f593220518a6e041a0c68f59ab10c3c3720c3935a3d1a1b64dd430f01681d60dc830e0ff8f464e343ff2d48e9621e92a60ea9ee22f2901a19683de7fb81de463923d0c3c1d681f81d624c927e2f28f4611c83fe4a19fee07793ee53e9251018c8aa3a3a33e7e9405b2eb8ac6075837200f80622d4948e1e5842a243830e19b8f463138b52523893200f805a7fba1ee076929a81c88ea4fba3d60ff9af1313d286661926119bc90e48e866e48a922e431832687b8d2649147972eb8ac60758f462d4837200f805a2fb8bd20768c4e4e393824c2a1ee) (ReplayFast.packedGroup 6 0x7bd91c20d8988e52c98b662b83b294e43630b68b2e0c983622628fea63c98ee7caa2153b0cbd282642c71b382c538dc98a5c348d32348eae1f593412c3cbbe69a86ff1bf8c79207dee61cc47af3ce8f362c6a44d1eac09643d81d91e5c60e0df86151bcc60e92786150fcc3aa2c383f21bc47530ba8e4a1d446131ac806d158cb92105404f0c883aa01343ef4ed90190bbc8d60b4df8e2e493550b1cd8a3458e05056c6d282b85c6363861100ac02a0b18dce372a1b6933803e05695b265898fa63283b20c988860b4973e589901a4079f5e2f28ee619690be3fb90d24db881e88188e21b6859e1a2981a2638bda4ff8e0237f8d6a3238d8e35f8f0a54a91c638b89be3cb907e457a4369718ace5e8a4a265142d393398ca0c9a1b663e83b26b08fae2e38afe470a0427bd994620a903654a42c700a815a06ccf4665b415b3d3802b64d927e86da4ce62896da5c8a58e86d98e256283263a297222ad901e42787aa1ba87ae3fb8c12031917a406865a2ce82ee0b182d20ec8dca64a8dce4ec93aa2f28ee6881936e056879600a8f763ea906a42190564628ec238d81b208c83ee10da23e54a41b305698e23b98bda4ec882a1b1856206ca34a1a989be66e915d158c596158859e21d90ae79056db6b08fae2e38afe2fa54d310b94d13fecffa44256d78a9860d5b3cf6237f56cb3628d1238156c700b999d5b0cba22e988552dcc32a3a28b71375c1fa24e8a7685c411b3818a2a0468a351cbc72e375442389a821e10856af3a58f721fd8201184dfb6184562b36385c68c68e05589d8ca2ad973d586c3b294c56171f99781584c7f25e0560b4e786110aecd7a0ae55c3074a455558cd6a0164a6b29a803d364cc5e364a4e51e5c2d21e5554b15687768db553f06683d1452c45e6ca487b21e914954ad91e3d399563d1855265654fb7ac9dae16f9b610c2cbd25d3405f017803a0e28309538dbb61d39b89537c7323c954a38209a4d0dfc0aa77f42e30df82e2543549f22f8dd28a043e74e383e5524c4ea69e548f2e4885d51dddba79185b26db542f50b9da9159cc2e159547300b804207954670318cbe89954531679e19513d3ca19d542f785859a78d540f71e9cca1669ce9500c8ee23c8a5a00f53fb151a3b14a7d29e01b53f73418e014fccdc63408e014dfc16e4df53ef05b85914facafa74353db3418c5d486cbb648653d74f28dfd4f4cdfe3318e054f3cf1e71453cb374803e8f053c7015a3b54edcbda92d53a77919b6e1679e254e7c2964e5c65e37f529f4a793964e7859e6d9539f787939716e85a26cd538f0148036079538b69484f276047233168ea6019872238a538730f8eb290e431700e805e0c553837dba3354dfc09607953770ba82d656d496725990654dcc0328b0536f0eda07a2ad536b027849d046c0ae04653631a2825a0909ad947bcc2647b535b15e806d376cdda3aa8f3d4d1cb927e353430808f314bdc71238a52f315d9fa5498cb8e3cb525f4818f09409c2023e94ce32e48b8e1f08ce1297ca5a2978d9a07b90263c8523707ba0d5464c6921a3947545bd06e5bc88865c351038ff9f462ac4fbf0ba8b0e3bcdf1e8854ed32cd91023fb916d39cce72092825a67b4e7368882466e54e6b73d9a320939b15397cb5a1ff877e3b64ce31ed8861337cc721419ed11c5c71638a4b9b39a8ab92d2dd2a3c19d312b6daaa3c19aa120fc83e741472f3bb8ef233743f33ff8ada0fc453b0b58539144cb4a698450f1fa9829080c50e080437f0ba82d656242b300c97f5080cef614482b20ec82022e3872e2e68bea2c88b3e6de958a0c482d60df4b9b616955a4cd893383198550acc5122f282023bd8b8e37298de0ac8b567e3a3027bd96fa52e94fa63642b30808ef6144983e14398e62e391c26358eee55ca51e5bea04252e80fe8ba82b263848eb0b580fe69048433929461144c202144950e1cbcb8e497451314385120809621144c3560808ef614483560c4837e0b8c2e259c45133bb8b8e0ac439f9538df60e3cc9632490650dfce7621c8eb671542b34d2890d080cb8e0ac9f8e0ac8ef608088723b78b8e3d3837e57096ce5b88bca0ec8dca47097fa2d58bf21fe96de5b5944e0e596ae2f6810265e839d0dfcef6080a4ce0e382b221c8b8e0df961e2d5a3023729ef650b962a2b996250dfcef63bb872e2e38bca1449ee211c901a7d782c2434837d148c68a7c9437f0ea8be22e3a3022fc8b5642f865a2f28f4e3bb8ede2e68dca4709ef600f852248d94a6528949e3a59bf21fe869e26f83960df946639c915e238802646499ad148cbca3bb8ef63b78b8e94ca02e01b934261b98421ae88426fc87fa39c45132d5a3023729ef65249832119982d0e7cdca7bd96de46996d90acc50e0ac438f5b298265b342b39338805032c0ca75042031438ce20ac838a3bd8ce23d382b23b4839e08088723bb8b8e0e39c3e39d82ea7a391822d5843224c42b30e78f4e0808ef621c8eee2e382b21489e8e2438e750accef6))))) (q (q (ReplayFast.packedGroup 6 0x96f456f653a05265a8ee612ccbda85943f326e8a290b9c3aa0ec970d04dcb5e04d40cb3d182e603280ce1fa87f61fe9fee077870e15b84b262e83f211991c26318b8a85d456f1fa87f6077870e7fb8bbe5b997360ba8e4a06783d205390065cb883a8098d1a2ab839694444b38f78fa90fcc3aa5da98ba52d98b223fa02d0f6ce9a3a48f610b9c0ce03283da3d183f255e83b254d8ee63328b527fb8bea55795a62e287de55b82e67b8901a4eda46256b43f32cb804e5c484b20ec87de6de96e50f6c0ca03386fe3d18bbe54d83aa2d49fee2fa95a62e38b921f1956e1f787e615b955e24f95460f68e4a8098d1a40183f210d90a622087521d586c61b6845e381886221585de55547c70ea8bbe8f79ee231f955e406942219683de7e88186555886615ea33294f46ff03280ce3d18b2e0b68bbe49e8b2e0b68a962d49fee2fa97361bf87de1f983125b996ba34fa2ea392a21e34684ea14184fe7099c361888ce11bfdfee3bc87c638b86fd12cd71254d84b25bd4ef354d9ff25bd4d3f54d96ba5cd90ea5cb47c71f196f52b5c19e0534aa74f288f2876803d032c9d203248ff1a58fca161415b171806d032c82e03380ca0568f4620b9fee2d4957a56994223b98d3e402865a3f490d60b9956e0d287e65518696161959e47087de2e488e248d88fd161ca7a040a2e50b9d4227fb8d3e19690d63ff90ba221918655787f22388696551415b033815a3d187e67fb85861bf8e2e38783b253082e663d45872a9906e0b987de39290690b9c19e0b69b8636b415b0338f467fb858638b86fe0568e4a0b99839056c2da1fc815a2a9d01663d45877fc8e1e0ec9891032c82e7fb8b52033858603287de65f87e607b8f4623fcbbe569942215b955e551819e0f48e4a1a59006402883a3f4a2162ab9f7256788f652195ad032cf46032440f0ba814f3bc83d1032c58620b9fee2d480ce2ef8a965699422067814e0c4856e55783d23928ffe401912220e8aa68858aae2b5959e23d88fe346933226b87fe56b852a1388a7293d9c220329c61053c82e5089fee56983c22d48a964248e6240da0264708d1a86f87663b187f21e1877e2e18b8e56b9546215814e29c840e7619ea276a84ee77850377fb87f240d509320b9fee2d48a961fc903680990773468eda2c68b1247d89a602893064c58e0637c86425ec503755195a6508959e0528fbf29e8b470408009161c0ce2a58fbe1f783123d18e9e0d288b695b87e62d187de0b683c220b9fee2a5858638b8dae4558f8640490364708d1a2e3835a03d89ae32aa1ea21586ef1bb886140dc2da40d9abe41bd4ea43a9479161c7e63a78b2e0b69fee2d48e4e6ab86fe3b68d0e3179f3640d906a2ef8e4a5ff915221f86da161886141ad86a43a976140dd79e65094f261c81028ba4fbf0b6882e7fb80ce3ef8e2e7fc8dae45590123d198ba6af94b53efc82e7fb80ce1bf8f463ef82e662e94b662c827e60e42e70c9909a2c382e623e98693efc7f205282da3ef886640d815b056819e0f490063fb883a7f7a21662c415b52d815a53a50375e7994253c81061a586ba69e46ff0b68b522ef8d1a3b68b1247d89a603d88f61bf83593efc2da2ef903647783d24018fee20e9fde3ef8c7940dd7de602815a60450232c08b1a3b650175e7a05a6504fdf3468b5a4cc4fbf62e88fa62c4fab31f987134fc3b2818a02e569493f55795a63ef959d1f1d5365cd815a5cb470f52a94b68f7945d1bacbd240546b31aca4911b9c2261c3447f219847e15e9c3917dc3c222fa20915bc2ea3f744731b9a2150b9d5a688b98710a1ce8e2f79fa60ca9f59056c32634940cf0568b567bd8dca5fe828615480ce86d820243d847293182e511cd03651642e78f78552033a1b641b98360fc428715480ce86d815a2d58bbe2a098460ec90925298dca7bd98763ea986d058c93a29b912283940cf05687da0568b561548bbe2a0a1b6033988e0ec8ee637297fa7bd98c252c8ede62d40cf86d909243d917a03381621548c7e3729035058c55251694be0ea9ee23b98dca40693b653d40cf45e855245b8f0e2ef8a825cc94ee63c8be20ea9ee211c8dca3b9901a40882ce0b999524db915e19690be0588d3e58683de1f186ea07e832a4f893e615b906a41d8f660a1893e43381fa095824e87480ce17d90ad45ee18e05650f72748159424d7fa05650572c9a53940dcbbe2a0970e5ce97320ec8fab3b98edf2f691a538de5569174b4324e8a6e4244893464a5ba522415b93381590d8c42e702415b1548806154836255a8e3654c9ee240690be19688920ea8dca56a8bda2ef8a962a084720f782c20618ede86d95763b987c64db93b645786da15795a226e815a2f4a0ae28b955221d9fb690f8b413b7d53237295aa10d941e88f84665684e371548dca56a8bda2ef8a82373a1b6235a1fe6b095761eb8afe3b783b20849ef650791a656843630d8a1b6154a21245b8fb238d436386d82da2cb855237388d687f9ac21eb8afe2e38212) (ReplayFast.packedGroup 5 0x7fb952a1ad96ae5d046b731f84666338dca62f43df3d18b520f78bea2e38fa62e4a0c639e974256d83aa1ad8e2e1f7987a18e9376220888a30698fe1b686ee51246b73a78eda1f78d1a22443df3d18b522fa8b8e3e98b922e2a0c639e9fee54a9742502940656d98ce0eaa5da7b88c7e5af901a20a987a196a4621b19fa2659981e26f83de3988e568f08e0237f8cfe3d843df0ea98ce7b8901a19683de0619fee54a9fa2607a5da56d9f5e43488e2407909e3fb96be61e8c7e20a83222f894065028b526ab86e65e986b663f8ee64578ace2b8a04e0da46b71b1a3ca219857a1ad9f3a1c48f611b9cd1e1fc82f297687c661e430b1b981ba0c248930ea95b661e994a0c882d641347c75af95b51d9c01269146df15e8e3514eca6e2bb446b213a25621643f7274a0c6032882e20a8bca14ea0720fd87e61f78f4656d98fe61e846a5e943f781c882a14e86de3d198ce63f987a22193760fd475308a9f0a87246df7fb952a0678bca3d198ce63f83b222194fe1a587f25e945876da8f1e6d5456f0b58d6514ecf4614e842a83a453b83199862d4882a56d8bca14e987a4dd9fee54a819e0f490064028fee446835a03d80fa03f97a66528d1e8ac89ae65988f693f453b66195b62f2882a0f08b521f798ce0c99fee54a853a652a02647087f22e390761df876622f885514ec19e03f91a229e8fea3fc865a4448fd280ba2e62de86961a48a065e9956260744730f088be417932111ac3b214e43f71b78e510b9cbbe11c40cf363806d032cf46032858615b82e611a8b567bd97fa03399025d195024a0888a119a02e65a8ffe7d78bea0fd8b8a96c456f274846b15b858611a456f3d1856d0fcc8f60fc456f1f1858603280ce2ef8a8264095ba54083b28188ffe1d4928242c856d1d4c0ce16180ca640a0ae1d447c7161875611acf4611a4757084a04210b8b922fe8b021054753605994d11ac0ca033990256e846a5d145873d180ca03387522d59bea5d183aa7bd92825fe9502067858661fa192119994e65a8dd2704458703280ce1d497fa5408b567bd92826fa97460ea846631fa02e65a98d24028dd2704a52e1f58fd2653889216197a91d4c0ca03395ba0b6804e5d194d254087564a0819e0f48752401987e20ea1311d5d4d254088be56e90027bda0ae65a8b0265397b203f8a76088800a0529fbe1b09c5a2379c311d4d4d254088be067814e0f4994e402a052470911a65a8aca23198211c3cb2629b90e51bfcbd2)) (q (ReplayFast.packedGroup 3 0xd1cb860d141d794b81d5023c9d6023412713e81252a9d40246a43ff2ce83fd29aca6e565493f8808fba090917115cceb22c48ea684243df15c853906ce0be2d940cb3d380ca0f7a0c606c882600a41b383180ca0f781b224f952a632802a460843231f882924fe18e00a48ff3a88f7123cc8d61cb46cb2358dce8a186ca1eb426b03f8a7609a48931de889106cc0ca0f7a0c693381b1224c77e2ac47c73aca59914ec9be14e46ef3668dfd1b9cc323158aa51b6d05e5528d164f646cb0c182fa08746b71b2806d0fdc8ee23c8a690f7c0ca0fda0c60f787ea3d183de077882a) (ReplayFast.packedGroup 2 0x73cd8e58a81ce5824ccb0b1806d158c5627e344230cc88ca1084c7f84fa3cd0abc9ea0ab42b32cf8bce89f81da0ac916931eca7236a4c330ea9231306c6d68734baf08a949d23bca7243b46e723b86e52d7c0763374aef3be92f52b8c26e4114acf1778bad2accbbe31e410f01e810d))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,35692552),(3,22859012653),(4,26757124263),(5,8636282449259699),(6,22181617672),(7,34291150495),(8,66942647),(9,4439156316495236758),(10,17070924277789),(15,105667),(19,11416648217),(22,16242942761641),(23,24202003093),(24,4476813809827357),(26,16039071025805),(27,88108),(35,4276884464320944713),(45,4403268670215775896),(50,33309),(51,62233132),(59,19251265810961),(60,7085755747341444),(67,22279761463817),(70,4259153206194049200),(72,45121580),(73,3912694287584777),(77,27835847321),(82,13766483845257),(83,2995972832765964),(84,553542475641750233030148),(86,27566088748),(88,28391767314958),(90,3826100923738925065),(92,14595962014345),(94,4511953470075001003),(95,27295045803),(98,4113698809456971429),(99,34290916542),(101,31329689737),(106,5279768801946375172),(108,28635650213),(110,6838640511356036),(115,7473198043318417),(117,2263624766873291025069),(119,65352337),(120,27425579149),(122,5316783586016496644),(128,66975412),(133,54345361),(135,6836922119429764),(151,2784860963086856),(152,1984404021099373068),(153,4902736169602916878),(154,4902700982944932364),(157,5849088813593),(159,2995972839059985),(161,2290930479854796317),(170,3912966606691853),(171,3844258262520242313),(172,3844258262520242317),(174,8530935485400226),(175,12252775786643),(177,60119721),(180,49888921),(184,14588946967061),(185,2995972832769044),(187,66928281),(188,34290919656),(191,7755220623109253),(194,2309633330179287630980),(195,7755433906367141),(196,28501422229),(197,28501427861),(198,19246962976785),(203,12252776573075),(205,2301059286487398953609),(208,12599998097555),(209,2180524064936628403866),(211,6838365632402564),(214,37587527688),(216,34273574545),(219,11839114384521),(220,29167533200),(221,20075359784997),(223,16035841395341),(227,16042431721685),(228,4457805617201508002),(231,8389646901947056),(238,11016496293518),(239,11016496290955),(241,25146241683),(242,20899189512232),(243,8316454204688524),(244,38125447180),(245,9998206727893516),(246,8777914221419170),(247,285722791715617888622357518),(248,9997659120350228),(249,7473129860442765),(251,10106309994912282),(252,16247378187845),(253,62490254),(254,19662099983374),(255,7444210364093853209),(259,2995972839062028),(262,17063653686300),(263,25543392910),(264,3501243205003588228),(270,4439649310553493671),(280,25550470809),(281,5439181568529),(282,2310209191628093614250),(283,10281334063779877),(284,4510438267477894276),(285,10280715587439108),(286,8989158037357730),(287,12874880995980),(289,32677140652),(291,33484560560),(292,24336730668),(295,12392635386500),(296,15692245061797),(297,15691170269828),(298,15692244011652),(299,15692245060228),(300,7444245411029359130),(301,20210784423430),(302,219929),(303,20217226874374),(304,10351222039006726),(305,34274623129),(306,8175373655558280),(311,15829951401606),(323,8773298708048948),(324,4185966545633038886),(327,2093335253306593809),(328,32004692529),(329,11842739051140),(332,31320526473),(334,22962928652814),(335,16035843758245),(338,31320001161),(340,130809),(344,11016497081486),(345,17075106320552),(346,34273574553),(347,2712842681983496),(348,8706235780656802),(349,19732832203793),(353,8386962527419916),(354,8386962400025739),(356,16105367230090),(369,27566103185),(370,20141394907152),(371,25543127694),(373,31854512684),(374,4367592538999445154),(377,8742591878238376),(378,31319214733),(380,4439754863669760167),(381,17205151226527),(382,2291252724776473),(386,12942928595084),(388,46486060),(398,4267729238553),(406,213789),(411,8740314044203038),(417,11565176787588),(422,34291182827),(423,8989158574228642),(427,923491852253352173572),(428,6627123442307724),(429,23800914476),(431,6507216178322113570),(434,8986678216967327),(438,158756473213214230296790805591176),(439,2199312554334330378920),(440,32928518309),(441,51201183),(442,8319208362187464),(443,61956207),(444,2263984174132784092328),(445,10774259140945426),(446,10774259677816338),(447,27567676044),(451,2996110820121608),(453,8813030826404499),(456,2310247085608601717892),(458,12806297577106),(459,17554119163042),(460,16654588274322),(461,16655125145234),(462,16655125669522),(468,56729247),(469,81553),(472,32528492181),(473,2143413593526634614825),(474,3844364161122124954),(475,32939009701),(476,1118157802722487996950),(483,9857678891561489),(484,3100493278360084),(485,2180919782605562664104),(486,15833180736585),(489,4087235438981654),(490,7191378387868297),(491,17555460275854),(497,8142461599575702),(498,22899990779996),(499,1755436854615883403814),(514,2996171391300291593),(518,850138490570293909512),(519,4366182001142480526),(521,82073),(522,28491950096),(523,65355409),(524,14870436195976),(525,25028546304044),(526,215893),(527,6697973893906491),(528,5848277203481),(529,850138279326084241416),(531,13081982624938),(532,3524013705142281),(538,11970670339854868),(539,4088545417140809),(542,34274623647),(547,8949346196026908),(548,55933621),(555,8326473333273),(558,34288006839),(561,22825489685009),(564,34273579679),(570,2572105193628172),(571,14536584854256145),(572,17554119148703),(575,66974963),(576,11406618723912196),(577,23129574037),(578,8707264019253396),(579,8742383975229588),(580,2032878055234493826202),(582,17555203658922),(584,15696548434117),(585,14595962014340),(586,15695473642116),(587,15696547383940),(588,24181243956),(591,6203463699599377),(597,15833181032070),(599,572496795310984970644500),(601,3970782160059717797),(602,16933228987033),(608,5911824375046506504),(610,5849081983510),(611,213885),(612,3092013497195602152516),(614,15971963998856),(615,31320526470),(619,31191304328),(621,14038809517709),(627,61710025),(628,81561),(632,3848347209169083053069),(634,7049264363806857),(639,7659361836674353164),(640,11688643994617868),(642,12942929381004),(644,33482707632),(649,8812407777735821),(652,31729223820),(654,15899345904790),(658,11759150178276422),(659,11757088458443790),(660,11759150178276366),(661,7448935515048132113),(663,501451035869788665234076694),(666,4263160801694220),(673,32943220404),(679,11970670340647492),(680,61972144),(681,17556949293218),(682,6556685844697253),(683,11970670339852308),(684,23376048437785),(685,38401764895),(686,16797136956052),(687,15147331848340),(688,17140733536921),(689,32945055924),(690,15212554840749),(691,16868134976171),(692,32928516757),(693,2995972832765969),(694,16799277060104),(695,53821081),(696,23123008137),(697,2784865534361105),(698,14536653850295825),(699,16937804199605),(700,285751209015147019488996360),(706,11565311006345),(707,5850289943062),(720,3665026476184084),(721,9356605411857),(722,32811088032),(727,20080191621641),(729,28639844517),(730,16311525660298),(731,16310720352421),(732,1117616068118112386577),(736,7786519121491432474),(742,8072368540183188),(747,54359711),(757,10033596720490504),(764,57753753),(767,1839195711235432463),(768,2125489690049353958554),(769,4087232486191633),(770,211839),(772,19257708261896),(773,8390129952855210),(774,31728161425),(775,825088220550489312939485193),(776,7281940867342173218),(780,1425851493431651345),(784,46473772),(787,32944507524),(793,5142448604336919564),(797,8388060434480272),(798,2784860963088401),(799,3066001796738324404748),(813,15212553781407),(814,4440872849528330),(818,60117548),(819,16042699105430),(822,12389946041485),(828,19527747515417),(841,2995972832768534),(844,188203),(845,5438644695569),(846,157453),(850,16318114931866),(852,16455553885338),(853,8316454739974188),(855,17273598334602),(856,31998188230),(859,26488164517),(861,34288004767),(868,300148354829225420987663996066),(873,20217631886863),(875,23380213643801),(876,1018473647945519507741355025),(877,8316454741559341),(879,6697975105284778),(880,60661450),(882,130767),(885,2356472129819516875793),(886,66965179),(900,3176173268814012943),(903,7982875423769),(906,17212950832818),(908,33473005704),(911,16243075664012),(913,1959036855615046555656),(915,32812922551),(919,2301059355822526124184),(922,6203463430086673),(924,6203463698522641),(925,33350330548),(928,4258022896404834885),(929,31990040206),(941,17070931634752),(944,31729752716),(948,14818128023269896),(951,1126911603716847318033),(968,13449173917031486),(969,8597929985124405),(975,34290130107),(980,4494221511301360290),(981,577126495305366597022732),(982,11839786261130),(983,128728),(984,8530935482505890),(985,7154040715702963204),(986,201485),(987,6626778903822377),(988,66974966),(989,7298155903778819076),(990,8740317004098064),(991,7498148007314492438),(992,208749),(993,221977),(994,7588219999861902358),(997,156425),(998,207625),(1000,1755617073029946302505),(1001,66974969),(1003,66972831),(1004,5849485163033),(1005,199439),(1007,9356202758673),(1008,25146768911),(1012,217873),(1013,221969),(1014,16317833628297),(1015,33474581188),(1016,33476143764),(1019,215833),(1021,1534008740051973663),(1022,22620525571080),(1027,219933),(1028,221981),(1032,33484296343),(1033,66974388),(1034,221983),(1036,201509),(1038,28368791731),(1042,33482170537),(1044,38133316116),(1045,1533938090377750545),(1047,17205419656858),(1048,3392558813810020900),(1049,16797136956100),(1052,3357094072058727044),(1054,213805),(1055,34289608370),(1058,8989294401258658),(1061,8777913827689634),(1062,11422951961),(1064,16317849118379),(1066,66972735),(1068,1533938094405071377),(1069,16035842445477),(1070,211771),(1072,868657186339310818333),(1073,4185544539602240153),(1074,1107159247597303021520026),(1078,37732252720),(1079,11084387859484),(1084,4494256556348623492),(1088,16798209906888),(1089,217929),(1092,213837),(1094,217933),(1095,55918225),(1096,211791),(1099,12806283623967),(1103,208721),(1105,6624293302837772),(1106,3392486784657281548),(1110,7444104811786046486),(1111,7516303143849202714),(1112,7444245549811274778),(1113,52772497),(1117,208745),(1119,7081983121665035268),(1123,14112771098769),(1125,1130382759981512578371625),(1131,64309897),(1132,17548748608671),(1133,5814777597415953),(1134,8326472806934),(1135,5912985871642284561),(1136,112841),(1137,8989020060222626),(1138,1588262417285523468),(1139,2182526808017347086),(1140,7568867561991580686),(1141,33484826856),(1142,32927468181),(1144,1016519721563463126084),(1145,6626779440683053),(1147,33350340308),(1148,8777707397681860),(1149,17142341012616),(1150,17002754574472),(1151,33482459849),(1152,127701),(1154,3811381663634458186262),(1155,8670227165942407),(1158,23380213668425),(1159,15147331818117),(1160,4474263800920601),(1161,4264467271268889),(1162,1948551218563944980),(1163,11686719445817868),(1166,1125715986284700167117956),(1167,2301059779068608195718),(1168,31853726349),(1169,7225763712521),(1170,7659221030466258952),(1171,23380884757065),(1172,4494255456309579973),(1174,16313948112969),(1175,28328829442140),(1176,34290130141),(1179,8953892299637264),(1180,1948339905628486170),(1181,11970189304310340),(1184,17488086629452),(1185,3681984076846471689),(1190,32001859270),(1191,8316454742086796),(1193,4758337853920645636),(1199,211),(1203,1534008739913019921),(1205,7516303142908367898),(1209,3801689705923696956484),(1210,1948375090130596881),(1211,14537478889829919),(1212,2290541591094637585),(1215,24753123380773),(1216,11565311005257),(1217,16315023723145),(1218,13766486204553),(1219,8177644761322117),(1220,31320001156),(1221,5922058785329796),(1222,24337795628),(1223,30783392300),(1225,23380884732441),(1226,7424717049151896081),(1227,3429362771925957673),(1228,15971963998916),(1229,8326472807449),(1231,66972859),(1233,41760409),(1234,47263893),(1235,16243075667108),(1236,8354456611933320),(1237,25543128217),(1238,49108524),(1239,6626779710703756),(1240,9776969032201),(1241,65908896),(1242,12392635386505),(1244,28501420683),(1247,14041903602313),(1248,26746785123849),(1249,2134028233123330337938),(1250,1755436856746187182628),(1251,27425580685),(1253,31721608847),(1255,8315629430184072),(1257,4402140015747983405),(1261,14680278366460442),(1265,27425588877),(1266,32543459490),(1267,8386819716316692),(1268,61984432),(1269,16661848613026),(1271,10280714513697289),(1274,33484296391),(1275,16105367230093),(1276,60658352),(1277,32004464809),(1278,31317904013),(1280,122051),(1283,6626779440693293),(1286,2301059710283233208500),(1291,6626779440652333),(1298,15212555105970),(1299,4367519556498443426),(1300,4185966812435077645),(1304,7982875949593),(1305,970258039749507813892),(1308,27425577607),(1309,4402140014942677037),(1311,5850967325210),(1312,3085761198471752987665),(1315,8811305308611754),(1316,3392908721572302373),(1317,5478632319866641933),(1320,3392558813824700964),(1332,49102481),(1335,1154492870975979347059765),(1336,3392487346377353742),(1342,4259573763872444461),(1354,28507678796),(1359,19522378803217),(1363,31736287889),(1392,4258623788117219973),(1409,55937205),(1411,15146924716692),(1412,8775501494648872),(1413,8775501763084328),(1443,3826240002807052301),(1456,13975604524722),(1457,27418237575),(1458,30788640941),(1459,4367874151415896738),(1461,1116363450764034433948292),(1490,28324780061708),(1500,4582213068229726239),(1508,8316454739974189),(1509,2291005065728112996873),(1516,13081841052814),(1518,15696548432516),(1522,28507736741),(1528,15695473642125),(1532,9579994502144524),(1534,78481),(1535,8597925937834525),(1536,1425851497592925201),(1631,25146769038),(1638,11686650724760081),(1641,25140472974),(1662,3843905110712587398),(1663,2092666194026312209),(1681,8174891275718697),(1682,17061774637072),(1686,16040145817797),(1690,19252869607958),(1691,15691842407049),(1693,1755617073034107052073),(1707,33484295896),(1711,19526673770513),(1712,66974879),(1718,3175539949974068233),(1720,13491068016645),(1721,1626309085565074810892),(1739,20217226874383),(1758,6058736368154),(1760,8777842283352245),(1761,45775857676),(1766,2995972833294873),(1770,3876132708717076),(1772,8326479100428),(1775,4830535838628321796),(1779,16868814727348),(1794,34273575071),(1796,62496457),(1826,32805055129),(1831,1792762621681474276484),(1835,27418237485),(1838,6626365751450125),(1839,8739762410117645),(1847,1003025860458587750410765),(1855,6626366317419021),(1856,4494186187607598738),(1861,16313948932745),(1872,4229353627995654),(1873,11839114382980),(1878,3608941878620525188),(1886,27425327757),(1889,3898511325723962502),(1915,16861284100275),(1918,32927468164),(1921,1737242738814795192452),(1971,14038809516682),(1972,10280714513697284),(1973,13150431831698),(1977,25543124622),(1980,16247378778820),(1981,110797),(1983,27836125838),(1985,27836910734),(1987,54366862),(1990,5984022775561750540),(1991,174877),(1992,4263154077413900),(1994,213845),(1996,1792762621681473227908),(1997,8847113526539938),(1999,11548799724179985),(2002,16934037429895),(2005,17075363735192),(2006,5174290599591316502),(2007,211743),(2008,738988346639628114956),(2010,109216),(2011,199463),(2012,4902701257823887886),(2013,34274629279),(2015,31184737935),(2016,203557),(2017,20493313791503),(2018,26486067365),(2019,57753241),(2020,16861283575442),(2021,144145),(2023,207629),(2024,19526677969434),(2025,19670830431773),(2029,28506688165),(2030,27432946341),(2038,8670227165945479),(2039,19252876425753),(2042,8775843361131652),(2043,127693),(2046,7982875423254),(2047,203559),(2048,4263642637021718),(2049,31198634149),(2051,199475),(2055,31865277069),(2056,12674635214932008),(2057,65376928),(2058,31858448013),(2059,19526673773585),(2061,31998186143),(2064,57753233),(2065,33482725577),(2074,25146769049),(2075,3238958593222664),(2076,66974367),(2077,15971962400392),(2079,66974395),(2081,8670227180917398),(2082,109257),(2083,8742729321386152),(2085,5921439235773062),(2088,62509165),(2089,3026854291336740506632),(2090,24603604110),(2091,105161),(2092,13078217176217),(2093,11759150178277958),(2094,8139707306821768),(2095,26488166565),(2096,2092913033848825864),(2097,213),(2098,4263154077150216),(2099,27029230225),(2102,23932512403),(2103,10281058111080964),(2104,15692245060245),(2106,127648),(2108,61710022),(2109,6836922120737924),(2110,174925),(2111,6146716136868451396),(2113,19657938711054),(2115,112839),(2116,127708),(2119,7047339143139972),(2120,19252869607944),(2121,170781),(2123,15147331783189),(2124,45656336921),(2129,10104240880494604),(2130,103072),(2132,1792762621682012202116),(2133,3970640873626081412),(2134,22967089928777),(2135,14595962014349),(2136,17213353486002),(2139,11839114910340),(2141,54367433),(2142,1071499419523797518348),(2143,2093475991198667276),(2144,11757019470249489),(2146,11016497343503),(2147,105113),(2148,1533938093599765516),(2149,13237654558633497),(2151,8812267649988250),(2153,15692245060237),(2156,6909067620555337),(2157,130747),(2159,8178470873831625),(2160,4602484650471949474),(2162,54367374),(2165,60923568),(2167,3500820990655270020),(2168,11841933744778),(2169,5138402540597580826),(2170,8635867705732787),(2171,65376963),(2172,4474264337791513),(2174,850136516596331980808),(2175,66972862),(2177,38133316108),(2181,23376050819604),(2182,548792224456107534854156),(2186,8949636802314815),(2187,11422413334),(2188,9859949053882897),(2189,19662099986969),(2190,31191305352),(2191,105120),(2193,34287505584),(2194,7444104398663094806),(2198,13081982624941),(2199,14038137640073),(2200,185097),(2204,17280321821380),(2207,15147331820165),(2210,15212555105962),(2211,8740386001479320),(2213,17075375794355),(2214,60645545),(2218,27417975433),(2219,3898301529181986445),(2221,8600954977972748),(2223,8953906156130998),(2226,3500891359399975558),(2227,37722793996),(2229,12392635386509),(2230,8316453934667821),(2231,6626778629054509),(2232,16860476166309),(2233,4902736442195976712),(2234,11422413320),(2236,5922058382938758),(2237,4258096021049998381),(2238,28494080647),(2239,6626366312194093),(2241,31326309001),(2243,17144229513944),(2245,1071499419310914807825),(2248,16860746704530),(2256,14037734197265),(2257,12674015933009960),(2259,4582212389222514231),(2260,17477312729116),(2261,12803062398519),(2262,4581572602437062687),(2263,4439964179570972310),(2265,12885122160547343),(2268,10280715588487693),(2269,15829951401609),(2270,15691170269833),(2274,3826100226458157086),(2275,8326480673305),(2276,16378902418055),(2277,16036109831814),(2278,17480430468155),(2279,5280754788997532676),(2280,31317904009),(2281,19662107328025),(2283,15691170269837),(2284,16034767653517),(2286,17205151221402),(2287,8740315386380328),(2289,4582072343223893544),(2291,55937172),(2292,31721578089),(2298,66952863),(2299,7982883289625),(2301,8316453928327717),(2303,64072388),(2307,31998188192),(2308,24603868814),(2309,2183407246257721926),(2310,13766481484425),(2311,4402422316165802544),(2314,4258096022131628091),(2316,34273579662),(2317,8989294794986146),(2321,31192879752),(2322,66952887),(2328,54367377),(2329,17075377134292),(2332,14041767813261),(2333,32001859273),(2334,34288008375),(2335,16864779537037),(2337,5921439236297348),(2339,16310719302276),(2342,30645766805),(2344,9857681307480598),(2345,2183831177381321289),(2346,33204556433),(2350,17547133537422),(2351,34140124736),(2352,5174431337616544794),(2353,66974903),(2354,31736307369),(2355,130743),(2356,27836124271),(2357,16317308572358),(2360,4902630614198654984),(2362,8738255561640600),(2363,27835861128),(2364,8670227178548915),(2366,31998188233),(2367,5984022706571452940),(2368,16315023724741),(2369,4087445898673693),(2371,1588262417554745356),(2374,8326479101469),(2376,11422416409),(2377,5137346045616097292),(2379,25146780333),(2381,19672979750426),(2385,4258025171679781516),(2386,14588969297037),(2387,16317309628629),(2388,15829951401615),(2391,54365329),(2392,25550747299),(2394,20218437193225),(2395,16930540701334),(2396,19662508932622),(2397,8949346196012572),(2398,12392635386517),(2405,4602273061315110050),(2407,31057086600),(2409,185157),(2410,54368910),(2411,2032878054890896442522),(2412,54367247),(2413,60907631),(2417,8530729728574626),(2418,8670293209736358),(2419,8176613288387213),(2420,16386970978992),(2421,4494184052740403345),(2423,16866929109171),(2425,3391923839000918540)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31787,get4 s31787 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31787 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46cbd20469ef62fd84362be822a7c1411b5aba0c655a811a0fc967a64f95928e398e90fcd6ae8318bde92f8f420fc958d046d6ae831956a88f843682b811a59e94da64f959264599322ef8e3a4cd93260b680fe29d893a8308b7a450832644898aa3f08a4d046d6ae831956a88f84367bd803e2f4a0ae468926e3d0958e644992e0b68a765ae991203f8866046806e58998a55aeceb639d831271956af0329405046c3c22c08afe65f88b695b87021f4877e1938aee2188ba228e86360ae81195aad922644921a64d48c764888c664b55972ee959559fc0da051562b12c91410bdc2f60cb56270c9819a2f5561b06798d915dc5762ad4bd72cb82da2f583d10d7cb2e0b6835d582cb2e33c82da2f54ac32f38ac1572d39a03292c156dd72203295dd56cc0ca572543352e80ca50c542751580ca50955af5c580ca574543b53180ca50e55ab64fa1f2639496323d893625889aa64455a70ea96f9292c93629255a36df9ac60939e5d567d6b28d6976d44bd45620a941694894993ddcf768d398a93ddd12e3dd5053564804e5ca4f778d596ed0dadf960da49cb0b6a2ce69a46ff3d395210fcd67664d82da2f48bca21d98e636383b20fc9051071c9ca07186fd0fcd006404883a0fc481b2ed8819368c2566794c233dd8da2308559b7929b420949a7d565cbc254a557b092825667255770949ad155bcbee2c5929955ac02a59c5563535991229e9921539d66e50d8a7259a541f50780fa0409599507d4e6041941d557d6860419521555cf465a255435e59541554c97a8e78b5d552c95a34a54df00d80a6537553747e9535551cc2630e8d95169dbc61699bb5540d502676472b6939a0a1d09a890adc2b61ca55377a89a9a25d9e914c3c14a9218b5a4c3550369c85a669354ff7128a9a7ad54f353f94f2540553302784a9541c0de26943bb1679b5d0cfc33e0ee54ff53f9ad5529cc8e52955036f2823e78d53cf4f39c3d53fdb3e0929b5d53dc0361ca54f3095823a6f654ef1fd814553adaee6d68a9a6db51a74699a7a6cf825278d54a747194a5530ddae6d885a678654bf7689e0e1699b55520dcfe6c25063520906277251874619d9269e850678e53ff46093fe69e4d3334ca36552dc02e751519b1ae806d36ad19a36a54b30a0a25d52ac16e174a1e1529e4363cb484b2129ed54ffd3fe78d549f79f82526d5549325e9ea5522c0d6483400300084bd521c28274a54834189492764547b0b89559517cc9a37c45af69c9aa216b99d9516c0c675051fb47e9e9625e9a9547ec96e25c9a9d16ada4e6a885aa69c461b2bf91f9144c61a14445bf6f79ad616f9bb5513dda27a185be6d5461b18684ee13e9a4d186ddae6a784ea77943cf18683cd50fdea676a85be6d754235a58f4659a541b50191a1502cbd27bc54073d3927b3d196a949bd27a3d3926d33dccbe33d4dab36a9b3d4ffc2466f2439b54980fe5a2437b0e6837a2c753e711284524d353e3599967659a9672929966d4f6c44a4258f521d78e294eae35257a537750d927f3d19445469d27e469536f41da4a53d2d5fe3d296014d0ca6e59b532388f83727bd4cd730f8cd61fc94194bdd49a52b909a505529f83d842549fc25a0939b5d49ed4da3d094d548ddbb66f487426e251834609a9a09299f506fcf4e59a41b73588afa7bd400706d800606f52333b68e9e1ff40e308b80e27f648cf233a479158c42a15851df77c9dde2a69c1d46ae0c65f251a76768256006519b46699da08e99f5468d6763d09679467c6164a7519b090824e6b551932be8ce5038c0e208b443b3348ed610e41738528171462c5b67ac51874619a4e1429dad461c50213f9a9d418d06213f84e669849033228092240a5a64bf492b256892945bc97645b518309682426f64d5f1149f36357412725e812545ecc7232f92fe466919e7db903212f80027b451733508e0145bc07a31b92a6898a34517bcca617b9a6d45acca25f8515f50a950603f95ed10ececa10e515350f95f2040967d43ddf2a48648a32358dce1eb48972a68169223c8a222396622259635228d64a59e88a258e45630cc856143be4620868dd229990eb2e2a10d439d41655f810254e50cf5a5968a29b969d42fd5d657488fa57750af5a588fa5a2506f41b964a2299679429d446427c1a25a5509350d81fa59b507759d8e3a59c506f226888a598506b26f8fc9413d04e649888a63d504f22688a663650470eda4c140de38a5c643f32a08ab20fc8b81405d58a38e958d400d8e238e98e53f2cbe2457901a44994813eec0ca515819e5c6400f0039d293eac0967564ef311999291d1db2a1d19b513a9d84e23e98493a6c0ca06681a65324e7b76d9b6a1699e21398cd7285f4e575de84665df4e53119992d32dc3b267f4423108946a04194c5108c0fe03e97750bfc8ca0cc8cb60bf842138dc19e5de4dab69e82366f2499392989928564d672ef8bc654a4d3f1199529338c7ee10d4cdf23d8ab1134c4d2513441f10b88d6084841d) (ReplayFast.packedGroup 6 0x5058a7a56288fa052953a04099e28579ab11ddc89220b811a0328b520eb952a20a98a264396122cd83263a38bde032878e3f98fea196875280b992a2dd92090ebcbca1df82da1cf80ca04687f205284221de875a1dd9a066809a123838c860eb46fb36b915640482da0328e1e0f483b23a68122219961a50c43af81b835a0eb83b23fa86fa196a00e0f4902e3a6a37111cc3e22248b520468d1a11c87f239788762c489a626c93061ae8e05053cbca0328dae51882da387883a5c695ae40d8b7e484814e71789f23c240fb0f880fa04689625a581de20ba0c654995e65a9832288b96321fc96021f789825a290ae04181e243b969d258c3e203e8f46046966a077882e831950e57396720c8896258e909a588898259988fa1fc95ea04181e2302d0ee59b4af326f893a29b915a44389f9260cb52077a0c683a811a34687f23978b12269a23a4c1828e38149631f7a22e58845df1b483e23a78b5234696ca3818eda87a85de22c8861206c7de0f843fb04181e1099cb2620640fb4dd80fa25883fa59e95260f889d257982665a787ca83196a62d48bea2e2968a26096321fa8e4a591921a4509f5e96ca571260c7f60f8426729c81fa0998b528098d1a1fa8396591a5762bc89b10fed37603e89620f88f465438f463b889822f78b520fe87ca8318bea59996722e28a822c987f6588933e1fa8e4a58e921a3a3832a4508c0a4568f2224da4d10fecf46260966e4248e46599a18244c902a4cf83fa0ca91d1391cb528098d1a1fa839658e89b222a8af30ca89366004983437a0e91f2e0ea2d48d1a0e58999099d68a860913240a8fd695c826641796450e6ca7a29c96810dacbc21f289f9078cb363fe898103ed3760d589620f88b5203e887221d8892078967259e8a822cb8bde0da966603f88fa1f7963a3a383262bc966e83a875210d436b4ab92b60d58d1a1f787f23978e920f695b9078cf465a98b2e1f787f2591888e5808696436878d03ec9620f8836a07880fa831967103ed622426963a1f995ea03ea2e9078c3560468866078806e068839a11c8436809439b5998a7a03fa0c639188fa59c436b0f88f460da96320e68bce5a9909a8ba964603e905f1f996010e6e1120f8436b0f889620d586ce219806e06886920d589620f887de11c96465a2839a0c98b360da89cd1b3c43683a42c70f083e22d4a1ee4708d1a2e38bce1ff86ce0b18e0638085de35f8cd622f905e21883da0058ed9478c35603e915d398ce9e2c7802603a87d248f8956309a1e911cc7de2d4a1ee4708d1a2e387f21de875a397a0da2c68b1247d89a60288471258c11a50848c70698e610f8d1e250680ca0f8a0c664d43e350680ca47888c6535811a64897fa5638a962cb896264491660f897263ada50661649630b680ca1d582e60ea97250f8cb2e2a091e250680ca64f8bde046992223194d64598b4e5c983aa3ec832256a83f233c8f1a21980f63ff915a01b89620f8547b0ea82e54ccca9603282da51e527335c9271478d41a03288c6046933249b97fa831956a3d0959238e932651891425ca9122085916610ba04264c99162fe8b9214e8b0286243e30b68ab27c783e1468c93a4784ff726f8ff5231c11a23191a25aba0c664f8ee22f796766488bc664d8a82274972611983aa64ba02e4bc8ffe40198a6458883a26ea1765aa87da3ad51a323196ae3d091a24efe0c664e51a3046992646889d25ca51a359e8b5611983aa2fa8b8a64ca02e401883a493a1766454fd39469719276c3aa4bc48c75ab91a264f88c66398eea563811a64896760eca02e3ff9006402901220e8fd2276991242c96e1276d6762f7958e276a08a55a49db0678bc62a08ab22e084b223d89da64b9f0e5fca4ed4cccf424a049cf03fa4e123acb3603f8a7a82948c75ab91a2563811a648967606788c6219985a23a82d664483d247090062f3883a84c9569231d6e2048992259d819e4ee93be56382320b68ad60f49912401900a2d391c2852883a4468b862e28b8e2e484362ac88c67bf88f67048942273933210284121978b1e9718e2221848eb06788ea61651a35ab96da5ab811a3d091a2649819e5b796e383195695b7c2da6e193255afc89255a55bb1ae96ca4f5533f22a91d31fa963936ccbe20ca8e8a7d68ab50edc3b659241cf24e8b322f8832a3a28db2474411b8639ef62d495ba0469522032958d046d5ba0469ef62bfa0c682b96be5b7933e07356df03296db3d095915afcf4e54356275188e1e0ec96f956ec11a7bd8b52831a0ae56e96ba58981cd5aec02a5a856277bd8afe4cf9ef62d4a23e10b960a59d804e5c9560b7bd8b525ab55bb04695ba82ba0c607355bb56e9ef62bf933d56ec11a7bd8b5288f842e83195ba501d56a00a940556ece3a17194623d391a1171cf4e3d09729073c8761b485c67ed81cd3f0d5923d0958d3ddcf463d395b90bcc77e0bc4a4f88a8f751e9d896612990e0c987a5046dfee04643f30ea8322582411b046a23e7bd84362bf8fad)) (q (ReplayFast.packedGroup 6 0x561901655c8bda26f8ee60b586073ff91424818a9e3c289f688143672a086ba06f80ca18e81222f288660058dca0d9971e5be93262f689be0b591410d9c1be0b68b2a032863a048801637286fa810842e0d88bfa1b491662e38afe3cb8d9a4c991563e1875a0c992260d98cea03d8e0618182a11d6d89e6ea98951bec1be0468e3a1be46bb06f80ca046971a1ae86ff27495811aec1be04680ca18e812221998da0ec933622495291a7c0ca39494d519ac1be03292fa0fb972515bc892032856d18ec596005a1b621d43ef0058dca00f83ed06fc1be106c41a21c45fb574964e2ad963d0f8c88a17e439b23e8b2624e8991078c8fa2ed91a106fc1be83a839a5fe81e106fc1be005811a372803e0e68432831863a0788b523a582f20f89252347804a00e92ba4b492ca4a4925605188fa29b81066ac41e318e81e200581be8318dca86d866a59796a25a18ff65a6466b3d3966659b964a3fd967118ed1c22e380169338fa63dca4aa203439b0058552078866a10680169338dca06f863a424839918ec1be07880163728f4e18e439b59d943658e966659b839a073466b07883ea10685fd18ed65e5108ae65a645ff4708b8e0058dca00f8dce21d8f721ae8eaa3a88c765b3441b86d8015078c1e283a81e27da81be005811a372a14a10695de57895da57490be2ed8e3a26f8a6e493886e929914e33a8d9a446a0a227e441b85280163729f6a06f811a21e8876106a0422fe86d22e38afe1778f2e36685fe41d93e117fcf4e5a8969a5a1847323e8a6e752441b0059c0a8528dca7da81be11c841a59d950e58e967241d966e59983263a2877111cc2ee005441b1bf8016702a14a3729f6a06f8f4e51096425a8969a4b39685078c1e210b928a4a380160fb81e210b841a57341e300581e20bc847281c8015078c63a43795ce06f801617f866a543963a0c9943654392ae4ad8dca470966e59980fe07888fa1b2956918ec41a06f801610a8f4e510952217f964218e866b2e39ac118ec3264b692de37291c25a6968603f81e223e86ca5a845ff933801511cd28e4a283e106fc11a00592c24b181be5a483ef0bc83e31a7877e1d6907d06fc11a06f43af06983d2849922d058c16244342d73b982d50b9d14e2de89fd0b5c3b245842c7478915e0409511053df1e80b40fb1fd8435038d97e207401703e80ca0f8811a0059926038985e053972a0b199160ea80ca51f93bd0b1c0ca5ca8b520b187fa5e297fa0b582ea4ef42d70329926536819e11999328529f0e704894219a86460e5838a8ab9ae50b1c0ca5ca95924708bce2109939053c0ca61789d203293be03295920b5a132455901220b80ca6af94d9038c0fa03280160f8889264e80e21fd80ca41440e304680fa032801664983e220b8892536993a27495920b68ad664587de11c40170b180fa0eb887e0468bca03283e22d480e25fe86d22faa0c62e38b9200585de053958a56d990e61582d618e83220ea8b3622aa1fa6288106585414f0fb82e605345df696a50238142e74cc80ca0ea82e655f8842612414f0c480ca54b96d2392814d005c87e1b497fa21c83e22d4811a34685de5b287fe3818e02975813217f8d7e2b38cd6156801619988610fbc0ca613971a560884254a40e304683ee1b380e283187ea1de40e303887ea1e38776509478f03287761e382ea5b4478f0328ad61dd971515bcef220a43ef03880ca641984e5c683aa51f878d038cbca0328b5280991c234684362e18bce1fa87fa0e5838a91189ae26c877a23d8b123b68e2e91f8caa5ee8032038856e3b887a650994ae53383aa0fb9fa51e9c19e1e982ea6bd99ce0919ac91e9c0ca614857b11996d115bc0ca532984e626971a646977a0ba832a22a81fa2ab8c1e67a42c727483ae15e83e220b80fa21f887204682c620687a6046881a83180ca615958a20a990e03f856d1e9d3322a580ca4bd8ad655f984a39287a5206c0ca6139582626909a1e3457b0f8882e03e887e21c811a81a87e615e881a25892020329856562882a05a856d258c8b60d28e9e2d4a06a65f882e0328a964cc831249489621d48e61258c14a65d998e10888fa55f481b03294ca641984e56080fe8ba878f831952915ec8b60d28e9e95b83c22d491c23468b8e2f38eda15e88621c79bce56e43af0f887f60eb47773b883aa2a08bde03287763a3832a22a92f27e9943a406901e2c993b64b58f8a53389ba24d8a5d1ddc3aa03294ae625819e80b88fa29e9006402883a446921a3c18a010ebc81a03e83e21dd80ca2d4811a2faa0c62e283ae260878e54b9566560957e5628ee20ea9fa62c98a82018901a0a18d9a4ed893629695851e3c0ca1e395b664398a20c89fa62cd87f240797823fba4a11e3c2da1e389620c9922234995ad258c0ca5bb947a625478f032989a48897190ebe0c6032811a10da14a1de83ae54b956650589da560477b03295b620a952a27698a11ddc81a04680fa03283e220b889211c8776505958206787f255f9582) (ReplayFast.packedGroup 6 0x12980cd41fcba22e380aa02e8a2d41cc7821d7a0d925dcc6e25d85fd417e54e36546e37dd91b1165c5961b8505316593ed121c59612149631658961127c5961275047165a2d50d9c5960d9430f165830d21fc59621f4527165852501be25a01b460f183806d1dfc77e01b479f1e7806d1dec77a01b475b1d6806d40ac59655147231c8806d3eac5963ea436f165836d071c1c601b501f165937d405c59652d500b165a379401c5968eb4ffb165a5793fdc5968384f5b1658f59349c59634941b316581b11b7c6de01b447f11f806d1acc6b201b43db0f6806d17dc5f601b47971e5806d1bcc6f201b4fd716593690f9c5960f94f8b165938d3d8c5964f14f5316594713c8c5964fe4b671658b653bfc5968784ae31658ae105ec59605e4b6b1658b692aac5962aa41d7075806d241c5962414ef3465806d316cc5a01b4eeb16590b53a5c59682f453f165853d3a3c5968b84e63165a1a5397d18e01b4acb2b2806d016c05a01b4e5394b806d0fdc3f601b4b772dd806d391c5968e84e23165a3b1387c59685b4b6f1658b6d2b4c5962b44dd71659f8905fc59605f4d83360806d180c60201b4483120806d12bc59612b45d3174806d178c5e201b41d3074806d160c58201b457f15f806d128c59612844a716584a535fcd7e01b4d971658d95079c59607945931658591362cd8a01b41c3070806d072c1ca01b4dbf3ba886900fc03e01b43bf0ef806536dd41e5504d934e9a41e53a859e70a8a9a78445bb90794ea16e9c4e7a68a9a7af4d8f7a99daa16d9e3511de39e11d4d5f74a9c7a16d9ce9125cd5a288403f00f84951e7c03e1e741bf00f81bd352c03e5294d3b00f93d9349c03e3574cf300f929d0bfc03e0bf457300f857123cc03e23c46db00f86d90c2c03e0c24cd700f9c9d0f6c03e0f64c8700fa5950aec03e0ae4c7700f9095317c03e854472f00f872d0e4c03e0e44c5b00f8f61315c03e83d447b00f8479307c03e9714c0300fa5ad244c03e2444b8300f90c91dac03e1da4b7f00fa1c12dec03e90d4b7700fa2c90d3c03e0d341bb00f81b92dcc03e3d44b4300f99f92b5c03e3004acf00f91c52adc03e4224a8b00f9f35297c03e7cc4a2300f8c5d019c03e0194a0b26f921a23e8d7283f4a0347e9a9927fddae4629e3927dcd7227cd71a03295d5278dee665fa321276cc9e9774893836821d0c5d3c203292e1017c8920179f6a0c548930058892316844a30d84563c9a0c639f49bb114844a282935d264cb8e89c498300f8452877449f2db849e02a919d25fc3d6406403f00f8dd250049672368a4e73b496309c81663d6a1e21a7490f2718d4a28a490b63980ca59748934ce80ca4a5488b5ac80ca56f45275e4852636d430f7e2830d21fe0be259465b2c589a50f5df2a19683d62788ab121dc3aa851a23521ccb2a39082ea8c5486f0b782ca3d9486b2f890468e948672f282ea3928869218c3224078fee0d7484307b8561207d4f641c481b0c98e8a38e8771183c05600e844a1148a0a0768d8e18347a72fd8b8a37041cf07e81cd0c6c2da0c6476338887611bdc0461cc46871a1920e04e461f13d9a19185dbbe34e86f5176c5ba78d4497187861612585d91e7c016364478f6eaa3d22d0477f00595c11ded6d6187477725c99051d6e4ea1a74723005a5450b5cbca0b5439b29b83991bec4ee45e443b14b8439078ca6e07846e7142916d1acc0161ac46d30058dbd1b2c016242469f005879d19aca2245a43472a283450fdc3f648e463b1b986c917fc4fa519408f2a5808d15bcc561c8441b2f3890d087c22a00f821d0fbcefe86743674798b6a5e442f357980ca5ca41bf114a1de7cc412335c8bc23c2411b2e38dd5005c41a18e801637281be032811a04888660d982f222483ee33a8d1a57293924de93a24eb893a23e8a6e2c983b23b993b643f897d0d9c11a06f80ca18e81222f288660058dca0d9992264b98e62f689be17f866a1a797fa831958e15b802917fc1be032811a0d999220058dca64b89be2f6863a048886663993ba2f2803e274958e15b86ca5ae456f3b983b22a08b824048cf10d9c11a06f80ca18e8122219801637283661b497fa1be856e00581be0d980ca18e812204688661b486fa5fe83aa2f28dca17f875a64294ce053c14e493475b2a080ca26f846652e94c64bb914249345ff00581be0d980ca18e812204688661b497fa17f46fb00597fa06f80ca18e81222198dca046991a63694ca1be952a82299061f68b322dc98991bec1be032811a0058dca64697fa532863a04888666368b2a1be99062dc87da62646fb06f80ca5fe863a048886617fc3ea17f46d32f28dca032a0c600a8a822ca86d2013958655c8e3a26f8ee64bb86051b4c3aa03286bb4cd95810d9c11a06f80ca18e81222f288660058dca1ae83665fe89d25c796fa3ee942629c86d256d83028f3a20623da5251b4c3b226f8bda2a082d65d2436706f80ca5af86ba06f80ca18e81222f288660058dca2a08a962ca8366))) (q (q (ReplayFast.packedGroup 6 0x16a83662898f02385896116ac0aa02791a5136d19e3bf934d134c03a213885a1c4907e0ae934d122c17e08c803218d848a2b88efe02ba0ae275801613485aa37b8901134ccc60568ade08c960a108448b331841218d9fee2b78812102817e065803a8318016203848a28c83ce2459fb5122cbd20ae8bea1c291a1065c23200ea0c67fb815a3318ade2758016132881213484da0658489136c63647b80322b88efe3d680ae96784da37b85aa5ab8421136c902108816a03291de2c1915e13a9da5134cdc643f8e01132cc3e30986c2134448b20386c212291e5065cdc67fb8ade2f480163ac84da1f486761b08812299875e3008dee4648be905fccc6100841200c803a1028bd20058d26065817e1328a363618a3a2da417f0658cc6100803218a864e00ea0c67fb8ade2f4801605f89167ed80a224797920d98d7a2838d490d1d66e29d966505fccc6104819628c8d867fb8d262f48a2e05f80165b08712271803a288862a1978ade4fd880d065cd263318402104823200c862a193803a1029fee2b78bd20058ae23bf80ae2b58d560d18a2a264890e05f96c21c486da0654d573618d7a285a02a352cb8282e880d2b5c4ca28a8d8680a8a3b2b5870228e44cb132817d349ccc6100862a1978cc62b7881200e80320058e0237f8d063458b6a2b5903d339e18e0569fee3dd8fc1338d9120329685331c2324c84b7b05696092c8ce3a36b415b0569ef62bf8bd23eb83710f8cd4a380415b7bd8b562c8a0c62f491c23729fee810815a55a8a820f88b7a59b9666573893a86d964a36ca4ce58e4b7b2f491c27bd8b222d5a042831815a7fb956a0f88a823728b7a561957e54b893a3318db29339565331e1b655c4b7b38e9326518a3ee455918a3e19fdd0f8e0c67fb9ef62d5815a55a8bd28108afe59d958e5c990aa3ec415b7bd8afe7fb80ca05686d63d392da3738b7a3cb415b7bd8b563d3a0c62f491c237280ca7fb801654895fe5a68cc6810815a578868e0f8a1b65974cc703295fe5579686005814a5108a766a6415b0569fb639748137fb8811300ca3605fa2d9037c9ae26980de8bc4b0749194fd108c42243949036a59a9e6988a022409a4d299c80e20486d322c86d1284d9aa67085b666d49c36498a7a64549834f394d9259c396911494f0348981244d0f62449ace0959b95244c24a38447c739c9cf66e9824268c47a759e993a5ff985d1becf4264540fb03ea0e91bad66a599943646d95e90dccbea0dc8bf5177c0ca3d1969515cc48235544cb1c096c1089c226002916a33199f1001cdd20018a610cec4ca201422742d9159065c8121c0880d04ddaa269e85b669340bb5dd8a7a5de4007086862a02e80060658d4e3748136323a1d5065c0165e4852672b80ae502413706d8d9637f400702e862a08a864e195821a3748dca005935a001a0ea7fb8a1210da0c637f85de80a87f61fa8a4e78b8a4e1e98a4e4cb400716080ba18a822a193821a374845208980060ce894e3418dc23398b8a2bf85722fb40074d6822a065822602e862a19386560868dd230b800604d8dca2938ce27da896674e9ca671f86ea932855a86f9d3e74586fa25b9d351bacd221559a5a68a9d36096897250e413730b80ce903a4fa1ba84363969c89001c1b63728a4e0059d1a3728a4e138843604da0c637f85de39da02a00196ae3ad45734318435065c22608a821a06587e22be84362fe40076dc9e527709ec20019ec5065c656374862a08987d6138935a02e822a0868d622968b8a15c8d22065a02a37f419737280168318bea1778b5606587c62449b3e78d9a7a39d82524a18f7a79549132378e763ad912e568825a36847c749b959a1e9db5679e9da20019e7d15cc62a875433b3168a223458df9089d35a18a822a19386560868dd2114822637f833a10d8d8a15c87a631687c61c288111f1d1a255b87d10cecd8a15c8b560ce87d21f687c640e8c5a8218566875476b6869a221399a15089c62a3748dfe18a8dd2362a1d6704a08e34a894e3708b8a2e5880e25a8bf502ec62a05d8dd202e8dfe2da85d502ecdd218a830a086822605d935a163876a02e8d96374862a37f430b329909502ec4523588bd23b089c22c1894e3298a2e34980ba0c2476b11480aa91c81ba2f4876a2449fb63004a6329990ea29841eb03181ea95a51b306e885d468cafe9724cc74d89579125ccc612551971508fd5463c65e0a6518b5bb80225be517b0d282b53c0ce263c047cf13d87cd45bc95a051503f1ff8d1e20146af20a94c623e94c9001c2560208c8a27b83761ab903e0329f9e001516b092823e67550b709190b5456dada096957506ac1aa7b447c71f18a924e151331ed87b219d50df437867d43fccc6334867543ddcf66c5823a6e950df1f08679436c0ca54950cb3538d95078e15a07891263c190f536bc2da36b9f1e54f478f26f922a35a878d42fd61e032983d42dd3626b682366d150af16483c233c509b31d8ed9425cc9a37e4b7b2de8e01422cca6) (ReplayFast.packedGroup 6 0x2ac8eda5058e2e1fd8aae0ba81c5219c0f60e5a12250546d33d1813e53280160b386ae0ab94ce26f8d1a8448b922e3943620a8a822f08ee22d48f0e2f784b20b583aa52e945627494161b48b0e7fe88f638b91f11b4c82a50d94160b680160c994ae1f7997e22d8312260865e21646af3d182ce50d882a2a0813e53280162f794c61ab886645091561b4901250ca2060b589e62779e929409ea5219d4362ac886650587f607146d33d1813e532882a50d94c61ab89165339f5e1b483aa2eb94551b4cf4604f94ca20a943653186ae24594ce2c99b7a0718bae3d1943650980067e986d252b49172c98a822f08ee22f789be0788a6e2438f1644882d6458a24a14e94ba0ea831e07b99a6515490f2f092e512fcb262a08bc289284be45092750b3cf0e49b41af3568df501fc07e3da81ae03282ce49a926645f49031509009111d58a032951d10fc43e1108446771487f3508d950eede160ee9e351cdc1c61cd8f2520dc7b68dd48131a78f2607142b73b58b1e1ee82b51e7c30258345a71699ad51d8cca602c84a515ecf3a3cd8afe4d94573121a465153cd4e3298d95143cc8e38042b315c96210abe0c62d4813e7c387ca34689422668fde8ab930e15397ca4c18e3d071c572588876208c813e61381c637281d2374985e83196d20dc9c1261583aa2e2984a2a08b26415933229689363d082861439859071c57204f984e5888762614879e071857a2e4857261296221d8813e613819e08c80167e383c2556983e03f90b261582b20ab99d91e7c57204f984e1d88a7258880164708bce61584665b489d20c4933271141c715c985204f984e5888016612879e20496d27e3842a4d585622f3863e61581c63a99d1d204c93a1d885720978c32040832a5d587e260a479f15c984a61496221d8813e613819e55680fe09989311d8c5721e796d21d8962204f911e085882e5fe916661398566148e763ad83124cc984a29b9c651e7c5721e7955a831985601396211e7d7fa1d8477f0ea897e88d476315c9499132c4ca2a2472713b8cf51b6cd6a497467308c9cad16ac13e72b457303285720808f4e3e9962d15cc0ca3d19631073ca76073440702a8405159de0618244cb31184c9149c07a25d430f0c3887d135c27226d44971148495133c7be1d843ef22ca5622a288560fb871e28844571158e1a28844bf2f68af1122cc2e34e446f29c9069101c73e53743472f290c1071e5025f2a15e38f416329c88fa071824e09081627c641d308a81d108dd14e492914e446914244888fa2eda4fe08d85390cecca651741d33748a61071c70e08e826500fcc5a466803d056cb8e523413f2de813e7fb81c65358f4205641c70568f422f48b7a7fb81c68109725071dfee2de8ce60d596e20139675056cb7a339815a2f49fee07181d28109729074d67a0d5804e5b841c72de813e05694d904fc13e88f417f64280ca5a0413f04f81d237b833a071817e96aa0ae3319fee0568ade08c80161b0814a0b1800a5ab834606699da67d9aa619a8a462809909074c1c6831813e82b8cc67fb8ade08c801637c86c2074433b071a0c604fa0ae3319fee2b7823200580ce1848df2074c14a0b18339071cbd22fa8b02831817e04fa0ae33182320718ba61908425071cde628d8a2a02b892e30d919a1909016297413f071848a074a0ae05f8cc67fb8ade08c801653c85d24ff813e01184061cf89ea12f84ce0929d9270b874e1d09e4611b9e29133c73e76a9c461d387427ab846e79944bf1cf92365389be211bdf927d589e1101ccc62b7a0ae0748232005817e4ff813e02f80da10184e212281c653c85d203389d6133846e6ee9bb612f9bdd11bc24a7a99daa778846e40b90427db8f8220d9b2d133c0be03680ce27580167649e3e77284bf11b902e4109f6e3e0883612f440708c814a0b1918269e41c712280ce005934e08c8cc618381c6074817e7fb8ade31585261018a5e19c84ce135880d149e0aa102c80e4c68805074c0163318ade82b81d205f8409074c016033877e0748811122e0ae05f8cc62b78016102c23253c8faa4ff440362a8f42629422300a965905fc01605f80ce08886120748dfe381865e4d3931a4c441d30748571088c17e46682210cec5e62b642237fb8cc62b7881205f80ce10082322f480161838bea82b8dfe4f48e062bd8d5219785661e741978319fb505fccc62b78232005817e38781964c5822282b8232387833a0b1c23210880ca0b1433b6769502693862a16c9a79088cdd64228a31065c6c208c8cc605f8e1e1028412831801626e819614991e605d865e2da8222335801626e8bd282b8e028558d065b087260ae419708c8cc605f8e1e2b78016469a0ae847417f005848a1b085aa331840a100841205f819600e801608c803212286c213682ba2a38d7a3619fee0568ade2f491e62b88a162898b823c08e16258833a37884d314b8675122ccc61028402104817e065803a00c815a2b78232005881212284d21368d7a0ae8a8e)) (q (ReplayFast.packedGroup 6 0x3d190a5087c6c2087412718a919a00583ce8bf8dee530864639e863e18d86c61b094be3c7845e0329b0a6ca9b3231c84ee049942a58095021b4a4ce0e5880d117c13e1b186c206f821f9338552054880d06fd4da64989c229c9c1264c415300c8dce11780161b1919a1b0813e0bb8dca2d59cae0dc88260ce8b8e3cb8f362c4862618c863e0f3a2fe1698dee328a4d64c286e900cc15200c842a4d185f900cc6c2203845e00c8c9a32b81521b08b52844833a3b68b921908b1a1264043027814a04e8b4e541403311786c61b08032010814a47f880d010c45e00c8ca237b813e46686c60549cae00586c226b80428bf94c206f880e844898225889c647e950218c888e527943906fc13e1b186c227280ca02e404311780323288dee26b815207486c604f80161b0862214489ca26680ca25f403311786c200c8d0e203403304f919a1b1815272b80160f3862a189845e30d8c2a1b080320528b0a2d3859242b97b2028865900cc15204f919a1b19cae00583ce18a845e30a8626513804200c85925ec8b162c094fa00186221b0896272b943e26c8999010c152189862a7b9862218b813e46686c672b845e30d8c2a00586c242b821e010888e06f89c62c0a075087c3c222f821e1628cf1126cc361ff90721268c5d17ec332105863e82c423f04f8a724a08f46648415317e845e00586c64668152329833a16a862e0dca28a238415317e845e00586c646686c216a86ce18a815237b8d0e08f880d1b3c3728a28a4e52f415311786c246686c616a86ce3288c9e379813e318801618a862200188c620388260e283966b889ae144899a05448c7328a0c683a91fe4c2851227846cf005894237c45fb1b186c217e86ce20345fb466828a189845e00585fa37b8c9a0f345fb19085fa1178ca637c45fb190863e18c862611780161b1919a1b083ce5308ca2361a2fe2098a620e589ae258899916fd5ea5e097765dea3be23144a73d0978508fc23e209445f17e8626114872e116862e188862a26484a611780161b1919a1b089d22098b562fa823e12885be1d7944916fca4e7769bd67a19e8a6d582aa79f423f50f85be49b824608f839667649172bf8b1226aa08d17ed19a1b0845a00589920f384a21d7844a12989d22d58bea2e28b8e05688e237385f9238c8da27746eb14491fa24545fb24685c32b38f2d116d19a129828a3798dee35a84a611780161b1919a1b0868a04fa0c636585723148d4e35188260e58b5683189d204f845a37589225eea2fe540896626c802e00c822e2c485a63cb824649b445b0dc8b9283189ae116a2fe54091fa338943a094a2b5116c9ae04f8802116875e21785c21ba8e9a8ad95626d745c326b813e03296ae1cb888223890d24359f5e41e9f2a17e85c22809cbe5a3924e454428b04f8b560a244a711786c2203445f11780161b1919a04f85522d484a603287f683a828a10d8f46177944607481a2451969d272c6c24ea450703285528d444a7117855204f86c646686c2129976651a977a06887f654e8326831978227293a9129c0161178b5204f84a611686c646686c21fd89ea37b8bfa365902a353828a8bf94c210d850613b81d25398e9a540a3766cc49eb1fd80162d4845a1b1919a1b089ea8fd862e1888a168118149285c96253e8d1a3b384222b649eb04f828a46644a711780161b1919a1b089ea129499304f8991129c7f61294a0f401900a67644a72d4813e1298a164708d1a76a8bce0a2a1be28394e5285c4220529a4d129c13e375900640284a62d980b238c84226829a966768786271813e7379aa927ac45e00586c646686c20328f46154813e72b94465a581a26ca8dd640287f638c82c667649e3154813e38c89e65e0977602ea1b25de416b53a8169225d28627b9aaa6828a9a54a47cb0069e9271188967ab445f46686c207184a21f2902627a845e00586c6466813e72b89e2283943659a81a26ca4a0f3a69b29278d19a1b1813e72b902600580ca2789b2a3d1909d27ac6c2279919a1b1813e72b80161b0946a57a819a6d749e7032a3511f2c6c246684a227986c21ff89d21b087fe07180161b1919a1f2813e83aa0c672b838a5398e9a9799b2a11797811f2cdd240981c600586c646686c21f295ea58e967a573845e22a8a6218f9da11f2c1c604f87ca72b8e9a45280b9279c1c646686c212880161b189e60328f4604f855272b969658081a245249e71b189e3032902649f49df293a2f5271c0ca3a6842267649b72e28c15266c0ba0328f4643340bb02e9469264c6c672b9199260c8be8a2497f052842200242cf0b394d925dc2ce53680ca5114963528850613b9a61109c4260389179250c62e0f3493310d800d054dc467789bda7ab9daa0549ea90a2cbfa0a29cad247cd5a350934d245d46e5ad81fa5e348677109c4627b9aed1b4e07208c80fa40946af50580ca50442eb53580ca51042cf8318f4604f94ca2f082ce2d4882a83a94361ab8d1a1b48fe6450886626b91f623d8b12) (ReplayFast.packedGroup 6 0x1819db2138823206b9ea518ac0161b5860617b8e3d189dbde09e9d29188c0165214607151954d17ec6aa3e592a517bc27274a45cf0a39d2916ed48638f450f1438d9515ec0161b8453f005a2dd14dc23e64b44cf0059d25003c01600344af005940d127c016357448f0c8a001117c54a38144073218f2d0f9c01a89141b334c9f8506ac54254c408302081a9051c55605141af01d9551068c0ca3d196a6549a5220bc40a700681ae071813e00581a22a580a638f84866f38e4a51d40a706c813e0298c4a12190524128e063b38e4e1ff97fa72b40a706c81a22a581ae07180160f98a122a880a639f8d0e38140a70b980ae0258e32029802e2d480166ab840620489563a7a4f10f9c1b20688a96071813e2d48d4e6f38d961018e9e8c341b30688a9606b813e005860a4d3a01e1219bce0f941a306b813e017801606c848640a81a23288a22353860a10fe01e8228669068c13e06c848606b8016068860a0f9a0c66f343e710f813e8ff83e600588121cc87361eca28a844443f04f8f89068c13e06c848606b81c62d485520058d4e3658c9e8c3a3fe3a7952a101947606884ce10f81a659c8f465a9443f6ca874e6bb41a304f952a07180163c9841a20a81a21d1441b0778311101c01610182e506cc1ae005934e38f82e602981b10b9c16e04f81e506cc1ae1238016204904a0058e3e284813e2d481b20778e062a887fe3d48eca1ee923d06cc01616a8e3d06bcb5200581b23a5919606b8eea3fe8b6e4118e8e3b68e9e1ff97fa0068df612785ba19782e506bc536347a00606b42e736a882906bcb5234781b214d87fa1068eda14584e23a581c604f8eba01780163fd84ae3988c7600d82e634b9d0206b8d4e4e9857a364843e31a882a54a81a21179b326d4869238393b214f8d426da453f33086be80841af06b919d106c1b204f8ac632b8d9638142e704f8b5200582e61b5853e3a392310b9d1960a582e64e5919d0b9cca62db8d96347917102dcb3e2f380164d6806e8a3871e1c680b6106a29633682e516bcaee28845a740a8d962ad8699164c01a381458f3108e05162c4fe1399a65131c4c676f4587414862e38f457b6d8945278e451b6c29cba73a45134638df9131ddf61399e4d128c096156449b3668a49117db3a6d3874a6ba43b70ed83b256943b70ed95cd116d6a20329935108c0ca1a595f257b95fa57d8bc2058439f2bf839e2b343cf032868e3d2439338d94690ced922032969100cca7200c42e70f3919e2b4861247642ab0068dfd0a2c19e2f1905688588fa0b9421f83e8ab105ec69e1b2873905ac51a8dd41270b3a0c620a943615494d604984c61ab93264558f860089fde52b412752ea0c620a85525358b2a50d8e3a049415383194363ae94ba20a8b2a38e926e049c82a2a08ee62f283b204f8dca53294ce010c4b218140332f1819e31e88ee0b0910e31f401b1b0919a05e801a37b85ee329845a1d892422db80161b1803204f87da1f78e2e37589ae2d987ca01088967a59a963af8db5010cdd605a8a0d00cc6c2466817a375801a37b85ee26b92422db80161b187866aa9b6e7ab9e9e04f9285006c01a01086c2466817a00c8aaa1f681520064033049a1b600c412700687da466817a1b084a2010862e0ce401b010862218a862618b86c2466817a1b18126087858e65f8436006421f010817a1b0919a2aa86c604fa4723758b66005a4ce24187de1e196ae55a94ea3a68499063d59e5dc8889006cdd61128df20ce8e463ba83921c0801a46888321f4401b52a82460069a3e6869a3a67b82aa6744127010862618b86c200c818e2034043087812637a86c2466817a37580161b1804226b8421087c1263738032190864600586c646687ea04f828a17383728bda28a5ab821d049c1261b0919a05e815237c87da3ba41271b0919a05e8dd611280161b1893210880424708b4e38c8b9226d8df20ce89aa20381263ba8c1e2458b1623286361c287d1010cdd63918041108c14a09185aa16b42470b184221ab943a0328106457421f0878e9a6d989f635c904d087d06e573417b26480dd049c8a282a8031037c126037821e18b8626117803205e87ea5ab417b1b18016037821e001812618b8626117824605e8436748417b46686c600580de0878006049862e189845e09180320d2a0aa5ec8b922e78baa05e943d117c6c61444247032813e091421f03780ca049813e00586c646683ce0878de68bf8a62091cf4606fd69e5118a725a540df049813e00586c646686c21178e9a06f83ce6b58dee3798e7a831a2fe2988a46533992a646824629e948205f8b4e540930603788660e582da56141bf04986c618b862606f851393388a215e815210d41bf144862618b86c6466813e1178e9a005858606f45131b1919a04f845e3a684ef0059b5d117c12604f80161b1919a50d966a068845e00194e66d7445f04f83ce379a2fe29894e5049c13e1b1919a0498e9a117849b50d81a259a445f1b1919a04f81263a6821e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d485d6180805e0f6801a1548eba1388d1e12087fa1f98eda0c485161db815a172882e224822605445cb29388da1b486ce1b085ca31b9459056c15a2fa485f178a41a19e44cb22f935a13285f50a9c2a601c400f490800d005c01654d451b0058519216c0164f943bb00583b9215c01621948130058811214c016247484f0058ad90fbc0160fb483f00593fd04dc01604d47a700587a5136c016136403f005803d056c016056482b00591b10abc0160ab48030058d911f4c01636345f700585f5183c01618347cb00589fd1eec01626e4367005836501bc01601b47970058f6d1dec0161de478300591a51d3c016461472b00587291d2c01648d446b00584691d1c0161e546f300586f1159c016159473f00597fd1cec0162d24737005919d1ccc01650b471f0058ef11c6c01620f408f005808d1c2c01638f4707005a3b91bbc0168a2460b00586091bac01651246e700599bd1b8c0166db46d70059ead1b4c0167a046cf0059dd91b1c0166d646c30059e791afc0166a546af0059e111aac01678c46a70059e911a6c0166f646970059e411a4c01674b468f0059e711a2c016705465b0059da5192c01671e46470059a4d190c0164d3463f0059aed18dc01666246330059c5518bc016710462b0059bf9189c01679a46230059c2d185c01679f46070059a0917fc01679845fb0059c4517bc01665e45eb00599b1176c01621545cf0059e29172c0166a445bb0059dc9165c01676445870059e3514bc01667645270059b09144c01676a45070059c4913ec01677544c30059ca112dc01673a44770059c1d110c01668943f70059b3d0f3c01669e43a7005885d0dfc016213430b0059e150bac01669c42ab0059b9d0a9c0161769b5d07fc0160f088be21641eb0059d21076cb560e941af4ee80ca4b6400332f9f827ff800283741733bb88fd054c15225d85520ba415325d8f4e86d8151055c016418410b51a8e5657a40e737382a9031c4368528149024cf4e57f408764694ca5c6990634d958101cc01602480867ae80720318dce0b340c702480720328f46511855269240bf00580bd030c01605981da02fc0aa197934d024c0160069e3e7a982566d9824a6f7825a6a8813e8aa408700686ed01fc43a200407b38885d101dcc92115407300580720069e3d01cc01601d9aa20319e9a01f807a2398072113809208c868a0219bde0a580c202f8dfe19986527a19e1e4d388de110815e38886a62dd90860a98f6502fc0166a880c21a29e9a7a9897201e9eb226b8dfa14292a619986523738f8e7a19e1e5e68fb605785fa22681fd021c0161a2807601c85ee021407f005807203980be00b80766a880c67a6807a024813e08c9ea625c807e78f82963818dfe83197fa8be8f52713810a13f9db21999dfa0df9d7a7a19ebe1d788de2a6884e90a98e1042c10a3e6908e1a8407f0058c4201d9aa20319e9a7a9897201c80e66f780be239813e08ca0c65fea2fa3d49c4e6d989ee055952a29f885244e9136303886e01f40c70068e0604f817202b8c96031417301d80720068085031e0c65ee4087005919e193829501dc01a005807601c844e04f82327a98dfa334a30614c9e9a1e886226d98e3e46789ee021809e0c28e46152864a193858228883f61cf87066f78e0a0a9861679b40770058072194948646740730059dea01c9aa2521801604f9dea01c9aa201d9e9a8c180c67ac9e3e13d8cbe024823238f8dd62ff8625031c01604f9dea01c9aa201d9e9a0a3a0c605c40770059dea01c9aa201d85ce0059eb201c9aa278f80c66f7826e09e851246740c700584f631b8cbe369905a45d8cfa25b9ea501dc01677a80726a8813e08c807676c801a78f934e38f84e640785ca0dd40770059dea01c9aa204f80765219b6501dc0161529ea627ba0c654a801646b87823a09ebd01cc016024823201c84f213a84fa78f9db27ac8c4217a85963759b667a99ebe7a689ee320885101cc0160248072031895a01d9e9a06b94927ac41af04fa0c6696407700589727a94073005807a01d80727a69db27138cb292640c700580c602482320428f9e45d81ae7ac85264bf85fe7a69db231a8d6e1e19ebd06bc01608c80c60428f9a4238f9e44f809204f9ea629f81ae46a8c9a7a689ee6d9900617a86a278f41af07aa0c606b41eb0248d1a141977506bc01676c8232031810a3e490323e39f6e0f381ae07a8c624f743cf005809237a9eba5fe8cc220387a213041eb0059db208c80c60428f9240c813e38f81ae07283765ee9e9906bc01608c80c60428f9a423809278f934e07a9eba247858686d83ce1aa4093005813e08c84e21b59e3e1819db238f81ae7ac8d1634897e27a99e9a322809216e9aa225c862a09c9bde03092a611d8f8e1cf9f6e14b9dea12d87a25fe903d18ac01674a45bb00586d618185b906bc0161b5860638f94860058cea18a9bde1b5860638f934e05b9e3e04f9aa215681ae1949eba1b99e9a079c0ae07941af005862a6f780c2) (ReplayFast.packedGroup 6 0xc98e8a25740bb1548f4e242408f3d38552032808e3729699023c08e02ca1b624280ca3b9893a5108a7604f80e65a48d6a26f80ba449a0b614e8d9a07b88d61eb40bb2f0911226389fa3c288f623e8e2e8ff96a1023c42e023887a242408f032836259097fa03287a202c95222cd8ee6085969a10ba23e7da96925a882760ac80ba03a808e01c40eb35a873902ec9be02c8a6e23e959638b8a0a85e836a0618d6a1c8880d02cc0ba15480b23d38ce102ec0ba02c80ca5a240bb3d180b302e957e02c9716599939200680ea6458552235a1b6373a1fe1cb9ac233898d630a8b8e8e3839e64340eb04f990602c9716074817e59980ba1d594c60678bca3d08ee2644800203a98d60eca2063ff87f212c82c605285ed03ac00204f99061d594c655f96664e488be0f087de62580ea6438fe26e083060be8b1a31740eb0c9800206787f20b18bd502ec0b25c582ee6458f42029991102cc0ba50e80b264485526458ee22d496660ea8be22f280025fe9ef655f90ee831990605f990e26f8a821df916222a88a63ff98966359fa239440bb02c99120fa823203e800102cc6fa3ae80b25998dca04f97fa05f990611994c502ccce255f966622ba0c664340a71fd8001024c09203280a63d097862d480b204f83925de946a04183562f780ea2faa0c610d8b8e5e08a820b680ba0ab977e26f8a7206383ae0b585f65db40bb032946a5dd80ba0a2418f0b68ffe0f441470b6828902ec13e02e410702480ca02c813e04197760e4953a02981465ac83aa032813e5de8f425e1a0c65e0a1921fd9755051c092032953a029842a03a410702480ca02984a602480ca04f977a54e80b251aa0ea0ab842a5df84665ac40b304f809203280a65de80ea02480ca04197820298ee23c38bde10b843202c96b254e83aa2cb877e6de88828f1818e5d5810b1c086e9041cbce02c40eb3d0a0ea5e140b30298092032a11212940a702480ca029977604f977a5e285525e18dca5df80b20e48a6a831978102cc092032978a029977604f977a372977e29b85525fe953a831978216f82da310878d029c13e02480ca5e280ca15497868528dca822977e5e0a3be2ca80b202980c735a80e502cc0ca82297825fe916654e94625ac40a7032977a26f839251a846629c96b2886842a0b69539024d5ea8d495ea1548091022c5860f389721aa402709c84ad000c13e0228cfe3438d1a02c801a01780021c2860a3788d4e4288c762888b520298006844935a2e38ece85882b62c58956009804603a884a1a04003022800202c801a0418d1a831814604280ca07180c60b897fa5b187aa05587ea8e540c71a2862218d84fe139860611d843a1fa80c5051d3721069ecd042c0ca346818607197765dea0c61039781041c00204185524ea4107041808a154814604285dd051cd1a1549555042c08a0418d1a000810a1ea8fbe054410b15481c620ba0c607781a1041c0a6022966a0418b62346966600095ea15481461ea81c204241473ef97fa0b3410b52c8bf9041c08a346966600095ea33f8d0e02c801a154805e5438106029810a190858231d8a222a381be0258ed6522814506fcece213410b346966657a950e041801a378810a3ef800a0b38a6e302410b21780c7025967d022c0a61648d8a01783da00080b200685520718b523b68e2e022882e5fe8246380a112831934a1ff868a18885063718b9206885020fb978257a962654e408b1648d8a01783da2d48eda2a1801a875800202c8552022a0c66f38c3e0cd874e2748109022c59201783da2d48eda00080b215487fe8318d8a2a18e2e006a1d603389da6f38e16022874e1a180c6025834a2328e028d78609022c15204289e64ea85f65e0953a5de8cb65db40030068d1e38180b200687fa00085960298b5234781c601783da3b6a0c60c489da188874217340030298b5204f8d1e13880b2071805e3ae81be0008742022824612883da3b6824a83189d9092c62631ca0de410903245d90821c9a0220f284fa1a3866617f400334787e60298b5204f80b20178002054848212883da3b6934a09244a3006870a1908df61de8652128424b071805e36284ca77b85fa095825a092863e1caa2aa1d244834d2843618a400306f80a62d48d1e13880b200681c6017823238186a28a68cca4d283da35f90861418eda7e080021158b5e11d852a1ca41bf347801a87580b215481c64d2868a09181be117e0c60b841bf04f80ca3d181be144424715481c620ba0c606882e1056c7b61bd84dd02cc0b2006845e02c801a41280b2029801a05682461d18e05108c102213410b04f888a2798109091c0b2029805e1608c763438591056cb5202c80a60068246174939e05642471bc87463b640b30298d8a83181aa029860200680b2077815b1e0815102cc15a92380b202980ce5f28e321808552071824610881a20b885fa215877618b442300286be181852e0b889ee17742472d4801a20b8752054824618183ce10882e1056c0a603397ca)) (q (ReplayFast.packedGroup 6 0x1168a8221a40fb018890a032808693396422218dca02d813e0ce8a722b995e22358615030c0ca0218062242813e37297fa0ce80b60bb81522b995e102dd69a032992d021c0865ab96762f2806224283b23b9813e0ce81d21d5992e0b3823e1b98edd021c06224296ae64f9726229972659d808653597fa831958e3ec8459021c13e0ce9726018890a59d83b208ca02e11983723ff992e2e29f5e94da1c9018c0c2021967604f99222f180625c981d264b94d253580fa47080b2058845a2cf819e22f84625638b3603f884623d8abe0b0906626fa1b614d83ae07580b503ec08659d813e64880625c981d264b89be86d94d2535853622f84625638b8e2f385f664d82da0eb4063021967604f992286d993e0fa8062535a0c60dc99362e284662a0992e374800685d8a5a1bb80b224d88b22c98286629406302196760ea813e648a1b664f97fa831958e43b993605f992e0b68b2e05380b24708ee23ec9b7a0188882616810a62940eb3738ef69318dda230935a04680fa11a40c303a80ca86d993e0308106006813e64881260b394d25c99cf67968432563817f2f780ca3c78f12831877e64d412703a80ca04f992200680c286d993e08c819e05f8a6264b81265c988be19f935a72b9b4a3c79b4105fc0ea032813e648819e0068106030a1b664f81ee05f97260ea9f623c79e5905fc1ee03a80ca04f9922006810686d993e22f846208a958e64b817e26f91222948f1e792417f0678fc6443826a7dca2e666680b207b80f623d8b4e20c97b1049c8ee4ca410703a80ca04180ea032a1b664f8ee20308bde27581265c983aa83199362a0817e5fe90ee563992e0c8877e0f58b2e3c6901a3df8a42841417f5358372558a47614d412727580c203a80ca53481265588a7280d992d030c0ea032817e5c983aa04f9922030a1b664f8bc62f780ca0068dd264b89be3b89fa217aa1e505fc13e03094d272b80ea0329922069801a0fd40c304f80ea0328dd264b935a366a1b664f992203094d25c9817e29b80b23b8806262988b21bb91c105fc01a16140c303a80ca6488dd264b8dc6006935a36681ae535819e29c82625c983c222f81fe01b8efa2a28c5a1908736030931e109411b37688c222e86dd03ad676021c0ca86d9279008e0c6008404f8818c660394023372813e05f855202380b20138086054843604683aa008992e646992a21c81c6493914e44191be02e4023054813e3598552008845a54a81ce09798a204080e9008c15229d813e154824664881ce62680223ab8e3a6368a563b986da039411b372813e1548119021cdca04f817e154808e02c97fa00a8a8202197265c6971e40d952e2f6893a06f8ab20ec91420ff9189021d7fa04f85520ea808606f992222b958106fd7fa154814e0b6958e29b893a38e927206fa415053c8fa29b8b26472878e0698c41021cdca04f991a6e69585013cdca04f817e154808e02c80865fe8bfa00a8afe2fd8b8e3cb8f323668882053804e3ec9585013d7fa04f81da0139581076cbfa2bf8bf62e38f2e36697fa15482166ea82da563414f5c9971a5c7866e9294087372813e05f855202380b2021811b5c9971a3ee971e29a9721021c152372813e05f855202c83aa021992e646814e64a4087054817e04f8d6615480b202199360919921021c0b224e817e05483aa04f8d6602381ce34d80860978c3231e824603d831e0b081da11140870548dca04f80b2021989a2fc8eae046424706788ee23e910e93f417f154808e02c967604f8dca59a966e831967205f82172fe839a2bf8bf6366926105fc13e59aa0c659c8bb6372966e29b893a154967605f90769058a0a06fe4a633a8c4296d417f2ed966e57394364248436073816258e91ce03ac7e202440bb1fb8091023c0ba05f83b204f8bca372808e15480b23b980ea64b992226f8a6e048845a44781260398d6a4ba412329b89be2a08b2623e84b224340eb83180ea05f80ba3b983b204f808e02c8122626952a15a86b9048cbca3728552274802a2a0924e450915612c9012627a02e0d8812503ac17e02e8ee60ec8bca372808e15480b206f80ea274802a2a08e3a49391424559f2a20e84b23e191ea484958688ca1963c281220498cea35a858d03acdca04f952a6468e3a2f680ea1bf41bf05f80ba3b983b204f8bca02380b22cf8bce4479f8e04980e635aa54e4408e2e3c2921640384ba80ba232560417f372813e023855202c967659a966e05f963a06f8bce4479f8e049950e03f8c123f9912214e81df07b88a106fd6763a2907659c921a1dc91420c99122543884214e417f0238dca59b813e59a855259d80b215a8d768318d9a4db9569052c2ba72b40fb184931a316864102ec0b203e857a50c855224280ba592814a55c80fe592855204f8dca63698de06782665b8414b02c842a04f8dca63698de7da819e29a98e102ec57a02e410704f992103ec57a02c80ba08598de2f6964a154890a10b911e5fe9c0a55a900255c988203ac2da) (ReplayFast.packedGroup 6 0xbc9462564412b04a81510acd7fa05442970d580ca7f7956909dc29605442536888e6a0949b05087c19e087a4fd098cb3e03f8a7226f8cea079912a3f391168568a062738d9a14841ab10c8151014c17231640271608025011c09e011805215091ae06aa49a15b8baa0d041e73fb8ed284b8359075c93a0f741430508e01065c01a92e416f3788479059c7de000414f13187ce3e841374c78d8a1904023000860a008864204d80ce5b187f61fc87de024a096052c74e267815504dc5aa18240f32dc8c7616b4023182864204d804e05280f205c814e3d38021053c64237880261828d2230780921138e8609b815503cc64218281360528de2323802606196ae5fe875604fa0c6143a01e55a81ca070812602c8d0234891c22d3a14a2e18b8e2e482720a08e8619e891626a8c1e09d894a05380f1049c04e2ca96ae049414b01381863808dce5ab97fa1d5813e831a01e55a8b2a052812602c414b973a14904dc0261828642000814a02c91fe34693f22d681362dc909904dc13606b414b1828642256814a3478de2024816605b844e055416f1908de233f8c8e00080262dc847a31d8a222bb8a8e1f7843a19e867608488d9059c002025a39253b414b190860a256866a00581370a0a0e9009c852182864230e8c5231282ba35f8f520528136380899e0098679052c6421828c4a3148c3a0528d7d04dc64204d885218290de8aa8ae236041373128c3a31486420028c5904bd5c603296ed043c70a190812e04d816e043836d04bc0f6002410f0a0849d02fc34a408880d022d882032963501ad04e27c400b006800a01a843e00280163c8806a005813e32380be02c90ca02281d61cc812e25c859a19640bf00280be01a8016831813e3e297fa9528de23238f5238ca14a8338d9615c82720248d4e204815619f87b226740bf16a800901ac06a0548072002883e05981963bf8e1e136813602b80be09686aa1a5810e19390e2055938216e4197002806a054883e0598efe1f4406b04f8dfe0028196190806a1948156079a0ce02441e705b81e5065c06a00281963068dd5065c0168338e2101ac07200280b201a80aa7ee808a16882e604b82e901ac0b200281361f4819625e806a1f2419704d8072098808904bc6ae25c8309002c12e1cd939e002412f04f812e0ac860a329800a1ee848683197fa46a819602c8d1a348861a39b8762169880250141970ee808a065897214b859e0ba41971b1859e1ab412f0ac860a329812e00582b21828a1a47081950acc2b20029f7e0a542b33238d4e04f8d95002c15200282b216182520fd42b3096824e13b400b0f3800a095852d0abc13e46a42930a68912054428b19586090a1c29224f8151003c00e12b42772c0834e17c407f203807e004838a1b2896909ac33208a42631f485b625c8659092c7be1a7423f1928502133422b0cf83bd085cb4e02c41ff47080b1020c23a0dd8c8a40c808242080ca52541db3d887b9074d516032958106fd69e032993106dd56a2a0958655c8bda26f8345050c55620341273d0967a56492820bc82da23ea50d042c04e55a8f42023d67a56481464a040773d0804d001c0060068aa1001c10a35f81263788a62086800606d808e104813e704a0c637b8dca050860a13581d22e28b8e2e48dc210d860e31680760e988122368ece1f885e501dc07644c88da1c4800206f804d074c1263788a6206d821a02384120dc41430498de2298821a06d808e10483720498de22e281b6298808e104821a10d8dc27048c8e1518d2a1fd81d1042c1263788a6208681520018c8e37b813e365a0f22be8bea0429cae05041d70f3864616682e906fd6ae3d087a5023c1d60498de206d81be2f98b8a1d4808d075c1be0498de22e28dc27048c8e07587ee1fd8d29075c1be04980063788b8a37b84d2074cdc20498de27048c8e0008d29050c782182410b04985560498de2298813e8aa81b609e8b8a29689527048dee050809e04241bf2fa8afa074a55e0dc41b72fe8bf62be929906bc44e1128161051ca7a051417f926803612a9dfa1d783420cb8759058da461568091053c14e1c5856e201414f39d878a11582bd04bc87e3804127374801a380411b55a8106013410b0018609041c5c63d0967a564832283240fb04b80b1005c016030c9ae02c40b759580ca637408f9188435021e0ae02c40630f088b61c085d9007c08e4708b8e007404f03080fa535806224296760ec8086013972604180b6377a44a06d98a615d8339041c0c259d80fa535804e5c9846604f8339013c0c259d8bca03e94d6018890a021808e8faa0ae02d833a29c89be067804d03ec0c203e97fa56340fb030967602180fa220841e5c98fb204240fb01880c259d81ae021890a03e8432563872e04180723c1a3ee042e0c61164107030808610797260c8806259d890a3288c9e8ff898a11640fb02180c28528021030c08637280b604f833a26f806224280ca933964222180c25488ee62f080fa054841e578a0c6))) (q (q (ReplayFast.packedGroup 6 0x6e6971d051c0a60cb93a22d4813e64680aa05180fe64a8fe22f38e660c187f241983d624a884e0028d8903ec0a60cb93a20fa82a27da813e02a992a051991902ac0020068b520dd8e063808d423718b723b693ea02a8c75035c1ea03580fa0968151034e0ea034411b0f4821a0a640d307a804e2fd813e0018bfa2e38afe0858f4e3d08f720ef8a6e64c40bf4d0966902acca20e6407b0d3948a02c4047024800f02f800e12d84f2130400f11084e2011800e02a807a190860a37880ce7da8bfa2098bf683a8afe2c0a2aa2e38b920138f4e3cb8416046407b13880aa027807a49082920348bfa209916e0d6407b02a8c9a13893d22fea0ea5528359011c04601e8441035d9d268881520959a3101ec04613880aa02f80d601e815a7269afe0938151056c4e202a80be01180d601e84f203ec25205440d71da80d613a84f271c40d702f880a726404702f879602a854a391809e138807a32680464af815e03583620a480d2253817641ca0ea102817e03e8ba608b865e29640d7027815a0e080d645b415f3918ed60e88409056c54a0278c9a333954a3b287f6036d48a45b404702a809e3f684e201e8c9a0a4894e011849637f40bf02a84e202f815e14c809e036854a05687c21f6822204e807a1938299057c15e02f84e21938662056822102fc0aa02f818205785321ed87c2088418302a80be1388cd2198a5521ed822102fc64e0a480be19485e237f415f1f1829d02fc0aa1278c8e353a23e36540ab12d823e13880aa062815e4908ca602f800e19389020a140bf13885d608887c2198818202f415f06c818a02a84e206385d20888666057418f062818e1cd41b306284e2003818f1948df9062c18e12d40ab12d84e21d7815a06e809e3f5a48e02a415b1d787b6056818902ac75e12d84e202a873606387b64d6881d02ac4e21d784b602a84aa30981b205681bb06e850a187415b30b8c2605641bb72c84f268d41b312d84e220d818f13084f6133418311386020a180da027856620a81ba2e8818201983c606340bf08886620aa822212d80be11082420a740bf14c84ce14085320368666003844e02f821e1a481b207a421f71b815f4908df902fc00e182809e46b80be0879b0102fc15e1a48cba3c388da09a80be08a42231c6837e007421f08e8299063c13a0a640b70da8349022c0a20e740330f38212904401f831800602d813e0d0808a29c89be00782fa00c840e3d1964a051821e067821623d801a0639122088837601d4223380849a0e6408b00180b604f834226f801e0be8ee22f780323d1801a5928bc6831840e2a08b2e0b682be0858bfa0f383360ed83226de92d612c90be3fa91420d7932603d83fe013401f83182d20bf83ce00c83561548222013813e001801e0d080b62fe808a20682150bfc0320d58552088804e0cd8e3a0bf8f4e59242ff51880310bace7618c42d3154804e00c83560b482fe0ba82224c991563e19fde0c6808a23480910bacb3e2f382ea0bf88d61cb838e95383e50bfc2d215480320d583360a89f6a03280320d582224008c050b4c3de592403304f83420b480320be85520138172039a0c6919840e38e86d500cc13e0d080320b4c33a0ac8a7200180b500cc34200c8f0e0b488da29399c60018ee202d8f460bf42d3274833900cc33a3d1813e0018ee20d080b600c840e2a082fe23282d10bfc33a5928bc60ac83360ed846d00cc33a59282ea0ac80325be842a0bf440f59680ca63843ff15482fa0ff8f4659243ff0ba83fe03298e23f8840e2f282c200283d215482b20ce9f6a09d83ce061833621d87de293440f082820e2d043ff0ff800a59283d20ac833a0b68bbe2a085520be8bde04f80063b8a0ea0d080b60f389be0af83b645883764508cde030440315f81810ccc112047833208482290ffc5523d182f90fde0ea01343ef0dd8cfe1e6434b0d283990f7c55208ccf4e013413b08c813908bc23208b43d708c93010a8c23210d41530a881510a6c29a054429f0a7815104cc13205440fb03e81510f4cc42054427309c81510a3c28e054421b0868151084c21205443cf10b81510f2c6b60544117045815109bc26e054420f0838151081c20605441c30708151072c1ca05442830a08151044c112054411f0478151082c20a054427b09e8151020c5b202041232ee81210b3c8fa12f424b30f82cd08dcb2608d421f2f1821d091cbc609140eb00680e905ec24a05e400f00385190f0c54e17540df03786090efcf4e64943af25689210e9c95a24b439f256892502cc9b202c439b26980b10e4cd2202c437734680b104cc13202c437334080b10dbcd1202c436b34280b10d8c99602c435b26880b10d3c94a02c434b25180b10d1cb5a02c434363680ca594433b55c80ca542433756c96f90cbd58603295190c9d92603296950c7d0da564430b62a80ca59142fb63a80ca59842eb4de80ca4a842e703284010b3cc4a12242c72298dbd0afca6e1e342bb0138f4206f410b03281090adc0ca) (ReplayFast.packedGroup 6 0xc813e24aa27e48780d61fb82a1003c0420118bce2cf8032024801a00382a21e783022e6813e24a802e124921e1f68149016c3020a88bed011c04a0108032032804654b9722001813e5c7971a067826604080b9011c05a01380660248cee010810200c80ca04f807238e851e0118a760739f3e62690fa394a4ce01a8ae901cc13e00180ca54a825e64a406701280421fb813e00180ca56281d2091832d016c7f2024805a04f8065016c04204080ca0978059019c04a03280a6560405b00180f9012c04201280320d582a203280060168146018ca7207a405b012804200c83560a8800606780ca07a805a29c83aa5c7405b01383567da9f2200a404b01080320d582a2042804200c80ca04f804634d9719011c0ca0018071010e0c601181aa012802a013813e00c80ca38e80425c694620744043010804606a804a00a8a82013813e359805a0198bda00c80ca26f807a4c9914245582d63e1801e0a58e5262a812e0ea806101ec042012804e01181aa01e404301181aa012802a2a0804e2ca813e359806600c80ca86d801e0ed8ee638e93360109581018ca824c98ee258a404b012808e01280460a382821ee80aa011828e0a080621cd855e04f870a016931e1ee80f60198a3e06a8032032804e00a935a0ed808a4cd81b63d088821cb9591018cd6a03d813e35980662f6804606a8032018804e00a8a8238e808a26f80820078ee60b5925d020c04e03d804606a8032032a1b60414063011828e0a087ba01280a9016c04a085813e01181aa00c800a0a3828204c81da01680aa018405b2f3830e043860a353905d012c13e019804606a8032032804a0028bca03d8282016971a074808a0ea83222cd8b3e2f3921e87e82c28f38b9a24a405b0698a6e13b404b01684e201181aa0208d7e3628bca0128de202580f315488ce2034097831813e019804606a803203280f233fa1122e38b92025801e0eda4be04489be29b81221b9958a5c882c664e4113032971a074952a01a8fb1012c0823628d7e0f4805a01181aa138804a00ca0c63808dce37193ca03c8b723a491d5012c04a00e916e06b40f3013802a3d08e3a0ad40830f4885a01684e20118e064f48dfe36e80c61c2828202040c74c7954a288a1122e38249020c6421948155016c03203280920f2931a02081861f580c6016864200783b61578ee68818ffe42e88220398a4d031c0920f2931a0098046020818604f806606a80321788022831802a01380ca0498a6a4e68dce0f8408302483ca4c6847e020a0c609d87d6007860a1c287ba019893a01181aa00c828a19393521cb87f2013802a2cc8a820b98db217140831c2813e019804606a803203d827a83193060228a6e16184ee1a685121a9819202040971c180f1019c04606a80ca0198006561407304f9919019c066032800605182b9019c04606a855201380660c8a0c646e8029019c03203280065c74047011a23e0619f6a00ca0ea2098bfa2fd802a2bf82162e38f72049404788f9f6a00c8046002801a83a81da0a6820e08280622fc811e2e480660bd83c61d78365018c04e00280f6022802a0698d7238e807215c86e1011c3d2054806204c8045022c0ca5c681d20fc9529018c3d205480f60a681ee046a23e7da8032018815e7da80ca022952a64a8a6e07a408b032808a02588628414097032958211c832d022d71e1c39719018c08a0e781ca054403301880c600c817e02581ca04483ce006a0ea2168c56084822a0a781160cc880d05fc0620f380c6025801a0a687361c281521249072253411302583ce08181c20068299031c0620f383f600680620f380c6084829d042c2162fe40c73d080620f380c60848299031ceba01883ce09b833e02585e207281c200c80c6019844e0658315031c116044880d025c3ce00280c600681da084829a3d4809608a8b022fe40c70f3a23d01bc8be01b4063274806201380c604f801a015810a18e8079042c0ca00c810a04f801a015863a3d098a9042c13e00680562f280060328f4218e99320ef819e29c8b3a2f381fe88c80fe24e8ff2441826226140c700a804e04f80ca38e80c60668b2219c95821b88d7215c8071031c02a2a0813e359804e00180ca042801e0ec8ee68e395820cb8f4229c819e3d580c6564410b00688be4d68aca04d810a07f41773098c2e00f410b04f801a01588f204f8109015c05600ea3421ee407b3d0831d018c0621fc809201e8ece00687f202487861d3413b4d6801d023c01a0dd81ae02a407b00180ca051807a0dd8a762d1407b006800a2d48eda06b83da10880a9018cb5204f87f20f581fe0dd8bce01893ea0e6930616440630f581fe2e183762d48ec601e813a00e80a900cc7de00c804e1f680ca933800604f8bca3d0959264c83262ce819e01881fe02380fe00a884623d9605018c7da032a4ce0138f425648b8e2f3806200aa38e007415f04a8045056ca922e58b9e1008065051c0a600081464e8832e2d4813e64680aa8318bfa64a83ce)) (q (ReplayFast.packedGroup 5 0x1cd86b202783da0048de22d490f100ac0e200682821ee800200381761608c761fd80d604e808a0f380aa84480062d4a39a2e1803a1fc916e0248036027809a0d480ba76183ee053400f04f801a0a087ba03880d603380aa001800e3d1832629b81bd004c02600687ba0f680de19ea392027816a004815a7fa802a0de80d9038c096373827a00680e204aa43205040e306aa4ce20340d70068dce2a9816e38040cf04f83ba14f83c20a94083205808102ec81602e401f03a801d032c8160ed40bf038801d02dc5f6007408b205808902ce07e00740af3cf801d028e1b6007408722f801d00ed48a7d2827500ac34602d40270068e0202f82ae00a802602a9fee48083ad009c026025402b114a0c602c402702184e202f85520098c4600e87ba55280ae07f402702f82ae00980a200a8f5e17040af2878bce5ee40a302b80a2032872d021c0be0248e0283180ce5ee83a602140cf0ab80ae1c280ce0eb8391032c2ae1c2860a030c5e2195822609d40bf328a5d102ec3521ff8b1e3b1817902cc6428078609020c08201140a724a839e32a8bce2cf9f6a2138aba0e183d5025c04e3d096ae015408f01b8a7201e400f00380bd022c00e2234083003906d01fc00e4ab407b003966d01dc00e58e407300396a501bc00e59a40670039671018c00e54340570039679014c00e4ac404b00392a9011c00e573403301b801d00ac2162cf83a5003c13e831802a003800239d402b011803200381c601280521b8819e0ac8029014c00e03280023ad404b00383260008075011c03200381c603285520138eb639d86e201182b2067952a0bb8fd1011c00e1548e76071802b0c4873e00a403300381c603280320c482e200a80460138e420ba4047003800100ac00e000802900cc1860ac800600381c627480326ec8043000804d00cc0ca56d8d3e64a400f04f800e0108672066800a00c85260e582a1003c13e003402f01480e5003c04a0108032032800e0a895820018062561400f003804200687f61fb87da024805608581fe8318bfa2e3838a0e5802e0dc836e011872e0198f721b28f2a01acc5a37f406712497ca1d78c4e2458405011c042003801a1fd87ee1f68216024a0c62fe839600b836e0dc81fe2e3805601184925f2875e313891638a805b31693d5011c00e085801a1fb87da02487f68318bfa0e5802e07f8b86055807e8af85f100bc0c202c97ca1d9400f00680462f38b3e010803201680468f38b3e2f38b9a0038042) (ReplayFast.packedGroup 4 0x718f4601c80120c7832200181be0c9831602a87f223e83fa02440130f782f1003c3ce011800e002c09600280a1003c00e06a8061003c13e0c8800a02c8006831806e01f805601e806602a82ce3c581e1002c0120038009004c0260f38022005801a003801200781720258d1e1f78092022a39a69d858a4e24027005844a004801e05c931a30f8c4a0318376025402300580120078a8e05c80963478e922d487de17c401700380160068e02006816237386520088095005c2ae0038015007c01a0038012002801e06b80264f281364c786520584027003801e0028026005401f004800e002801a00782721ee803e3718cfe34181aa03c8095007c01a007885a3788e85007c01e00a8dce025402b003800a006802a334868219e80c237f402b003800a0068069007c00e002801a33f8d0e3478092016844e11284521c78e85004c1c6017800e00281aa004801e00a8002013a0c604f95960688066018848e011402b00c80b63898029004c0420f381aa071800e0028012017802e3d3806201180822ce845e1e4401f373801e3a880ad00ac21200c808602f401330f8c2601780123aa82022df40130008095003c0e2059801a0a087ba038827a000800e00a80de))))) (q (q (ReplayFast.packedGroup 3 0x1b89be002808e14e801e0198022025402b004807e005802702a8095005c13e001801201e806e26f800a023853a03f912a00780662cf8bce079401308c8f46001800a15481be004831e00581ee07e85620bc401704f80161548f46004831e0c9800a00181be29c89be14e801e01c80232b08001007d12223e8b2624340171548f460c580a9004cf46154831602a800a3d1855203f801201c8002003c13e0028e663f8a3fe1fc830600380a5004c13e00280063d1855206f893a0c9827e23a81c644287de3e180ee0c2400f04f9259002c0d204f800e0f3800a15481aa83181a2) (ReplayFast.packedGroup 2 0x7e832a22781d5003c002001801201e800a34d80160778045000c13e0048052012806e001807a002805600781ee07e81f207d801a0118562018802203f8b3602580022f0800e01988fa0af81e208d8a9e0b782ca3678c21008c01201f8025007c01201f802604f801200a8062001807a)) (q (ReplayFast.packedGroup 1 0x381fe8318b8e2ec80662a080a26b08ee60328fca011400f04f8002154804e2cc801201b800601e800a028a4ce01d8e8a00380620bb8046) (ReplayFast.packedGroup 0 0x13e0028006004808e01e806e26f8002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1848:=zu 35 0 [33,39,43] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  intro h16 h30 h62 h64 h78 h87 h92 h96 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31787 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 13 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z752,(zp true [41,59] [32] 0 1 (by decide)),Z752,Z752⟩,⟨(R (R u92 Z1461 92) u96 96),(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z160,(zb 35 2 (by decide)),Z160,Z160⟩,⟨Z1002,(zp true [7,59,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1754,(zp true [28,59,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u120 Z2660 120),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z323 u23 23),(m.conC 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1140,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z1966,(zp false [3,9,17] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),(zp false [18,51,54] [] 0 0 (by decide)),(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨Z501,(zp true [14,35] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1281,(zp true [14,28,37] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.1,(zb 17 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1500,(zp true [25,28,37] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z190,(zb 41 0 (by decide)),Z190,Z190⟩,⟨(R u92 Z1029 92),(zp true [11,19,59] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨bk107.1.1.2.1.2.2,(zp true [35,37,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z359,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),Z359,Z359⟩,⟨(R u87 Z1183 87),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2003,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2003,Z2003⟩,⟨Z2962,(R (zp false [23,29,54] [] 0 0 (by decide)) u30 30),Z2962,Z2962⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [25,37] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1315,(zp true [14,41,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u64 (R u62 (zu 63 0 [62,61,59] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 23 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z921,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z921,Z921⟩,⟨Z1572,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1572,Z1572⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z244,(m.conC 10 (by decide)),Z244,Z244⟩,⟨(R u87 Z1072 87),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1859,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z1859,Z1859⟩,⟨Z2770,(zp false [17,18,30] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z390,(zp true [11,59] [32] 0 1 (by decide)),Z390,Z390⟩,⟨(R u87 Z1199 87),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,23,39] [] 0 0 (by decide)) u104 104),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2998 u126 126),(R (zp false [29,30,51] [] 0 0 (by decide)) u30 30),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u92 Z599 92),(zp true [28,37] [32] 0 1 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1347 92),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2312 45),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 28 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z960,(zp true [7,28,62] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u87 Z1613 87),(zp true [26,38,59] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z276,(zb 54 1 (by decide)),Z276,Z276⟩,⟨(R Z1121 u30 30),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨bk109.1.1.2.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2819 120),(zp false [17,30,57] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z459,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R u120 (R u87 Z1234 87) 120),(zp true [14,21,59] [] 0 0 (by decide)),(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨Z2204,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Z2204,Z2204⟩,⟨(R Z3076 u28 28),(zp false [30,33,57] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1391 92),(zp true [21,25,62] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [6,18,54] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 13 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z758,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R (R u92 Z1465 92) u96 96),(zp true [21,37,62] [] 0 0 (by decide)),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z172,(zb 37 1 (by decide)),Z172,Z172⟩,⟨Z1016,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨Z1769,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1769,Z1769⟩,⟨(R u120 Z2666 120),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u87 Z334 87),(zb 61 2 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1144,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Z1144,Z1144⟩,⟨Z1976,(zp false [3,9,57] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z508 u78 78),(zp true [14,59] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1287,(zp true [14,28,62] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 18 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,14,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1514,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),Z1514,Z1514⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u30 30),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z194,(zb 41 4 (by decide)),Z194,Z194⟩,⟨(R u92 Z1033 92),(zp true [11,21,59] [] 0 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨bk107.1.1.2.2.2.1,(zp true [37,38,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z366,(zp true [7,62] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u87 Z1187 87),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2020,(zp false [3,17,30] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2975,(zp false [23,30,57] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z559,(zp true [25,62] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R (R Z1330 u28 28) u30 30),(zp true [19,21,62] [] 0 0 (by decide)),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(R (zp false [5,24,29] [] 0 0 (by decide)) u30 30),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,(R u64 (R (R (zl 63 0 [62,59,55,47,31] (by decide)) u48 48) u56 56) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 24 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z926,(zp true [7,25,26] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1578,(zp true [26,28,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z256,(zb 48 4 (by decide)),Z256,Z256⟩,⟨Z1093,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1867,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1867,Z1867⟩,⟨Z2779,(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),Z2779,Z2779⟩⟩,⟨⟨Z400,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z400,Z400⟩,⟨Z1215,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u104 104),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1351,(zp true [19,35,41] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 31 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u87 Z969 87),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1617,(zp true [26,59,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z292,(m.conC 9 (by decide)),Z292,Z292⟩,⟨Z1127,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 (R u87 Z2823 87) 120),(zp false [18,23,51] [] 0 0 (by decide)),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z470,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z470,Z470⟩,⟨(R u120 Z1243 120),(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨bk43.1.2.2.2.2.2,(zp false [5,6,23] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R u92 (zu 59 1 [57,43,27] (by decide)) 92)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(zp true [35,59] [32] 0 1 (by decide)),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1412,(zp true [21,26,37] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u112 bk109.2.1.2.2.2.2 112),(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),(R u112 bk109.2.1.2.2.2.2 112),(R u112 bk109.2.1.2.2.2.2 112)⟩,(zb 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 14 3 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R Z775 u111 111),(zp true [7,11,62] [] 0 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1490 u30 30),(zp true [21,59,62] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2505 49),(R (zp false [9,18,39] [] 0 0 (by decide)) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,(zb 38 0 (by decide)),Z179,Z179⟩,⟨Z1021,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨Z1778,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1778,Z1778⟩,⟨(R u120 Z2673 120),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u87 Z343 87),(zb 62 4 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1175 87),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1988,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1988,Z1988⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [19,62] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1296,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1296,Z1296⟩,⟨Z2242,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z2242,Z2242⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 20 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z898,(zp true [7,19,21] [] 0 0 (by decide)),Z898,Z898⟩,⟨Z1518,(zp true [25,35,37] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨Z2522,(R (zp false [9,39,51] [] 0 0 (by decide)) u104 104),Z2522,Z2522⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 42 2 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1051,(zp true [11,26,28] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1841,(zp true [38,41,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zp true [11,28] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1191 87),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R Z2046 u104 104) u111 111),(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨Z2987,(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),Z2987,Z2987⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [26,35] [32] 0 1 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1336 92),(zp true [19,25,62] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z931,(zp true [7,25,38] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1585,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1585,Z1585⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z263,(zb 51 2 (by decide)),Z263,Z263⟩,⟨Z1099,(zp true [11,37,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1883,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1883,Z1883⟩,⟨Z2804,(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),Z2804,Z2804⟩⟩,⟨⟨(R Z405 u104 104),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2177,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),Z2177,Z2177⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u104 104),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1360,(zp true [19,41,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z989,(zp true [7,35,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(m.conC 2 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨Z1950,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z1950,Z1950⟩,⟨(R u120 Z2867 120),(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z475,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1258,(zp true [14,25,59] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨bk43.1.2.2.1.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨(R Z696 u30 30),(zp true [37,59] [16] 0 0 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u92 Z1447 92),(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,29,57] [] 0 0 (by decide)) u30 30),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u112 Z821 112),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1496,(zp true [25,26,38] [] 0 0 (by decide)),Z1496,Z1496⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,23,39] [] 0 0 (by decide)) u104 104),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z186,(zb 38 5 (by decide)),Z186,Z186⟩,⟨Z1025,(zp true [11,14,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1782,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1782,Z1782⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z353,(zp true [7,14] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u87 Z1179 87),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1992 u104 104),(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u62 Z2952 62),(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [21,37] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1304,(zp true [14,37,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 20 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z906,(zp true [7,19,41] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(zp true [25,37,62] [] 0 0 (by decide)),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 44 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1067,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1067,Z1067⟩,⟨Z1850,(zp false [3,5] [40] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u62 Z2754 62),(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z381,(zp true [11,35] [32] 0 1 (by decide)),Z381,Z381⟩,⟨(R u87 Z1195 87),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2053,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),Z2053,Z2053⟩,⟨(R Z2994 u126 126),(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z592,(zp true [26,59] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1343,(zp true [19,28,62] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk45.1.2.2.1.1,(zp false [5,30,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 26 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z936,(zp true [7,26,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u87 Z1609 87),(zp true [26,35,62] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z270,(zb 53 2 (by decide)),Z270,Z270⟩,⟨Z1107,(zp true [11,41,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R Z1888 u104 104),(R (zp false [23,29] [40] 0 0 (by decide)) u30 30),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2815 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [13,31] [32] 0 0 (by decide)) u78 78) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u87 Z1228 87),(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2199,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z2199,Z2199⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u30 30),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [31,41] [32] 0 0 (by decide)) u96 96),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1387 92),(zp true [21,25,28] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2329,(zp false [6,17,18] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 33 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z995,(zp true [7,37,62] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,37,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2649 u56 56),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z304,(m.conC 8 (by decide)),Z304,Z304⟩,⟨Z1135,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1135,Z1135⟩,⟨Z1959,(zp false [3,6,23] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z484,(zp true [14,28] [16] 1 0 (by decide)),Z484,Z484⟩,⟨Z1276,(zp true [14,26,59] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R u43 Z2225 43),(zp false [5,9,33] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z747 u16 16),(zp true [38,41] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1454 92),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,(zb 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 13 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z753,(zp true [41,62] [16] 1 0 (by decide)),Z753,Z753⟩,⟨(R (R u92 Z1462 92) u96 96),(zp true [21,35,59] [] 0 0 (by decide)),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z161,(zb 35 3 (by decide)),Z161,Z161⟩,⟨Z1005,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1755,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1755,Z1755⟩,⟨(R u120 Z2661 120),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z328,(zb 61 0 (by decide)),Z328,Z328⟩,⟨Z1141,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨Z1967,(zp false [3,9,24] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(zp false [18,54,57] [] 0 0 (by decide)),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨Z505,(zp true [14,37] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1283,(zp true [14,28,38] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u64 (R u62 (zu 61 0 [63,57,53] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1501,(zp true [25,28,59] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z191,(zb 41 1 (by decide)),Z191,Z191⟩,⟨(R u92 Z1030 92),(zp true [11,19,62] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨bk107.1.1.2.2.1.2,(zp true [35,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z360,(zp true [7,35] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R u87 Z1184 87),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2006,(zp false [3,17,18] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u62 Z2963 62),(R (zp false [23,29,57] [] 0 0 (by decide)) u30 30),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [25,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1316,(zp true [14,59,62] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u64 (R u62 (zu 63 0 [62,61,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 23 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z922,(zp true [7,21,37] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1573,(zp true [26,28,35] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z247,(zb 48 0 (by decide)),Z247,Z247⟩,⟨Z1077,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1077,Z1077⟩,⟨Z1862,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1862,Z1862⟩,⟨(R u120 Z2772 120),(zp false [17,18,51] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z391,(zp true [11,62] [32] 0 1 (by decide)),Z391,Z391⟩,⟨(R u87 Z1200 87),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,23,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(R (zp false [29,30,53] [] 0 0 (by decide)) u30 30),Z2999,Z2999⟩⟩,⟨⟨Z602,(zp true [28,38] [32] 0 1 (by decide)),Z602,Z602⟩,⟨(R u92 Z1348 92),(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,9,18] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 30 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z962 u23 23),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1614,(zp true [26,38,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z283,(zb 54 2 (by decide)),Z283,Z283⟩,⟨Z1124,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨bk109.1.1.2.2.1,(R (zp false [30,39] [40] 0 0 (by decide)) u104 104),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 (R u87 Z2820 87) 120),(zp false [18,20,24] [] 0 0 (by decide)),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z460,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z460,Z460⟩,⟨(R u120 (R u87 Z1237 87) 120),(zp true [14,21,62] [] 0 0 (by decide)),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2205,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),Z2205,Z2205⟩,⟨(R u92 Z3082 92),(R (zp false [30,39,57] [] 0 0 (by decide)) u104 104),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1393 92),(zp true [21,26,28] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk45.2.1.2.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 14 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z772 u111 111),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1466,(zp true [21,38,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z173,(zb 37 2 (by decide)),Z173,Z173⟩,⟨(R u92 Z1017 92),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1770,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1770,Z1770⟩,⟨(R u120 Z2667 120),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z335,(zb 61 4 (by decide)),Z335,Z335⟩,⟨Z1145,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1145,Z1145⟩,⟨Z1979,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1979,Z1979⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z510 u78 78),(zp true [14,62] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1290,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1290,Z1290⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u64 (zu 62 0 [63,58,54] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 18 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1515,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1515,Z1515⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u92 Z1035 92),(zp true [11,21,62] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1833,(zp true [37,41,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z369,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z369,Z369⟩,⟨(R u87 Z1188 87),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2021,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),Z2021,Z2021⟩,⟨Z2976,(zp false [23,33,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z565,(zp true [26,28] [16] 1 0 (by decide)),Z565,Z565⟩,⟨(R (R Z1333 u28 28) u30 30),(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp false [5,29,30] [] 0 0 (by decide)) u30 30),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 24 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z927,(zp true [7,25,28] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1579,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1579,Z1579⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z257,(zb 48 5 (by decide)),Z257,Z257⟩,⟨Z1095,(zp true [11,35,41] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1873,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1873,Z1873⟩,⟨(R Z2785 u126 126),(zp false [17,23,30] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z402 u104 104),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1218,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨Z2155,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),Z2155,Z2155⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u92 Z608 92),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1352,(zp true [19,35,59] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 31 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u87 Z979 87),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1618 87),(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 57 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1943,(zp false [3,5,23] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u87 Z2828 87),(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z471,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z471,Z471⟩,⟨(R u120 Z1246 120),(zp true [14,25,35] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u92 (zu 59 1 [51,43,27] (by decide)) 92)⟩,⟨⟨(R Z693 u16 16),(zp true [35,62] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1441 92),(zp true [21,26,38] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk109.2.1.2.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u30 30),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 14 4 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R Z776 u111 111),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1493,(zp true [25,26,28] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk113.1.1.1.2.1,(zp false [9,18,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z182,(zb 38 1 (by decide)),Z182,Z182⟩,⟨Z1022,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨Z1779,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1779,Z1779⟩,⟨Z2674,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),Z2674,Z2674⟩⟩,⟨⟨(R u87 Z345 87),(zb 63 3 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1176 87),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1989,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z1989,Z1989⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1299,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1299,Z1299⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 62 1 [60,58,30] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 20 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,(zp true [7,19,25] [] 0 0 (by decide)),Z899,Z899⟩,⟨Z1550,(zp true [25,35,41] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 42 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1063 u23 23),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1847,(zp true [38,41,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2731,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1192 87),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R Z2047 u104 104) u111 111),(zp false [3,18,30] [] 0 0 (by decide)),(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨Z2988,(R (R (zp false [24,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R Z589 u28 28),(zp true [26,37] [32] 0 1 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1337 92),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 25 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z932,(zp true [7,25,59] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1588,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z267,(zb 51 4 (by decide)),Z267,Z267⟩,⟨Z1101,(zp true [11,37,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R Z1884 u104 104),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z406,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z406,Z406⟩,⟨(R (R Z1225 u23 23) u56 56),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2178,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u104 104),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z613,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z613,Z613⟩,⟨Z1371,(zp true [19,41,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z990,(zp true [7,35,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2626,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u78 78),(zb 59 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1132,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1132,Z1132⟩,⟨Z1953,(zp false [3,5,57] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨(R u120 Z2870 120),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z477,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z477,Z477⟩,⟨Z1260,(zp true [14,25,62] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨bk43.1.2.2.1.1,(zp false [5,9,18] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(zp true [37,59] [32] 0 0 (by decide)),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1448 92),(zp true [21,28,59] [] 0 0 (by decide)),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u112 Z2474 112),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u112 Z2474 112),(R u112 Z2474 112)⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1497,(zp true [25,26,59] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z187,(zb 39 1 (by decide)),Z187,Z187⟩,⟨(R u92 Z1026 92),(zp true [11,14,62] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1784,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1784,Z1784⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z354,(zp true [7,25] [16] 1 0 (by decide)),Z354,Z354⟩,⟨(R u87 Z1180 87),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1993 u104 104),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u62 Z2957 62),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [21,37] [32] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1305,(zp true [14,37,62] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z907,(zp true [7,19,59] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(zp true [25,38,59] [] 0 0 (by decide)),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 44 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1068 u23 23),(zp true [11,28,59] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1853,(zp false [3,9] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2757 u56 56),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z382,(zp true [11,37] [32] 0 1 (by decide)),Z382,Z382⟩,⟨(R u87 Z1196 87),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2056,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z2056,Z2056⟩,⟨(R Z2995 u126 126),(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u92 Z594 92),(zp true [26,62] [32] 0 1 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1344 92),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 26 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z957 u23 23),(zp true [7,26,62] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1610,(zp true [26,37,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2575,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨Z271,(zb 53 4 (by decide)),Z271,Z271⟩,⟨Z1108,(zp true [11,41,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R Z1889 u104 104),(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2816 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u87 Z1230 87),(zp true [14,19,35] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2201,(zp false [3,33,51] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3047,(R (zp false [29,51,57] [] 0 0 (by decide)) u30 30),Z3047,Z3047⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1388 92),(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.2.1.2.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 33 5 (by decide)),Z141,Z141⟩,⟨Z996,(zp true [7,38,59] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1731,(zp true [28,37,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2650 u56 56),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z307,(zb 59 3 (by decide)),Z307,Z307⟩,⟨Z1136,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1136,Z1136⟩,⟨Z1962,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Z1962,Z1962⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [18,30,51] [] 0 0 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z488,(zp true [14,28] [32] 0 1 (by decide)),Z488,Z488⟩,⟨Z1278,(zp true [14,26,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R Z748 u16 16),(zp true [38,59] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1455 92),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128)⟩,(zb 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 13 3 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z755,(zp true [41,62] [32] 0 1 (by decide)),Z755,Z755⟩,⟨(R u92 Z1463 92),(zp true [21,35,62] [] 0 0 (by decide)),(R u92 Z1463 92),(R u92 Z1463 92)⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z164,(zb 35 5 (by decide)),Z164,Z164⟩,⟨Z1008,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1756,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1756,Z1756⟩,⟨Z2662,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u87 Z329 87),(zb 61 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1142,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1142,Z1142⟩,⟨Z1969,(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),Z1969,Z1969⟩,⟨Z2893,(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),Z2893,Z2893⟩⟩,⟨⟨(R Z506 u78 78),(zp true [14,38] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1284,(zp true [14,28,41] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u62 (R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30) 62)⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,14,21] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1503,(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),Z1503,Z1503⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z192,(zb 41 2 (by decide)),Z192,Z192⟩,⟨Z1031,(zp true [11,21,26] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk107.1.1.2.2.1.1,(zp true [35,41,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z363,(zp true [7,37] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R u87 Z1185 87),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2017,(zp false [3,17,23] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u62 Z2965 62),(R (zp false [23,30,39] [] 0 0 (by decide)) u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [25,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1317,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨bk107.2.1.2.1.1,(zp false [5,23,54] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 23 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z923,(zp true [7,21,59] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1575,(zp true [26,28,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z251,(zb 48 1 (by decide)),Z251,Z251⟩,⟨(R u87 Z1082 87),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1863,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),Z1863,Z1863⟩,⟨(R u120 Z2773 120),(zp false [17,18,54] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z393,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z393,Z393⟩,⟨Z1201,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u30 30),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z603 92),(zp true [28,59] [32] 0 1 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1349 92),(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 2 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 30 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u87 Z967 87),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1615 87),(zp true [26,41,59] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z285,(m.conC 3 (by decide)),Z285,Z285⟩,⟨Z1125,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1125,Z1125⟩,⟨bk109.1.1.2.1.2,(zp false [3,5,6] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2821 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z463,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z463,Z463⟩,⟨Z1239,(zp true [14,25,26] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2206,(zp false [5,6,9] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u92 Z3087 92),(R (zp false [33,39,57] [] 0 0 (by decide)) u104 104),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [35,37] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1394 92),(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,(zb 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 14 1 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R Z773 u111 111),(zp true [7,11,41] [] 0 0 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1477,(zp true [21,41,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,17,33] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z176,(zb 37 3 (by decide)),Z176,Z176⟩,⟨Z1018,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1774,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1774,Z1774⟩,⟨(R u120 Z2671 120),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u87 Z336 87),(zb 62 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1146,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1146,Z1146⟩,⟨Z1986,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1986,Z1986⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1292,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1292,Z1292⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 18 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z883,(zp true [7,14,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1516,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1516,Z1516⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [9,30,39] [] 0 0 (by decide)) u104 104),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 42 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1038,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z1038,Z1038⟩,⟨Z1837,(zp true [37,41,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u104 104),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z372,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z372,Z372⟩,⟨(R u87 Z1189 87),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R (R Z2043 u104 104) u111 111),(zp false [3,17,51] [] 0 0 (by decide)),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨Z2982,(R (zp false [23,39,54] [] 0 0 (by decide)) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [26,28] [32] 0 1 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1334 92),(zp true [19,25,37] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 24 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z929,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),Z929,Z929⟩,⟨Z1582,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1582,Z1582⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z261,(zb 51 0 (by decide)),Z261,Z261⟩,⟨Z1096,(zp true [11,35,59] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1877,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1877,Z1877⟩,⟨Z2787,(zp false [17,23,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z403 u104 104),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1222 u23 23),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2175,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z2175,Z2175⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z609,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z609,Z609⟩,⟨Z1353,(zp true [19,35,62] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 31 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u87 Z980 87),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1621 u96 96),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 57 3 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1129,Z1129⟩,⟨Z1944,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),Z1944,Z1944⟩,⟨(R u87 Z2831 87),(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z472,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z472,Z472⟩,⟨Z1254,(zp true [14,25,37] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(zp true [37,41] [16] 1 0 (by decide)),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u92 Z1442 92),(zp true [21,26,59] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 14 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 Z810 112),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1494,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),Z1494,Z1494⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z184,(zb 38 2 (by decide)),Z184,Z184⟩,⟨(R u92 Z1023 92),(zp true [11,14,28] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1780,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1780,Z1780⟩,⟨Z2678,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),Z2678,Z2678⟩⟩,⟨⟨(R u87 Z346 87),(zp true [7,11] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1177 87),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1990 u104 104),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2942,(R (zp false [23,24,29] [] 0 0 (by decide)) u30 30),Z2942,Z2942⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1301,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1301,Z1301⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 20 2 (by decide)),Z35,Z35⟩,⟨Z904,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z904,Z904⟩,⟨(R (R Z1566 u78 78) u96 96),(zp true [25,35,62] [] 0 0 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 44 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1064 u23 23),(zp true [11,26,59] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1848,(zp true [38,59,62] [] 0 0 (by decide)),Z1848,Z1848⟩,⟨Z2734,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1193 87),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2048 u111 111),(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2992,(R (zp false [24,29,51] [] 0 0 (by decide)) u30 30),Z2992,Z2992⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [26,38] [32] 0 1 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1338,(zp true [19,26,62] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 25 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z933,(zp true [7,25,62] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1591,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1591,Z1591⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z268,(zb 51 5 (by decide)),Z268,Z268⟩,⟨Z1102,(zp true [11,38,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R Z1885 u104 104),(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u104 104),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,31] [16] 0 0 (by decide)) u78 78) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1226 u23 23) u56 56),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2179,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),Z2179,Z2179⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u104 104),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [31,41] [16] 0 0 (by decide)) u96 96),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1383 u28 28),(zp true [19,59,62] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.2.1.2.1.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 33 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z992,(zp true [7,35,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2628,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),Z2628,Z2628⟩⟩,⟨⟨(R Z299 u78 78),(zb 59 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1133,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z1133,Z1133⟩,⟨Z1955,(zp false [3,6,9] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2873 120),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z478,(zp true [14,26] [16] 1 0 (by decide)),Z478,Z478⟩,⟨Z1267,(zp true [14,26,28] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z724,(zp true [37,59] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u92 Z1449 92),(zp true [21,28,62] [] 0 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128)⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 17 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1498,(zp true [25,26,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z188,(zb 39 2 (by decide)),Z188,Z188⟩,⟨Z1027,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1027,Z1027⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u104 104),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z356,(zp true [7,26] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u87 Z1181 87),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1995 u104 104),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u62 Z2958 62),(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1306,(zp true [14,38,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.2.1.1.1,(zp false [5,23,24] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 21 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z908,(zp true [7,19,62] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R (R Z1570 u78 78) u126 126),(zp true [25,41,62] [] 0 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 44 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1070 87),(zp true [11,28,62] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1856,(R (zp false [3,29] [40] 0 0 (by decide)) u30 30),Z1856,Z1856⟩,⟨(R u120 Z2763 120),(zp false [17,18,23] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z384,(zp true [11,38] [32] 0 1 (by decide)),Z384,Z384⟩,⟨(R u87 Z1197 87),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2062,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),Z2062,Z2062⟩,⟨Z2996,(R (zp false [29,30,33] [] 0 0 (by decide)) u30 30),Z2996,Z2996⟩⟩,⟨⟨Z596,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z596,Z596⟩,⟨(R u92 Z1345 92),(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 28 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z958 u23 23),(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1611,(zp true [26,37,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z272,(zb 53 5 (by decide)),Z272,Z272⟩,⟨Z1111,(zp true [11,59,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1890,(zp false [23,54] [40] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u120 (R u87 Z1231 87) 120),(zp true [14,19,62] [] 0 0 (by decide)),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨Z2202,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),Z2202,Z2202⟩,⟨Z3052,(R (zp false [29,53,54] [] 0 0 (by decide)) u30 30),Z3052,Z3052⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1389 92),(zp true [21,25,37] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 35 0 (by decide)),Z158,Z158⟩,⟨Z999,(zp true [7,41,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1742,(zp true [28,41,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2651 u56 56),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z309,(zb 59 5 (by decide)),Z309,Z309⟩,⟨Z1138,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1964,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),Z1964,Z1964⟩,⟨(R u120 (R Z2889 u104 104) 120),(zp false [18,33,51] [] 0 0 (by decide)),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨Z495,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),Z495,Z495⟩,⟨Z1279,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1279,Z1279⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R Z749 u16 16),(zp true [38,62] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1459 92),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128)⟩,(zb 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 13 4 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z756,(zp true [59,62] [32] 0 1 (by decide)),Z756,Z756⟩,⟨(R (R u92 Z1464 92) u96 96),(zp true [21,37,59] [] 0 0 (by decide)),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨bk49.1.1.1.1.1,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z165,(zb 37 0 (by decide)),Z165,Z165⟩,⟨(R Z1014 u28 28),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1768,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1768,Z1768⟩,⟨(R u120 Z2665 120),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u87 Z332 87),(m.conC 7 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1143,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1143,Z1143⟩,⟨Z1975,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),Z1975,Z1975⟩,⟨bk49.2.2.2.1.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u30 30),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [14,41] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1286,(zp true [14,28,59] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 18 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,14,25] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1513,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),Z1513,Z1513⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z193,(zb 41 3 (by decide)),Z193,Z193⟩,⟨(R u92 Z1032 92),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨bk107.1.1.2.2.2.2,(zp true [35,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z365,(zp true [7,59] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R u87 Z1186 87),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),Z2018,Z2018⟩,⟨Z2970,(zp false [23,30,51] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [25,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1327,(zp true [19,21,59] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [5,23,57] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 23 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z925,(zp true [7,21,62] [] 0 0 (by decide)),Z925,Z925⟩,⟨Z1576,(zp true [26,28,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z255,(zb 48 2 (by decide)),Z255,Z255⟩,⟨(R u87 Z1083 87),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1866,(zp false [9,33] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨(R u120 Z2776 120),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z396,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z396,Z396⟩,⟨Z1212,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1212,Z1212⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [29,30,57] [] 0 0 (by decide)) u30 30),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u92 Z605 92),(zp true [28,62] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1350,(zp true [19,35,38] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk109.2.1.1.1.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z113,(m.conC 5 (by decide)),Z113,Z113⟩,⟨(R u87 Z968 87),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1616 87),(zp true [26,41,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z289,(zb 54 5 (by decide)),Z289,Z289⟩,⟨Z1126,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1126,Z1126⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 (R u87 Z2822 87) 120),(zp false [18,23,30] [] 0 0 (by decide)),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z466,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z466,Z466⟩,⟨(R u120 Z1240 120),(zp true [14,25,28] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩,⟨⟨(R Z665 u78 78),(zp true [35,41] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1395 92),(zp true [21,26,35] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u112 bk109.2.2.1.1.1 112),(R (zp false [6,23,39] [] 0 0 (by decide)) u104 104),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(zb 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 14 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z774 u111 111),(zp true [7,11,59] [] 0 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1489 u30 30),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z178,(zb 37 4 (by decide)),Z178,Z178⟩,⟨(R u92 Z1020 92),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1776,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1776,Z1776⟩,⟨(R u120 Z2672 120),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u87 Z340 87),(m.conC 6 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1147,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1147,Z1147⟩,⟨Z1987,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1987,Z1987⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z512,(zp true [19,37] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1293,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1293,Z1293⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 19 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z894,(zp true [7,14,62] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1517,(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),Z1517,Z1517⟩,⟨(R u113 Z2521 113),(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1042,(zp true [11,25,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1840,(zp true [37,59,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u104 104),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z375 u16 16),(zp true [11,14] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1190 87),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R Z2044 u104 104) u111 111),(zp false [3,18,23] [] 0 0 (by decide)),(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨Z2986,(R (zp false [23,39,57] [] 0 0 (by decide)) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1335 92),(zp true [19,25,41] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 24 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z930,(zp true [7,25,37] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1584,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1584,Z1584⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z262,(zb 51 1 (by decide)),Z262,Z262⟩,⟨Z1098,(zp true [11,35,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1879,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1879,Z1879⟩,⟨Z2801,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),Z2801,Z2801⟩⟩,⟨⟨(R Z404 u104 104),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2176,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),Z2176,Z2176⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [29,33,57] [] 0 0 (by decide)) u30 30),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1358,(zp true [19,37,62] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 11 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z986,(zp true [7,35,37] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u64 Z1634 64),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z296,(zb 57 4 (by decide)),Z296,Z296⟩,⟨Z1130,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z1947,(zp false [3,5,33] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨(R u87 Z2833 87),(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z474,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z474,Z474⟩,⟨Z1255,(zp true [14,25,38] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R (R Z695 u16 16) u30 30),(zp true [37,41] [32] 0 1 (by decide)),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1443 92),(zp true [21,26,62] [] 0 0 (by decide)),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u112 Z812 112),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1495,(zp true [25,26,37] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z185,(zb 38 3 (by decide)),Z185,Z185⟩,⟨(R u92 Z1024 92),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1781,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1781,Z1781⟩,⟨Z2681,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),Z2681,Z2681⟩⟩,⟨⟨Z348,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z348,Z348⟩,⟨(R u87 Z1178 87),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1991 u104 104),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2946,(R (zp false [23,29,30] [] 0 0 (by decide)) u30 30),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [21,37] [16] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1302,(zp true [14,35,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk43.2.1.2.1.1,(zp false [5,17,33] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 20 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z905,(zp true [7,19,35] [] 0 0 (by decide)),Z905,Z905⟩,⟨(R (R Z1567 u96 96) u126 126),(zp true [25,37,59] [] 0 0 (by decide)),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 44 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1065 u23 23),(zp true [11,26,62] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1849,(zp true [41,59,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2744,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z2744,Z2744⟩⟩,⟨⟨Z380,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z380,Z380⟩,⟨(R u87 Z1194 87),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2050,(zp false [3,18,51] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2993 u126 126),(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [26,41] [32] 0 1 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1342,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1342,Z1342⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 0 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 25 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z934,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z934,Z934⟩,⟨(R Z1594 u23 23),(zp true [26,35,59] [] 0 0 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z269,(zb 53 0 (by decide)),Z269,Z269⟩,⟨Z1105,(zp true [11,38,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R Z1886 u104 104),(R (zp false [18,29] [40] 0 0 (by decide)) u30 30),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R (R Z2811 u23 23) u56 56),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1227 u56 56),(zp true [14,19,25] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2180,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),Z2180,Z2180⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [29,39,57] [] 0 0 (by decide)) u30 30) u104 104),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R Z1385 u28 28),(zp true [21,25,26] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z993,(zp true [7,37,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [28,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2648,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨Z300,(zb 59 2 (by decide)),Z300,Z300⟩,⟨Z1134,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1134,Z1134⟩,⟨Z1956,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1956,Z1956⟩,⟨(R u120 Z2879 120),(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z483,(zp true [14,26] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1275,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1275,Z1275⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z746 u16 16),(zp true [37,62] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1453 92),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u112 (R (R Z2483 u104 104) u111 111) 112),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u112 (R (R Z2483 u104 104) u111 111) 112),(R u112 (R (R Z2483 u104 104) u111 111) 112)⟩,(zb 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 17 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1499,(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),Z1499,Z1499⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z189,(zb 39 5 (by decide)),Z189,Z189⟩,⟨Z1028,(zp true [11,19,41] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.1,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z357,(zp true [7,28] [32] 0 1 (by decide)),Z357,Z357⟩,⟨(R u87 Z1182 87),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1996,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z1996,Z1996⟩,⟨(R u62 Z2959 62),(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [25,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1307,(zp true [14,41,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [5,23,29] [] 0 0 (by decide)) u30 30),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 23 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z920,(zp true [7,21,25] [] 0 0 (by decide)),Z920,Z920⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(zp true [25,59,62] [] 0 0 (by decide)),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1071 87),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1858,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Z1858,Z1858⟩,⟨(R u120 Z2764 120),(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z385,(zp true [11,41] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R u87 Z1198 87),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R (R Z2075 u48 48) u56 56),(zp false [3,23,30] [] 0 0 (by decide)),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨(R Z2997 u126 126),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u92 Z597 92),(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1346 92),(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,39,57] [] 0 0 (by decide)) u104 104),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 28 1 (by decide)),Z88,Z88⟩,⟨(R Z959 u23 23),(zp true [7,28,59] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1612 87),(zp true [26,38,41] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z273,(zb 54 0 (by decide)),Z273,Z273⟩,⟨Z1114,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [29,39] [40] 0 0 (by decide)) u30 30) u104 104),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2818 120),(zp false [17,30,51] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z455,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z455,Z455⟩,⟨(R u87 Z1233 87),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2203,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),Z2203,Z2203⟩,⟨(R u64 Z3063 64),(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1390 92),(zp true [21,25,59] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk45.2.1.2.1.2.2,(zp false [6,18,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 35 1 (by decide)),Z159,Z159⟩,⟨Z1001,(zp true [7,41,62] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1748,(zp true [28,41,62] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨(R u120 Z2659 120),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z321 u23 23),(m.conC 0 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1139,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨Z1965,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),(zp false [18,33,54] [] 0 0 (by decide)),(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨Z500,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z500,Z500⟩,⟨Z1280,(zp true [14,28,35] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨Z750,(zp true [41,59] [16] 1 0 (by decide)),Z750,Z750⟩,⟨(R (R u92 Z1460 92) u96 96),(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 13 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
